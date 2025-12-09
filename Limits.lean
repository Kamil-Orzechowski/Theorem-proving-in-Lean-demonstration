import Mathlib.Data.Real.Basic
import Mathlib.Tactic

-- Definition: Real number g is limit of sequence a if for every ε > 0,
-- there exists N such that all terms beyond N are within ε of g
def limit (a : ℕ → ℝ) (g : ℝ) :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |a n - g| < ε

-- Theorem: Sequence has at most one limit
theorem limit_unique {a : ℕ → ℝ} {g1 g2 : ℝ}
    (h1 : limit a g1)
    (h2 : limit a g2) :
    g1 = g2 := by
  -- Proof by contradiction: assume g1 ≠ g2
  by_contra h

  -- If g1 ≠ g2, then the distance between them is positive
  -- `abs_sub_pos` is a lemma that states |a - b| > 0 iff a ≠ b
  have hpos: |g1 - g2| > 0 := abs_sub_pos.mpr h

  -- Choose ε₀ to be half the distance between g1 and g2
  let ε0 := |g1 - g2| / 2
  -- `simp` is a simplification tactic that rewrites the goal using lemmas
  -- Here it unfolds the definition of ε0 and applies arithmetic simplification
  -- to show that |g1 - g2| / 2 > 0 follows from hpos: |g1 - g2| > 0
  have hpos0: ε0 > 0 := by simp[hpos, ε0]

  -- Since a converges to g1, there exists N1 such that |a n - g1| < ε₀ for all n ≥ N1
  specialize h1 ε0 hpos0
  rcases h1 with ⟨N1, hN1⟩

  -- Since a converges to g2, there exists N2 such that |a n - g2| < ε₀ for all n ≥ N2
  specialize h2 ε0 hpos0
  rcases h2 with ⟨N2, hN2⟩

  -- Choose N to be the maximum of N1 and N2
  -- This ensures both convergence conditions hold for n ≥ N
  let N := max N1 N2
  -- `le_max_left` and `le_max_right` are lemmas about max
  have obv1: N ≥ N1 := le_max_left N1 N2
  have obv2: N ≥ N2 := le_max_right N1 N2

  -- At index N, both |a N - g1| < ε₀ and |a N - g2| < ε₀
  specialize hN1 N obv1
  specialize hN2 N obv2

  -- Now derive a contradiction: |g1 - g2| < |g1 - g2|
  -- This uses the triangle inequality `abs_add_le` and our choice of ε₀
  have contr : |g1 - g2| < |g1 - g2| := by
    calc
    |g1 - g2|
        = |(g1 - a N) + (a N - g2)| := by simp
    _ ≤ |g1 - a N| + |a N - g2| := abs_add_le (g1 - a N) (a N - g2)
    _ = |a N - g1| + |a N - g2| := by simp[abs_sub_comm]
    _ < ε0 + ε0 := add_lt_add hN1 hN2
    _ = |g1 - g2| := by simp[ε0]

  -- `lt_irrefl` states that no number is strictly less than itself
  exact absurd contr (lt_irrefl |g1 - g2|)
