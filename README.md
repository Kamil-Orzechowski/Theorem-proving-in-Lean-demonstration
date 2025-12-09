# Theorem Proving in Lean — Demonstration

This repository contains a minimal demonstration of formal proof encoding and verification
in **Lean 4**, intended for teaching and presentation purposes.  
The focus is on a classical analysis example: the **uniqueness of limits** of
sequences of real numbers.

## 📄 Contents

### **1. `Limits.lean`**
A Lean 4 file containing:

- the definition of the limit of a real sequence,
- a fully formal proof of the theorem:

> **If a sequence `(aₙ)` converges to both `g₁` and `g₂`, then `g₁ = g₂`.**

The proof is written in a clear, pedagogical style, suitable for classroom
demonstration or live coding sessions.

---

### **2. `Presentation.pdf`**
A few slides (in Polish) about formal proof verification, automated theorem proving, and some perspectives on the future of mathematics.

## 🚀 Getting Started

### **Option 1: Lean Web Server (Recommended)**
This is the easiest way to try the file without large downloads:

1. Open the [Lean Web Editor](https://live.lean-lang.org/) in your browser.
2. Upload `Limits.lean` into the editor.
3. Explore the proof interactively in the browser.

> This option avoids downloading Lean and Mathlib locally (several hundred of MBs).

---

### **Option 2: Local Installation**
If you want to run Lean 4 on your computer:

1. **Install Lean 4** following the official guide:
   (https://lean-lang.org/install/).
2. **Create a new project using Mathlib** in VS Code, and add `Limits.lean` file to the project folder.
3. Explore the proof using the VS Code extension for Lean.




