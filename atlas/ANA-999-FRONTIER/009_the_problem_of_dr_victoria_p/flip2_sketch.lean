/-
  flip2 sketch — ILLUSTRATION ONLY.

  This is the one Lean artifact compiled for the 2026-12-27 audit repair of
  experiments/009. It formalizes only the sign-pattern arithmetic behind
  audit charge (a): the removed Rust counter `find_cohomological_holes`
  counted sign flips of a single eigenvector, and for the degenerate
  eigenvalue 1 of `I₂` that count depends on which basis vector of the
  eigenspace is fed to it. `rsgn` mirrors Rust's `f64::signum` on the
  values used here (in particular `signum (0.0) = 1.0` in Rust, so
  `rsgn 0 = 1`).

  The vectors `(1, 0)` and `(0, 1)` are the standard basis of the
  eigenvalue-1 eigenspace of `I₂` (the whole plane), and `(1, -1)` is the
  unnormalized Hadamard direction in the same eigenspace. `flip2` gives
  0, 0, and 1 respectively: the count is a property of the chosen vector,
  not of the eigenspace, so it cannot be a property of the matrix.

  This sketch does NOT formalize the Rust code, nalgebra, or any spectral
  theorem, and it establishes nothing about the physical system. All other
  Lean obligations connected with this folder remain UNCOMPILED.
  Toolchain: Lean v4.35.0, core only (no Mathlib), no sorry/axiom/admit.
-/

/-- Sign function matching Rust `f64::signum` on the values used below:
    `-1` for negative input, `1` otherwise (Rust gives `signum (0.0) = 1.0`). -/
def rsgn (x : Rat) : Int := if x < 0 then -1 else 1

/-- Sign-flip count of a 2-vector: 1 if the two signs differ, else 0.
    This is the `N = 2` case of the removed Rust counting rule. -/
def flip2 (a b : Rat) : Nat := if rsgn a = rsgn b then 0 else 1

theorem flip2_one_zero : flip2 1 0 = 0 := by decide
theorem flip2_zero_one : flip2 0 1 = 0 := by decide
theorem flip2_one_one : flip2 1 1 = 0 := by decide
theorem flip2_one_neg_one : flip2 1 (-1) = 1 := by decide

/-- The headline of the sketch: two vectors in the same (degenerate)
    eigenspace of `I₂` receive different flip counts, so the count is not
    determined by the eigenspace. -/
theorem flip2_basis_dependence : flip2 1 0 ≠ flip2 1 (-1) := by decide

#print axioms flip2_basis_dependence
