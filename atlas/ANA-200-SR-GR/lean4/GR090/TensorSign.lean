/-!
# GR090: graded vs unsigned tensor differential sign

Retained finite result from `scaling_limits_on_l1_causal_lattice.md` §2
and `spectral_sequences_growth_filtration.md` §4: on the two-step complex
`ℤ → ℤ` tensored with itself, `D = d⊗I + s·I⊗d` has
`(D²)(e₀⊗e₀) = (1+s) e₁⊗e₁` — `0` for the graded sign `s = -1`, `2` for
the unsigned sign `s = +1`.  `𝔽₂`-only tests conceal the error.
No spectral-sequence convergence or monoidal claim is made.
Core Lean only, exact `Rat`.  AuthorityEffect: None.
-/

namespace GR090.TensorSign

/-- Coefficient of `e₁⊗e₁` in `D²(e₀⊗e₀)` for sign `s`. -/
def dSquaredCoeff (s : Rat) : Rat := 1 + s

theorem graded_d_squared_zero : dSquaredCoeff (-1) = 0 := by
  dsimp [dSquaredCoeff]; grind

theorem unsigned_d_squared_two : dSquaredCoeff 1 = 2 := by
  dsimp [dSquaredCoeff]; grind

theorem unsigned_not_nilpotent : dSquaredCoeff 1 ≠ 0 := by
  rw [unsigned_d_squared_two]; grind

end GR090.TensorSign
