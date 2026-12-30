import Init

/-!
# 006 — Quantum representation (exact finite certificates)

Recovered from `foundations_v2.md` Investigation 004 (T11: the exact
rational CHSH obstruction, scaled here by 40 into the integers) and
`foundations_v4.md` FL191 (the integer slice of the Hadamard/phase
distinction).

Status: PROVED.  Every number is an explicit integer; no real arithmetic.

AuthorityEffect: None.
-/

namespace Anomalon.Recovered

/-- Sign encoding of a Boolean outcome. -/
def sgn (b : Bool) : Int := cond b 1 (-1)

/-- The CHSH game value of a deterministic assignment. -/
def chshS (a₀ a₁ b₀ b₁ : Bool) : Int :=
  sgn a₀ * (sgn b₀ + sgn b₁) + sgn a₁ * (sgn b₀ - sgn b₁)

/-- **T11 (classical bound, deterministic case)**: every deterministic
assignment satisfies `|S| ≤ 2`.  Sixteen explicit cases. -/
theorem chsh_classical_bound (a₀ a₁ b₀ b₁ : Bool) :
    Int.neg 2 ≤ chshS a₀ a₁ b₀ b₁ ∧ chshS a₀ a₁ b₀ b₁ ≤ 2 := by
  cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;>
    simp only [sgn, cond, chshS] <;> decide

/-- The ×40-scaled correlation values of the T11 table:
`E00 = E01 = E10 = 28/40`, `E11 = -28/40`. -/
def tableE (x y : Bool) : Int :=
  match x, y with
  | false, false | false, true | true, false => 28
  | true, true => -28

/-- **T11 (the table)**: the exact rational table forces the CHSH value
`112/40 = 14/5 > 2`, exceeding the classical bound `80/40`. -/
theorem chsh_table_exceeds_classical :
    tableE false false + tableE false true + tableE true false - tableE true true = 112
    ∧ (80 : Int) < 112 := by
  constructor
  · decide
  · decide

/-! ## FL191 — the integer slice of a phase distinction -/

/-- Unnormalized qubit vectors with integer coordinates. -/
def qubit2 (a b : Int) : Int × Int := (a, b)

/-- Z-measurement outcome weights: squared overlaps with the basis. -/
def zWeights (v : Int × Int) : Int × Int :=
  (v.1 * v.1, v.2 * v.2)

/-- The Hadamard action on integer coordinates. -/
def had2 (v : Int × Int) : Int × Int := (v.1 + v.2, v.1 - v.2)

/-- **FL191 (a)**: `ψ₊ = (1,1)` and `ψ₋ = (1,-1)` have identical
Z-measurement weights — the phase is invisible in the computational basis. -/
theorem fl191_z_indistinguishable :
    zWeights (qubit2 1 1) = zWeights (qubit2 1 (-1)) := by
  decide

/-- **FL191 (b)**: after the Hadamard, the weights separate completely —
`Hψ₊` points along the first axis, `Hψ₋` along the second. -/
theorem fl191_hadamard_separates :
    zWeights (had2 (qubit2 1 1)) = (4, 0) ∧
    zWeights (had2 (qubit2 1 (-1))) = (0, 4) ∧
    zWeights (had2 (qubit2 1 1)) ≠ zWeights (had2 (qubit2 1 (-1))) := by
  refine ⟨by decide, by decide, ?_⟩
  decide

end Anomalon.Recovered

#print axioms Anomalon.Recovered.chsh_classical_bound
#print axioms Anomalon.Recovered.chsh_table_exceeds_classical
#print axioms Anomalon.Recovered.fl191_z_indistinguishable
#print axioms Anomalon.Recovered.fl191_hadamard_separates
