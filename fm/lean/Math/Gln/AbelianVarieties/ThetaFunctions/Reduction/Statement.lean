import Gln.AbelianVarieties.ThetaFunctions.Reduction.AbelianVarietyDefs

namespace Five

open CategoryTheory AlgebraicGeometry MonObj Polynomial
section
variable {F Ω : Type} [Field F] [Field Ω] {p : ℕ} [Fact p.Prime]

def Power (e : Ω →+* PadicAlgCl p) (q : ℕ) (ψ : RingAut Ω) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (ψ z - z ^ q)‖ < 1

def AbVar.Unram (A : AbVar F) (i : F →+* Ω) (e : Ω →+* PadicAlgCl p) (N : ℕ) : Prop :=
  ∀ ψ ∈ Fix (Set.range i), Power e 1 ψ → ∀ P : A.Pts i, P ^ N = 1 → Moves ψ P P

end

def AlmostUnramified : Prop :=
  ∀ (M : Fld) [NumberField M] (A : AbVar M), ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime]
    (e : Qb →+* PadicAlgCl p), m < p → ∀ N : ℕ, N.Coprime p → A.Unram (algebraMap M Qb) e N

end Five
