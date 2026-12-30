import Mathlib

namespace Five

open Height
section Jacobian
variable {Ω : Type} [Field Ω]

def Fix (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

end Jacobian

abbrev Qb := AlgebraicClosure ℚ

abbrev Fld := IntermediateField ℚ Qb

noncomputable abbrev Gal (k : Fld) := Fix (k : Set Qb)

def IsFrob {p : ℕ} [Fact p.Prime] (e : Qb →+* PadicAlgCl p) (q : ℕ) (g : RingAut Qb) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

def InertAbove (m : ℕ) (g : RingAut Qb) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (e : Qb →+* PadicAlgCl p), m < p ∧ IsFrob e 1 g

def IsOpenIn {k : Fld} (N : Subgroup (Gal k)) : Prop :=
  ∃ S : Finset Qb, ∀ g : Gal k, (∀ z ∈ S, g.1 z = z) → g ∈ N

end Five
