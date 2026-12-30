import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.PlacesInTowers

namespace GeneralLinearForms.Proofs₂.SymmetricGroupFourSoluble
open Equiv Equiv.Perm

def V : Subgroup (Perm (Fin 4)) where
  carrier := {x | x * x = 1 ∧ sign x = 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    revert a b
    simp only [Set.mem_ofPred_eq]
    decide +kernel
  inv_mem' := by
    intro a ha
    revert a
    simp only [Set.mem_ofPred_eq]
    decide +kernel

theorem c2 : ∀ a b : Perm (Fin 4), sign a = 1 → sign b = 1 →
    (a * b * a⁻¹ * b⁻¹) * (a * b * a⁻¹ * b⁻¹) = 1 ∧ sign (a * b * a⁻¹ * b⁻¹) = 1 := by decide +kernel

theorem c3 : ∀ a b : Perm (Fin 4), (a * a = 1 ∧ sign a = 1) → (b * b = 1 ∧ sign b = 1) →
    a * b * a⁻¹ * b⁻¹ = 1 := by decide +kernel

theorem d1 : derivedSeries (Perm (Fin 4)) 1 ≤ (sign (α := Fin 4)).ker := by
  rw [derivedSeries_succ, Subgroup.commutator_le]
  intro a _ b _
  rw [MonoidHom.mem_ker, map_commutatorElement]
  exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _)

theorem d2 : derivedSeries (Perm (Fin 4)) 2 ≤ V := by
  rw [derivedSeries_succ, Subgroup.commutator_le]
  intro a ha b hb
  exact c2 a b (d1 ha) (d1 hb)

theorem d3 : derivedSeries (Perm (Fin 4)) 3 = ⊥ := by
  rw [eq_bot_iff, derivedSeries_succ, Subgroup.commutator_le]
  intro a ha b hb
  exact Subgroup.mem_bot.2 (c3 a b (d2 ha) (d2 hb))

theorem main : GeneralLinearForms.RecurrencesAndSeparation.St_s4 := (Group.isSolvable_def _).2 ⟨3, d3⟩

end GeneralLinearForms.Proofs₂.SymmetricGroupFourSoluble
