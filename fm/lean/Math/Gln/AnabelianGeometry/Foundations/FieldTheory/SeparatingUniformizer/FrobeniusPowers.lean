import Mathlib
noncomputable section
open Classical IntermediateField
namespace PadicSections.G

theorem pow_expChar_pow_mem_of_mem_adjoin {κ F : Type} [Field κ] [Field F] [Algebra κ F] (q : ℕ) [ExpChar F q] (n : ℕ)
    (L : IntermediateField κ F) (X : Set F) (hX : ∀ s ∈ X, s ^ (q ^ n) ∈ L) :
    ∀ c ∈ IntermediateField.adjoin κ X, c ^ (q ^ n) ∈ L := by
  let M : IntermediateField κ F :=
    { carrier := {c | c ^ (q ^ n) ∈ L}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, mul_pow] at *; exact L.mul_mem ha hb
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at *; rw [add_pow_expChar_pow]; exact L.add_mem ha hb
      zero_mem' := by
        simp only [Set.mem_ofPred_eq]
        rw [zero_pow (pow_ne_zero n (expChar_pos F q).ne')]; exact L.zero_mem
      algebraMap_mem' := fun c => by
        simp only [Set.mem_ofPred_eq]; rw [← map_pow]; exact L.algebraMap_mem _
      inv_mem' := fun a ha => by
        simp only [Set.mem_ofPred_eq] at *; rw [inv_pow]; exact L.inv_mem ha }
  have h : IntermediateField.adjoin κ X ≤ M := IntermediateField.adjoin_le_iff.mpr hX
  exact fun c hc => h hc

end PadicSections.G
