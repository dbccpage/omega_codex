import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFixedField.Defs

noncomputable section

namespace PadicSections
namespace G

open B

section Img

variable {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] {l n : ℕ}
  {S : Fin n → HPlace k₁ L}

theorem grdOne2T1GenImg_mem (W : ValuationSubring (twT k₁ L A l (Set.range S)))
    (N : IntermediateField L (twT k₁ L A l (Set.range S))) :
    letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) :=
      (baseResidueToAlgebraicClosure W).toAlgebra
    ∀ x ∈ layerResidueField W N, ∃ a : W, (a : twT k₁ L A l (Set.range S)) ∈ N ∧ grdOneRed W a = x := by
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) :=
    (baseResidueToAlgebraicClosure W).toAlgebra
  let Sf : IntermediateField (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) :=
    { carrier := {x | ∃ a : W, (a : twT k₁ L A l (Set.range S)) ∈ N ∧ grdOneRed W a = x}
      mul_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, N.mul_mem ha hb, by simp [grdOneRed]⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a + b, N.add_mem ha hb, by simp [grdOneRed]⟩
      algebraMap_mem' := by
        intro r
        obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective r
        refine ⟨⟨algebraMap L _ (y : L), y.2⟩, N.algebraMap_mem _, ?_⟩
        rfl
      inv_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        by_cases h0 : IsLocalRing.residue W a = 0
        · refine ⟨0, N.zero_mem, ?_⟩
          simp [grdOneRed, h0]
        · have hu : IsUnit a := by
            by_contra hn
            exact h0 ((IsLocalRing.residue_eq_zero_iff a).2 hn)
          obtain ⟨u, rfl⟩ := hu
          have hv : (((u⁻¹ : Wˣ) : W) : twT k₁ L A l (Set.range S)) = ((u : W) : twT k₁ L A l (Set.range S))⁻¹ := by
            exact eq_inv_of_mul_eq_one_left (by exact_mod_cast congrArg Subtype.val u.inv_mul)
          refine ⟨((u⁻¹ : Wˣ) : W), by rw [hv]; exact N.inv_mem ha, ?_⟩
          simp only [grdOneRed]
          exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]) }
  have hle : layerResidueField W N ≤ Sf := by
    unfold layerResidueField
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, ha, rfl⟩
  intro x hx
  exact hle hx

end Img

end G
end PadicSections
