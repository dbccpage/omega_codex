import Gln.AnabelianGeometry.HilbertianFields.RootlessEquivalenceStatement
set_option autoImplicit false

namespace HilbertianFields.HilbertianProofs

theorem HaranDiamondTheorem.moves_fixingSubgroup_of_not_le {K E : Type} [Field K] [Field E] [Algebra K E] [IsGalois K E] {M₁ M : IntermediateField K E} (h : ¬ M ≤ M₁) :
    MovesSomePoint M₁.fixingSubgroup (M : Set E) := by
  by_contra n
  refine h fun x hx => ?_
  rw [← InfiniteGalois.fixedField_fixingSubgroup M₁, IntermediateField.mem_fixedField_iff]
  exact fun f hf => by_contra fun e => n ⟨f, hf, x, hx, e⟩

theorem haranDiamondTheorem_of_diamondCommutation (tie : HilbertianFields.HilbertianOfTied) (dia : HilbertianFields.TiedOfDiamondCommutation) (gal : HilbertianFields.GaloisGroupCompactOpenStabilizers) : HilbertianFields.HaranDiamondTheorem₂ := by
  intro K E _ _ _ _ M₁ M₂ M _ _ hK le n₁ n₂
  have N₁ : M₁.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois M₁).2 inferInstance
  have N₂ : M₂.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois M₂).2 inferInstance
  obtain ⟨c, hc, hx⟩ := HaranDiamondTheorem.moves_fixingSubgroup_of_not_le n₂
  refine tie K E M hK (dia _ E M M₁.fixingSubgroup c (fun x => ((gal K E).2 x).2) (HaranDiamondTheorem.moves_fixingSubgroup_of_not_le n₁) hx
    fun L _ _ x hx f hf _ => ⟨1, fun y _ => one_smul _ y, ?_⟩)
  have h1 : M₁ ⊔ M₂ ≤ IntermediateField.fixedField (M₁.fixingSubgroup ⊓ M₂.fixingSubgroup) :=
    sup_le ((IntermediateField.le_iff_le _ _).2 inf_le_left) ((IntermediateField.le_iff_le _ _).2 inf_le_right)
  have h2 : f⁻¹ * (c⁻¹ * f * c) ∈ M₁.fixingSubgroup := mul_mem (inv_mem hf) (N₁.conj_mem' f hf c)
  have h3 : f⁻¹ * (c⁻¹ * f * c) ∈ M₂.fixingSubgroup := by
    have := mul_mem (N₂.conj_mem' c⁻¹ (inv_mem hc) f) hc
    simpa only [mul_assoc] using this
  have h4 : (f⁻¹ * (c⁻¹ * f * c)) • x = x := (IntermediateField.mem_fixedField_iff _ _).1 (h1 (le hx)) _ ⟨h2, h3⟩
  conv_rhs => rw [← h4, ← mul_smul]
  congr 1
  group

end HilbertianFields.HilbertianProofs
