import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldIsomorphism.Genus

noncomputable section

namespace PadicSections
namespace G

open B

section
variable {k k' L : Type} [Field k] [Field k'] [Field L] [Algebra k L] [Algebra k' L]

theorem mem_adjoin_iff_constantFieldChange (e : k ≃+* k') (he : ∀ c, algebraMap k' L (e c) = algebraMap k L c)
    (s : Set L) (x : L) : x ∈ IntermediateField.adjoin k s ↔ x ∈ IntermediateField.adjoin k' s := by
  rw [← IntermediateField.mem_toSubfield, ← IntermediateField.mem_toSubfield,
    IntermediateField.adjoin_toSubfield, IntermediateField.adjoin_toSubfield, range_algebraMap_eq_of_constantEquiv e he]

theorem adjoin_eq_top_iff_constantFieldChange (e : k ≃+* k') (he : ∀ c, algebraMap k' L (e c) = algebraMap k L c)
    (s : Set L) : IntermediateField.adjoin k s = ⊤ ↔ IntermediateField.adjoin k' s = ⊤ := by
  constructor
  · intro h; rw [eq_top_iff]; intro x _
    rw [← mem_adjoin_iff_constantFieldChange e he, h]; trivial
  · intro h; rw [eq_top_iff]; intro x _
    rw [mem_adjoin_iff_constantFieldChange e he, h]; trivial

theorem isAlgebraic_of_intermediateField_mem_iff {k₀ k₀' : Type} [Field k₀] [Field k₀'] [Algebra k₀ L] [Algebra k₀' L]
    (F : IntermediateField k₀ L) (F' : IntermediateField k₀' L) (h : ∀ x, x ∈ F ↔ x ∈ F') :
    Algebra.IsAlgebraic F L → Algebra.IsAlgebraic F' L := by
  intro hF
  let f : F' →+* F :=
    { toFun := fun x => ⟨x.1, (h _).2 x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact Algebra.IsAlgebraic.of_ringHom_of_comp_eq f (RingHom.id L) (fun y => ⟨⟨y.1, (h _).1 y.2⟩, rfl⟩)
    (fun _ _ h => h) (by ext x; rfl)

theorem isFunField_iff_constantFieldChange (e : k ≃+* k') (he : ∀ c, algebraMap k' L (e c) = algebraMap k L c) :
    IsFunField k L ↔ IsFunField k' L := by
  have hc : (algebraMap k' L).comp (e : k →+* k') = (RingHom.id L).comp (algebraMap k L) := by
    ext c; simp [he]
  have ht : ∀ x : L, Transcendental k x ↔ Transcendental k' x := fun x =>
    (transcendental_ringHom_iff_of_comp_eq e (RingHom.id L) (fun _ _ h => h) hc).symm
  have ha : ∀ x : L, IsAlgebraic k x ↔ IsAlgebraic k' x := fun x =>
    (isAlgebraic_ringHom_iff_of_comp_eq e (RingHom.id L) (fun _ _ h => h) hc).symm
  unfold IsFunField
  constructor
  · rintro ⟨⟨t, ht0⟩, ⟨x, hx1, hx2⟩, h3⟩
    refine ⟨⟨t, (adjoin_eq_top_iff_constantFieldChange e he _).1 ht0⟩, ⟨x, (ht x).1 hx1,
      isAlgebraic_of_intermediateField_mem_iff _ _ (mem_adjoin_iff_constantFieldChange e he _) hx2⟩, fun a ha' => ?_⟩
    rw [← range_algebraMap_eq_of_constantEquiv e he]; exact h3 a ((ha a).2 ha')
  · rintro ⟨⟨t, ht0⟩, ⟨x, hx1, hx2⟩, h3⟩
    refine ⟨⟨t, (adjoin_eq_top_iff_constantFieldChange e he _).2 ht0⟩, ⟨x, (ht x).2 hx1,
      isAlgebraic_of_intermediateField_mem_iff _ _ (fun y => (mem_adjoin_iff_constantFieldChange e he _ y).symm) hx2⟩, fun a ha' => ?_⟩
    rw [range_algebraMap_eq_of_constantEquiv e he]; exact h3 a ((ha a).1 ha')

theorem isHyperbolicCurveData_iff_of_constantEquiv (e : k ≃+* k') (he : ∀ c, algebraMap k' L (e c) = algebraMap k L c)
    (A : Type) [Field A] [Algebra L A] (g : ℕ) {n : ℕ} (S : Fin n → HPlace k' L) :
    HR.IsHyperbolicCurveData k L A g (PlaceOfConstantFieldEquiv e he ∘ S) ↔ HR.IsHyperbolicCurveData k' L A g S := by
  have hr : Set.range (PlaceOfConstantFieldEquiv e he ∘ S) = PlaceOfConstantFieldEquiv e he '' Set.range S :=
    Set.range_comp _ _
  have hinj := placeOfConstantFieldEquiv_inj e he
  unfold HR.IsHyperbolicCurveData twHypS
  simp only [hr, isFunField_iff_constantFieldChange e he, isGenus_iff_of_constantEquiv e he, hinj.of_comp_iff,
    Set.finite_image_iff hinj.injOn, Set.ncard_image_of_injective _ hinj]

end

end G
end PadicSections
