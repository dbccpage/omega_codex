import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisModel.DataTransport

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

variable {E F1 F2 : Type} [Field E] [Field F1] [Field F2] [Algebra F1 E] [Algebra F2 E]

def IntermediateFieldEquivOfCarrierEq (L1 : IntermediateField F1 E) (L2 : IntermediateField F2 E)
    (h : (L1 : Set E) = L2) : L1 ≃+* L2 where
  toFun x := ⟨x, show (x : E) ∈ (L2 : Set E) from h ▸ x.2⟩
  invFun x := ⟨x, show (x : E) ∈ (L1 : Set E) from h.symm ▸ x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem intermediateFieldEquivOfCarrierEq_comp (L1 : IntermediateField F1 E) (L2 : IntermediateField F2 E)
    (h : (L1 : Set E) = L2) :
    (algebraMap L2 E).comp (IntermediateFieldEquivOfCarrierEq L1 L2 h : L1 →+* L2) =
      (RingEquiv.refl E : E →+* E).comp (algebraMap L1 E) := by
  ext x; rfl

theorem finiteDimensional_and_isGalois_of_carrier_eq (L1 : IntermediateField F1 E) (L2 : IntermediateField F2 E)
    (h : (L1 : Set E) = L2) [FiniteDimensional L2 E] [IsGalois L2 E] :
    FiniteDimensional L1 E ∧ IsGalois L1 E :=
  ⟨Module.Finite.of_equiv_equiv (IntermediateFieldEquivOfCarrierEq L2 L1 h.symm) (RingEquiv.refl E)
      (intermediateFieldEquivOfCarrierEq_comp L2 L1 h.symm),
    IsGalois.of_equiv_equiv (f := IntermediateFieldEquivOfCarrierEq L2 L1 h.symm) (g := RingEquiv.refl E)
      (intermediateFieldEquivOfCarrierEq_comp L2 L1 h.symm)⟩

theorem algebra_adjoin_coe_eq_of_range_eq (hr : Set.range (algebraMap F1 E) = Set.range (algebraMap F2 E)) (S : Set E) :
    ((Algebra.adjoin F1 S : Subalgebra F1 E) : Set E) = (Algebra.adjoin F2 S : Subalgebra F2 E) := by
  have h1 := Algebra.adjoin_eq_ring_closure (R := F1) S
  have h2 := Algebra.adjoin_eq_ring_closure (R := F2) S
  rw [hr] at h1
  have := congrArg (fun T : Subring E => (T : Set E)) (h1.trans h2.symm)
  exact this

theorem intermediateField_adjoin_coe_eq_of_range_eq (hr : Set.range (algebraMap F1 E) = Set.range (algebraMap F2 E)) (S : Set E) :
    ((IntermediateField.adjoin F1 S : IntermediateField F1 E) : Set E) =
      (IntermediateField.adjoin F2 S : IntermediateField F2 E) := by
  have h1 := IntermediateField.adjoin_toSubfield F1 S
  have h2 := IntermediateField.adjoin_toSubfield F2 S
  rw [hr] at h1
  have := congrArg (fun T : Subfield E => (T : Set E)) (h1.trans h2.symm)
  exact this

theorem mem_integralClosure_iff_of_coe_eq (S1 : Subalgebra F1 E) (S2 : Subalgebra F2 E) (h : (S1 : Set E) = S2) (x : E) :
    x ∈ integralClosure S1 E ↔ x ∈ integralClosure S2 E := by
  let f : S1 ≃+* S2 :=
    { toFun := fun z => ⟨z, show (z : E) ∈ (S2 : Set E) from h ▸ z.2⟩
      invFun := fun z => ⟨z, show (z : E) ∈ (S1 : Set E) from h.symm ▸ z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  rw [mem_integralClosure_iff, mem_integralClosure_iff]
  constructor
  · intro hx
    exact IsIntegral.map_of_comp_eq (f : S1 →+* S2) (RingHom.id E) (by ext z; rfl) hx
  · intro hx
    exact IsIntegral.map_of_comp_eq (f.symm : S2 →+* S1) (RingHom.id E) (by ext z; rfl) hx

def BaseFieldEquivOfRangeEq (hr : Set.range (algebraMap F1 E) = Set.range (algebraMap F2 E)) : F1 ≃+* F2 :=
  let e1 := (algebraMap F1 E).rangeRestrictFieldEquiv
  let e2 := (algebraMap F2 E).rangeRestrictFieldEquiv
  have hfr : ((algebraMap F1 E).fieldRange : Set E) = (algebraMap F2 E).fieldRange := by
    simpa using hr
  let mid : (algebraMap F1 E).fieldRange ≃+* (algebraMap F2 E).fieldRange :=
    { toFun := fun z => ⟨z, show (z : E) ∈ ((algebraMap F2 E).fieldRange : Set E) from hfr ▸ z.2⟩
      invFun := fun z => ⟨z, show (z : E) ∈ ((algebraMap F1 E).fieldRange : Set E) from hfr.symm ▸ z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  e1.trans (mid.trans e2.symm)

theorem baseFieldEquivOfRangeEq_comp (hr : Set.range (algebraMap F1 E) = Set.range (algebraMap F2 E)) :
    (algebraMap F2 E).comp (BaseFieldEquivOfRangeEq hr : F1 →+* F2) = (RingHom.id E).comp (algebraMap F1 E) := by
  ext x
  simp only [RingHom.comp_apply, RingHom.id_apply, BaseFieldEquivOfRangeEq, RingEquiv.coe_toRingHom,
    RingEquiv.trans_apply]
  set z := (algebraMap F2 E).rangeRestrictFieldEquiv.symm _ with hz
  have := congrArg Subtype.val ((algebraMap F2 E).rangeRestrictFieldEquiv.apply_symm_apply
    ⟨(algebraMap F1 E x), by simpa using (hr ▸ Set.mem_range_self x : algebraMap F1 E x ∈ Set.range (algebraMap F2 E))⟩)
  exact this

theorem isFunField_of_range_eq (hr : Set.range (algebraMap F1 E) = Set.range (algebraMap F2 E))
    (h : B.IsFunField F2 E) : B.IsFunField F1 E := by
  obtain ⟨⟨S, hS⟩, ⟨x, hx, hxa⟩, hc⟩ := h
  have hcomp := baseFieldEquivOfRangeEq_comp hr
  refine ⟨⟨S, ?_⟩, ⟨x, ?_, ?_⟩, ?_⟩
  · apply SetLike.coe_injective
    rw [intermediateField_adjoin_coe_eq_of_range_eq hr, hS, IntermediateField.coe_top, IntermediateField.coe_top]
  · exact (transcendental_ringHom_iff_of_comp_eq (BaseFieldEquivOfRangeEq hr) (RingHom.id E)
      Function.injective_id hcomp).mp hx
  · have hL := intermediateField_adjoin_coe_eq_of_range_eq hr ({x} : Set E)
    exact (Algebra.isAlgebraic_ringHom_iff_of_comp_eq (IntermediateFieldEquivOfCarrierEq _ _ hL) (RingEquiv.refl E)
      (intermediateFieldEquivOfCarrierEq_comp _ _ hL)).mp hxa
  · intro a ha
    rw [hr]
    exact hc a ((isAlgebraic_ringHom_iff_of_comp_eq (BaseFieldEquivOfRangeEq hr) (RingHom.id E)
      Function.injective_id hcomp).mpr ha)

end Hzk
end G
end PadicSections
