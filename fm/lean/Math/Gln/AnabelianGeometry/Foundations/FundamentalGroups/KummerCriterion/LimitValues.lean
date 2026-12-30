import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCriterion.LimitPlaces

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {l n s : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i)) (P : Fin s → ∀ i, HPlace (k i) (L i)) (j : ℕ)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]
  (J : As →+* UP U A)
  (S' : IntermediateField (UP U k) (UP U (layerFamily (A := A) (l := l) S P j)))
  (e : limitLayerField (l := l) S P j Sf pl As ≃+* S')

theorem limitLayer_val_comap (W' : ValuationSubring S') (a b : limitLayerField (l := l) S P j Sf pl As) (ha : a ≠ 0) (hb : b ≠ 0) :
    (W'.comap e.toRingHom).valuation a = (W'.comap e.toRingHom).valuation b ↔
      W'.valuation (e a) = W'.valuation (e b) := by
  rw [valuation_eq_iff_mul_inv_mem _ ha hb, valuation_eq_iff_mul_inv_mem _ ((map_ne_zero e).2 ha) ((map_ne_zero e).2 hb)]
  simp only [ValuationSubring.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_inv₀]

theorem limitLayer_val_tr (hS' : (S' : Set (UP U (layerFamily (A := A) (l := l) S P j))) = BoundedDegreeClasses (k := k) U)
    (pl' : (∀ i, HPlace (k i) (layerFamily (A := A) (l := l) S P j i)) → HPlace (UP U k) S') (hA3 : A3 S' pl')
    (W : ∀ i, HPlace (k i) (layerFamily (A := A) (l := l) S P j i)) (a b : S') (ha : a ≠ 0) (hb : b ≠ 0)
    (ai bi : ∀ i, layerFamily (A := A) (l := l) S P j i)
    (hra : mk U ai = (a : UP U (layerFamily (A := A) (l := l) S P j)))
    (hrb : mk U bi = (b : UP U (layerFamily (A := A) (l := l) S P j))) :
    (pl' W).1.valuation a = (pl' W).1.valuation b ↔
      ∀ᶠ i in (U : Filter ℕ), (W i).1.valuation (ai i) = (W i).1.valuation (bi i) := by
  have ha0 : ∀ᶠ i in (U : Filter ℕ), ai i ≠ 0 := by
    have hm : mk U ai ≠ 0 := fun h => ha (Subtype.ext (hra.symm.trans h))
    by_contra h
    rw [← Ultrafilter.eventually_not] at h
    simp only [not_not] at h
    exact hm ((Ideal.Quotient.eq_zero_iff_mem).2 h)
  have hb0 : ∀ᶠ i in (U : Filter ℕ), bi i ≠ 0 := by
    have hm : mk U bi ≠ 0 := fun h => hb (Subtype.ext (hrb.symm.trans h))
    by_contra h
    rw [← Ultrafilter.eventually_not] at h
    simp only [not_not] at h
    exact hm ((Ideal.Quotient.eq_zero_iff_mem).2 h)
  have r1 : mk U (fun i => ai i * (bi i)⁻¹) = ((a * b⁻¹ : S') : UP U (layerFamily (A := A) (l := l) S P j)) := by
    rw [MulMemClass.coe_mul, IntermediateField.coe_inv, ← hra, ← hrb, ← ultraproduct_mk_inv, ← ultraproduct_mk_mul₂]
  have r2 : mk U (fun i => bi i * (ai i)⁻¹) = ((b * a⁻¹ : S') : UP U (layerFamily (A := A) (l := l) S P j)) := by
    rw [MulMemClass.coe_mul, IntermediateField.coe_inv, ← hra, ← hrb, ← ultraproduct_mk_inv, ← ultraproduct_mk_mul₂]
  rw [valuation_eq_iff_mul_inv_mem _ ha hb, mem_limitPlace_iff hS' hA3 W _ r1, mem_limitPlace_iff hS' hA3 W _ r2,
    ← Filter.eventually_and]
  constructor
  · intro h
    filter_upwards [h, ha0, hb0] with i hi h1 h2
    exact (valuation_eq_iff_mul_inv_mem _ h1 h2).2 hi
  · intro h
    filter_upwards [h, ha0, hb0] with i hi h1 h2
    exact (valuation_eq_iff_mul_inv_mem _ h1 h2).1 hi


theorem layerUltraproductHom_const (hJ : IsEmb Sf iota As J)
    (he : ∀ x, layerUltraproductHom (U := U) S P j (e x : UP U (layerFamily (A := A) (l := l) S P j)) = J x.1.1) (c : UP U k) :
    e (algebraMap Sf (limitLayerField (l := l) S P j Sf pl As) (algebraMap (UP U k) Sf c)) = algebraMap (UP U k) S' c := by
  obtain ⟨c', rfl⟩ := ultraproduct_exists_mk_eq (U := U) c
  apply Subtype.ext
  apply (layerUltraproductHom (U := U) S P j).injective
  rw [he]
  show J (algebraMap Sf As (algebraMap (UP U k) Sf (mk U c'))) =
    layerUltraproductHom (U := U) S P j (algebraMap (UP U k) (UP U (layerFamily (A := A) (l := l) S P j)) (mk U c'))
  rw [hJ, AlgHom.commutes, ultraproduct_algebraMap_mk, ultraproduct_algebraMap_mk, ultraproduct_algebraMap_mk, layerUltraproductHom_mk]
  rfl

theorem limitLayer_place_surj (hJ : IsEmb Sf iota As J)
    (he : ∀ x, layerUltraproductHom (U := U) S P j (e x : UP U (layerFamily (A := A) (l := l) S P j)) = J x.1.1)
    (pl' : (∀ i, HPlace (k i) (layerFamily (A := A) (l := l) S P j i)) → HPlace (UP U k) S') (hA3 : A3 S' pl')
    (Ws : ValuationSubring (limitLayerField (l := l) S P j Sf pl As)) (hne : Ws ≠ ⊤)
    (hc : ∀ c : UP U k, algebraMap Sf (limitLayerField (l := l) S P j Sf pl As) (algebraMap (UP U k) Sf c) ∈ Ws) :
    ∃ W, Ws = (pl' W).1.comap e.toRingHom := by
  let W' : ValuationSubring S' := Ws.comap e.symm.toRingHom
  have h1 : ∀ c : UP U k, algebraMap (UP U k) S' c ∈ W' := fun c => by
    show e.symm (algebraMap (UP U k) S' c) ∈ Ws
    rw [← layerUltraproductHom_const S P j Sf iota pl As J S' e hJ he c, RingEquiv.symm_apply_apply]
    exact hc c
  have h2 : W' ≠ ⊤ := fun h => hne (eq_top_iff.2 fun z _ => by
    have hz : e z ∈ W' := h ▸ (trivial : e z ∈ (⊤ : ValuationSubring S'))
    have : e.symm (e z) ∈ Ws := hz
    rwa [RingEquiv.symm_apply_apply] at this)
  obtain ⟨W, hW⟩ := hA3.2.1 ⟨W', h1, h2⟩
  refine ⟨W, ?_⟩
  ext z
  rw [hW]
  show z ∈ Ws ↔ e.symm (e z) ∈ Ws
  rw [RingEquiv.symm_apply_apply]

end UltralimitFunctionField
end G
end PadicSections
