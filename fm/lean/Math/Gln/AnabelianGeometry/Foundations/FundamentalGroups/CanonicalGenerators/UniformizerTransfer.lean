import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerStabilizers.Transfer
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPlaces.Membership

noncomputable section

namespace PadicSections
namespace G
namespace UniformizerValuationTransfer

open B UltralimitFunctionField

theorem val_lt_iff {F : Type} [Field F] (W : ValuationSubring F) {x : F} (hx : x ≠ 0) :
    W.valuation x < 1 ↔ x ∈ W ∧ x⁻¹ ∉ W := by
  have h0 : 0 < W.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
  rw [← W.valuation_le_one_iff, ← W.valuation_le_one_iff, map_inv₀, inv_le_one₀ h0, not_le]
  exact ⟨fun h => ⟨h.le, h⟩, fun h => h.2⟩

theorem val_eq_iff {F : Type} [Field F] (W : ValuationSubring F) {x : F} (hx : x ≠ 0) :
    W.valuation x = 1 ↔ x ∈ W ∧ x⁻¹ ∈ W := by
  have h0 : 0 < W.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
  rw [← W.valuation_le_one_iff, ← W.valuation_le_one_iff, map_inv₀, inv_le_one₀ h0]
  exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩

variable {U : Ultrafilter ℕ} {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)]
  {Sf : Type} [Field Sf] [Algebra (UP U k) Sf] {iota : Sf →ₐ[UP U k] UP U L}
  {pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf}

theorem mem_limit_place_iff (hiota : Set.range iota = BoundedDegreeClasses (k := k) U)
    (hplr : ∀ P (x : Sf), x ∈ (pl P).1 ↔ iota x ∈ limitPlaceSet (U := U) P) (P : ∀ i, HPlace (k i) (L i))
    (x : Sf) (f : ∀ i, L i) (hf : mk U f = iota x) :
    x ∈ (pl P).1 ↔ ∀ᶠ i in (U : Filter ℕ), f i ∈ (P i).1 := by
  rw [hplr]
  constructor
  · rintro ⟨g, hg, -, hgP⟩
    filter_upwards [hgP, LimitLayerStabilizers.mk_eq_ae _ _ (hg.trans hf.symm)] with i h1 h2
    rwa [← h2]
  · intro h
    have : iota x ∈ BoundedDegreeClasses (k := k) U := by rw [← hiota]; exact ⟨x, rfl⟩
    obtain ⟨g, hg, hbd⟩ := this
    refine ⟨g, hg, hbd, ?_⟩
    filter_upwards [h, LimitLayerStabilizers.mk_eq_ae _ _ (hg.trans hf.symm)] with i h1 h2
    rwa [h2]

theorem unif_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F] {V : HPlace K F} {t : F}
    (ht : IsUnif V t) : t ≠ 0 := by
  intro h0
  obtain ⟨x, hx⟩ : ∃ x, x ∉ V.1 := by
    by_contra hall; push_neg at hall
    exact V.2.2 (eq_top_iff.2 fun x _ => hall x)
  have hx0 : x ≠ 0 := by rintro rfl; exact hx V.1.zero_mem
  have h1 : V.1.valuation x⁻¹ < 1 := (val_lt_iff V.1 (inv_ne_zero hx0)).2
    ⟨(V.1.mem_or_inv_mem x).resolve_left hx, by rwa [inv_inv]⟩
  have h2 := ht.2 _ h1
  rw [h0, map_zero, le_zero_iff, map_eq_zero] at h2
  exact inv_ne_zero hx0 h2

theorem unif_tr (hiota : Set.range iota = BoundedDegreeClasses (k := k) U)
    (hplr : ∀ P (x : Sf), x ∈ (pl P).1 ↔ iota x ∈ limitPlaceSet (U := U) P) (Vf : ∀ i, HPlace (k i) (L i))
    (t : Sf) (ti : ∀ i, L i) (hti : ∀ i, IsUnif (Vf i) (ti i)) (htm : mk U ti = iota t) :
    IsUnif (pl Vf) t := by
  have hti0 : ∀ i, ti i ≠ 0 := fun i => unif_ne_zero (hti i)
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [map_zero, ← map_zero (Ideal.Quotient.mk (eventuallyZeroIdeal U L))] at htm
    obtain ⟨i, hi⟩ := (LimitLayerStabilizers.mk_eq_ae _ _ htm).exists
    exact hti0 i hi
  have hinv : ∀ (x : Sf) (f : ∀ i, L i), mk U f = iota x → mk U (fun i => (f i)⁻¹) = iota x⁻¹ := by
    intro x f hf; rw [UltraproductMembership.mk_inv, hf, map_inv₀]
  refine ⟨(val_lt_iff _ ht0).2 ⟨?_, ?_⟩, fun a ha => ?_⟩
  · exact (mem_limit_place_iff hiota hplr Vf t ti htm).2 (Filter.Eventually.of_forall fun i =>
      (Vf i).1.valuation_le_one_iff _ |>.1 (hti i).1.le)
  · rw [mem_limit_place_iff hiota hplr Vf _ _ (hinv t ti htm)]
    intro h
    obtain ⟨i, hi⟩ := h.exists
    exact ((val_lt_iff _ (hti0 i)).1 (hti i).1).2 hi
  · by_cases ha0 : a = 0
    · rw [ha0, map_zero]; exact zero_le
    have : iota a ∈ BoundedDegreeClasses (k := k) U := by rw [← hiota]; exact ⟨a, rfl⟩
    obtain ⟨fa, hfa, -⟩ := this
    obtain ⟨h1, h2⟩ := (val_lt_iff _ ha0).1 ha
    rw [mem_limit_place_iff hiota hplr Vf a fa hfa] at h1
    rw [mem_limit_place_iff hiota hplr Vf _ _ (hinv a fa hfa)] at h2
    have h2' := Ultrafilter.eventually_not.2 h2
    have hfa0 : ∀ᶠ i in (U : Filter ℕ), fa i ≠ 0 := by
      refine Ultrafilter.eventually_not.2 fun h0 => ha0 ?_
      apply iota.toRingHom.injective
      show iota a = iota 0
      rw [← hfa, map_zero, ← map_zero (Ideal.Quotient.mk (eventuallyZeroIdeal U L))]
      exact Ideal.Quotient.eq.2 (by
        show ∀ᶠ i in (U : Filter ℕ), (fa - 0) i = 0
        filter_upwards [h0] with i hi; simp [hi])
    have hq : a / t ∈ (pl Vf).1 := by
      rw [mem_limit_place_iff hiota hplr Vf (a / t) (fun i => fa i * (ti i)⁻¹) (by
        show mk U (fa * fun i => (ti i)⁻¹) = _
        rw [UltraproductMembership.mk_mul, UltraproductMembership.mk_inv, hfa, htm, map_div₀, div_eq_mul_inv])]
      filter_upwards [h1, h2', hfa0] with i e1 e2 e3
      have hlt := (val_lt_iff _ e3).2 ⟨e1, e2⟩
      have hle := (hti i).2 _ hlt
      rw [← (Vf i).1.valuation_le_one_iff, map_mul, map_inv₀]
      have hv0 : (Vf i).1.valuation (ti i) ≠ 0 := (Valuation.ne_zero_iff _).2 (hti0 i)
      rw [← div_eq_mul_inv]
      exact div_le_one_of_le₀ hle zero_le
    rw [← (pl Vf).1.valuation_le_one_iff, map_div₀] at hq
    have hv0 : (pl Vf).1.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht0
    exact (div_le_one₀ (zero_lt_iff.2 hv0)).1 hq

end UniformizerValuationTransfer
end G
end PadicSections
