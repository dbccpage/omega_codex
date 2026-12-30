import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Automorphisms.InvariantPlaceSet
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.GaloisEquivariance
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem valuation_map_lt_one_iff_of_push_eq (β : ConstantPreservingAut₃ k F) (V : HPlace k F) (hV : HPlace.push β V = V) (y : F) :
    V.1.valuation (β.σ y) < 1 ↔ V.1.valuation y < 1 := by
  have h := HPlace.push_lt_iff β V (β.σ y) 1
  rw [hV] at h
  simpa using h

theorem valuation_map_sub_lt_one_of_push_eq [IsAlgClosed k] (hF : IsFunField k F) (β : ConstantPreservingAut₃ k F)
    (hβ : ∀ c : k, β.σ (algebraMap k F c) = algebraMap k F c) (V : HPlace k F)
    (hV : HPlace.push β V = V) {f : F} (hf : f ∈ V.1) : V.1.valuation (β.σ f - f) < 1 := by
  obtain ⟨c, hc⟩ := CPDeg1_value hF V hf
  have h1 : V.1.valuation (β.σ (f - algebraMap k F c)) < 1 := (valuation_map_lt_one_iff_of_push_eq β V hV _).2 hc
  rw [map_sub, hβ c] at h1
  have e : β.σ f - f = (β.σ f - algebraMap k F c) - (f - algebraMap k F c) := by ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 hc)

theorem inL_mono_divisor₄ {A B : HDiv k F} (hAB : A ≤ B) {f : F} (hf : InL A f) : InL B f :=
  fun V t ht => (hf V t ht).trans ((valuation_uniformizer_zpow_le_iff₃ V ht _ _).2 (by have := hAB V; omega))

theorem isDivOf_unique_of_exists_uniformizer (hu : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {f : F}
    {X Y : HDiv k F} (hX : IsDivOf k F f X) (hY : IsDivOf k F f Y) : X = Y := by
  ext V
  obtain ⟨t, ht⟩ := hu V
  have e := (hX V t ht).symm.trans (hY V t ht)
  have a := (valuation_uniformizer_zpow_le_iff₃ V ht _ _).1 e.le
  have b := (valuation_uniformizer_zpow_le_iff₃ V ht _ _).1 e.ge
  omega

theorem mem_place_of_isDivOf_nonneg (hu : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {f : F} {X : HDiv k F}
    (hX : IsDivOf k F f X) {V : HPlace k F} (hV : 0 ≤ X V) : f ∈ V.1 := by
  obtain ⟨t, ht⟩ := hu V
  rw [← V.1.valuation_le_one_iff, hX V t ht]
  have := (valuation_uniformizer_zpow_le_iff₃ V ht (X V) 0).2 hV
  simpa using this

theorem one_le_divisor_of_valuation_lt_one₂ (hu : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {f : F} {X : HDiv k F}
    (hX : IsDivOf k F f X) {V : HPlace k F} (hV : V.1.valuation f < 1) : 1 ≤ X V := by
  obtain ⟨t, ht⟩ := hu V
  rw [hX V t ht] at hV
  by_contra hc
  have := (valuation_uniformizer_zpow_le_iff₃ V ht 0 (X V)).2 (by omega)
  rw [zpow_zero] at this
  exact absurd hV (not_lt.2 this)

theorem aut_eq_id_of_fixes_all_places [IsAlgClosed k] (hF : IsFunField k F)
    (hu : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hdiv : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) (hinf : Infinite (HPlace k F))
    (β : ConstantPreservingAut₃ k F) (hβ : ∀ c : k, β.σ (algebraMap k F c) = algebraMap k F c)
    (hall : ∀ V, HPlace.push β V = V) (x : F) : β.σ x = x := by
  classical
  by_contra hne
  have h0 : β.σ x - x ≠ 0 := sub_ne_zero.2 hne
  have hx0 : x ≠ 0 := by rintro rfl; exact hne (map_zero _)
  obtain ⟨H, hH⟩ := hdiv _ h0
  obtain ⟨X, hX⟩ := hdiv _ hx0
  obtain ⟨V, hV⟩ := Infinite.exists_notMem_finset (H.support ∪ X.support)
  simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hV
  have hxV : x ∈ V.1 := mem_place_of_isDivOf_nonneg hu hX (by rw [hV.2])
  have h1 := valuation_map_sub_lt_one_of_push_eq hF β hβ V (hall V) hxV
  rw [valuation_eq_one_of_isDivOf_apply_zero hu hH hV.1] at h1
  exact lt_irrefl _ h1

end

end O
end PadicSections
