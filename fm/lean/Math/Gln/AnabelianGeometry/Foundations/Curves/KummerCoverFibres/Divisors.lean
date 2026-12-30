import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.Curves.FieldMap.Statement
import Gln.AnabelianGeometry.Foundations.FunctionFields.KummerCover.ValuationLemmas
import Gln.AnabelianGeometry.Foundations.FunctionFields.KummerCover.PlaceTrace

namespace PadicSections
namespace G

open PadicSections.B

section One

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem valuation_unif_zpow_inj₂ {V : HPlace k F} {t : F} (ht : IsUnif V t) {a b : ℤ}
    (h : V.1.valuation t ^ a = V.1.valuation t ^ b) : a = b := by
  have h0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have h1 : V.1.valuation t ≠ 1 := ne_of_lt ht.1
  exact zpow_right_injective₀ (zero_lt_iff.2 h0) h1 h

theorem isDivOf_unique₄ (hu : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {f : F} {D D' : HDiv k F}
    (hD : IsDivOf k F f D) (hD' : IsDivOf k F f D') : D = D' := by
  ext V
  obtain ⟨t, ht⟩ := hu V
  exact valuation_unif_zpow_inj₂ ht ((hD V t ht).symm.trans (hD' V t ht))

theorem isDivOf_mul₄ {f g : F} {D E : HDiv k F} (hf : IsDivOf k F f D) (hg : IsDivOf k F g E) :
    IsDivOf k F (f * g) (D + E) := fun V t ht => by
  rw [map_mul, hf V t ht, hg V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

theorem isDivOf_algebraMap_zero₃ {c : k} (hc : c ≠ 0) : IsDivOf k F (algebraMap k F c) 0 := fun V t _ => by
  rw [Finsupp.zero_apply, zpow_zero]
  refine PadicSections.H.valuation_eq_one_of_mem_of_inv_mem₂₃ ((_root_.map_ne_zero _).2 hc) (V.2.1 c) ?_
  rw [← map_inv₀]; exact V.2.1 _

theorem isDivOf_algebraMap_mul {c : k} (hc : c ≠ 0) {f : F} {D : HDiv k F} (hf : IsDivOf k F f D) :
    IsDivOf k F (algebraMap k F c * f) D := by
  simpa using isDivOf_mul₄ (isDivOf_algebraMap_zero₃ (F := F) hc) hf

theorem ne_zero_of_isDivOf₃ (hu : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) [Nonempty (HPlace k F)]
    {f : F} {D : HDiv k F} (hf : IsDivOf k F f D) : f ≠ 0 := by
  rintro rfl
  obtain ⟨V⟩ := ‹Nonempty (HPlace k F)›
  obtain ⟨t, ht⟩ := hu V
  have h := hf V t ht
  rw [map_zero] at h
  exact zpow_ne_zero _ (Voc_unif_ne_zero V ht) h.symm

end One

end G
end PadicSections

namespace PadicSections
namespace G

open PadicSections.B

section Two

variable {k F F₁ : Type} [Field k] [Field F] [Field F₁] [Algebra k F] [Algebra F F₁] [Algebra k F₁]

theorem valuation_algebraMap_eq_one_of_liesOver {W : HPlace k F₁} {V : HPlace k F} (hO : PlaceLiesOver₂ W V) {u : F}
    (hu : V.1.valuation u = 1) : W.1.valuation (algebraMap F F₁ u) = 1 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have h1 : u ∈ V.1 := (ValuationSubring.valuation_le_one_iff _ _).1 hu.le
  have h2 : u⁻¹ ∈ V.1 := (ValuationSubring.valuation_le_one_iff _ _).1 (by rw [map_inv₀, hu, inv_one])
  refine PadicSections.H.valuation_eq_one_of_mem_of_inv_mem₂₃ ((_root_.map_ne_zero _).2 hu0) ((hO u).1 h1) ?_
  rw [← map_inv₀]; exact (hO _).1 h2

theorem valuation_lt_one_iff_of_liesOver {W : HPlace k F₁} {V : HPlace k F} (hO : PlaceLiesOver₂ W V) {g : F} (hg : g ≠ 0) :
    V.1.valuation g < 1 ↔ W.1.valuation (algebraMap F F₁ g) < 1 := by
  rw [PadicSections.H.valuation_lt_one_iff_inv_notMem₁₂ _ hg, PadicSections.H.valuation_lt_one_iff_inv_notMem₁₂ _ ((_root_.map_ne_zero _).2 hg),
    ← map_inv₀, hO]

theorem valuation_le_one_iff_of_liesOver {W : HPlace k F₁} {V : HPlace k F} (hO : PlaceLiesOver₂ W V) (g : F) :
    V.1.valuation g ≤ 1 ↔ W.1.valuation (algebraMap F F₁ g) ≤ 1 := by
  rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, hO]

theorem isDivOf_algebraMap_apply_eq_ramificationIdx_mul {W : HPlace k F₁} {V : HPlace k F} (hO : PlaceLiesOver₂ W V) {t : F} {t₁ : F₁}
    (ht : IsUnif V t) (ht₁ : IsUnif W t₁) {e : ℤ}
    (he : W.1.valuation (algebraMap F F₁ t) = W.1.valuation t₁ ^ e) {g : F} {D : HDiv k F}
    {D₁ : HDiv k F₁} (hD : IsDivOf k F g D) (hD₁ : IsDivOf k F₁ (algebraMap F F₁ g) D₁) :
    D₁ W = e * D V := by
  have ht0 : t ≠ 0 := PadicSections.H.uniformizer_ne_zero₇ ht
  have hvt : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have hg0 : g ≠ 0 := by
    rintro rfl
    have h := hD V t ht
    rw [map_zero] at h
    exact zpow_ne_zero _ hvt h.symm
  set n := D V
  have hu : V.1.valuation (g / t ^ n) = 1 := by
    rw [map_div₀, map_zpow₀, ← hD V t ht, div_self ((Valuation.ne_zero_iff _).2 hg0)]
  have hu1 := valuation_algebraMap_eq_one_of_liesOver hO hu
  have hsplit : algebraMap F F₁ g = algebraMap F F₁ (g / t ^ n) * (algebraMap F F₁ t) ^ n := by
    rw [← map_zpow₀, ← map_mul, div_mul_cancel₀ _ (zpow_ne_zero _ ht0)]
  have h1 : W.1.valuation (algebraMap F F₁ g) = W.1.valuation t₁ ^ (e * n) := by
    rw [hsplit, map_mul, hu1, one_mul, map_zpow₀, he, zpow_mul]
  have h2 := hD₁ W t₁ ht₁
  exact valuation_unif_zpow_inj₂ ht₁ (h2.symm.trans h1)

end Two

end G
end PadicSections
