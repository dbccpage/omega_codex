import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

universe u

namespace PadicSections
namespace O

open PadicSections.B

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem single_apply_push_of_push_eq (s : ConstantPreservingAut₃ k F) {P0 : HPlace k F} (hP : HPlace.push s P0 = P0) (n : ℤ)
    (V : HPlace k F) :
    (Finsupp.single P0 n : HDiv k F) (HPlace.push s V) = (Finsupp.single P0 n : HDiv k F) V := by
  classical
  have e : HPlace.push s V = P0 ↔ V = P0 := by
    constructor
    · intro h; rw [← hP] at h; exact HPlace.push_injective s h
    · rintro rfl; exact hP
  by_cases h : V = P0
  · rw [h, hP]
  · rw [Finsupp.single_apply, Finsupp.single_apply, if_neg (fun h' => h (e.1 h'.symm)),
      if_neg (fun h' => h h'.symm)]

theorem inL_single_map_of_push_eq (s : ConstantPreservingAut₃ k F) {P0 : HPlace k F} (hP : HPlace.push s P0 = P0) (n : ℤ)
    {f : F} (hf : InL (Finsupp.single P0 n) f) : InL (Finsupp.single P0 n) (s.σ f) := by
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push s V = W := ⟨_, HPlace.push_inv s W⟩
  rw [single_apply_push_of_push_eq s hP n V, ← map_zpow₀, HPlace.push_le_iff, map_zpow₀, map_zpow₀,
    RingEquiv.symm_apply_apply]
  exact hf V _ (IsUnif.of_push s V ht)

theorem valuation_uniformizer_zpow_strictAnti (V : HPlace k F) {t : F} (ht : IsUnif V t) :
    StrictAnti (fun n : ℤ => V.1.valuation t ^ n) :=
  zpow_right_strictAnti₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1

theorem isDivOf_eq_of_exists_uniformizer (hu : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {f : F} {D D' : HDiv k F}
    (h1 : IsDivOf k F f D) (h2 : IsDivOf k F f D') : D = D' := by
  ext V
  obtain ⟨t, ht⟩ := hu V
  have e := (h1 V t ht).symm.trans (h2 V t ht)
  exact (valuation_uniformizer_zpow_strictAnti V ht).injective e

theorem valuation_le_uniformizer_zpow_iff₃ (V : HPlace k F) {t : F} (ht : IsUnif V t) {f : F} {D : HDiv k F}
    (hD : IsDivOf k F f D) (z : ℤ) :
    V.1.valuation f ≤ V.1.valuation t ^ z ↔ z ≤ D V := by
  rw [hD V t ht]
  exact (valuation_uniformizer_zpow_strictAnti V ht).le_iff_ge

theorem valuation_lt_uniformizer_zpow_iff (V : HPlace k F) {t : F} (ht : IsUnif V t) {f : F} {D : HDiv k F}
    (hD : IsDivOf k F f D) (z : ℤ) :
    V.1.valuation f < V.1.valuation t ^ z ↔ z < D V := by
  rw [hD V t ht]
  exact (valuation_uniformizer_zpow_strictAnti V ht).lt_iff_gt

theorem valuation_const_eq_one₇ (V : HPlace k F) {c : k} (hc : c ≠ 0) :
    V.1.valuation (algebraMap k F c) = 1 := by
  have h1 : V.1.valuation (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 : V.1.valuation (algebraMap k F c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  have h3 : V.1.valuation (algebraMap k F c) * V.1.valuation (algebraMap k F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm h1 ?_
  by_contra h
  have := mul_lt_one_of_lt_of_le (not_le.1 h) h2
  rw [h3] at this
  exact lt_irrefl _ this

end O
end PadicSections
