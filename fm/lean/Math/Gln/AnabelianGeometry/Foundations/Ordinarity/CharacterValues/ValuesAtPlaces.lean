import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.Model
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ClassicalTheorems

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem exists_uniformizer_of_isAlgClosed [IsAlgClosed k] (hD1 : PlacesHaveDegreeOne.{u}) (hDP : PrincipalDivisorDegreeZero₄.{u})
    (hF : IsFunField k F) (V : HPlace k F) : ∃ t : F, IsUnif V t := by
  classical
  by_contra h
  simp only [not_exists] at h
  have hP : (Finsupp.single V (1 : ℤ)) ∈ Prin k F := by
    refine ⟨1, one_ne_zero, fun W t ht => ?_⟩
    by_cases hW : W = V
    · subst hW; exact absurd ht (h t)
    · rw [Finsupp.single_apply, if_neg (Ne.symm hW)]; simp
  have h1 := hDP k F hF _ hP
  simp [HDiv.deg, Finsupp.sum_single_index, hD1 k F hF V] at h1

theorem valuation_eq_one_of_isDivOf_eq_zero {V : HPlace k F} (hU : ∃ t : F, IsUnif V t) {f : F} {D : HDiv k F}
    (hf : IsDivOf k F f D) (h0 : D V = 0) : V.1.valuation f = 1 := by
  obtain ⟨t, ht⟩ := hU
  rw [hf V t ht, h0, zpow_zero]

theorem valuation_le_one_of_isDivOf_nonneg {V : HPlace k F} (hU : ∃ t : F, IsUnif V t) {f : F} {D : HDiv k F}
    (hf : IsDivOf k F f D) (h0 : 0 ≤ D V) : V.1.valuation f ≤ 1 := by
  obtain ⟨t, ht⟩ := hU
  rw [hf V t ht]
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
  rw [hn, zpow_natCast]
  exact pow_le_one₀ zero_le ht.1.le

theorem valuation_lt_one_of_isDivOf_pos {V : HPlace k F} (hU : ∃ t : F, IsUnif V t) {f : F} {D : HDiv k F}
    (hf : IsDivOf k F f D) (h0 : 0 < D V) : V.1.valuation f < 1 := by
  obtain ⟨t, ht⟩ := hU
  rw [hf V t ht]
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0.le
  have hn0 : n ≠ 0 := by omega
  rw [hn, zpow_natCast]
  exact pow_lt_one₀ zero_le ht.1 hn0

theorem placeValue_eq_of_valuation_sub_lt_one₂ (V : HPlace k F) {a : F} {c : k}
    (h : V.1.valuation (a - algebraMap k F c) < 1) : PlaceValue₂ V a = c := by
  have hs : V.1.valuation (a - algebraMap k F (PlaceValue₂ V a)) < 1 :=
    Classical.epsilon_spec (p := fun c : k => V.1.valuation (a - algebraMap k F c) < 1) ⟨c, h⟩
  by_contra hne
  have h1 : V.1.valuation (algebraMap k F (PlaceValue₂ V a - c)) = 1 := CPDeg1_vconst V (sub_ne_zero.2 hne)
  have h2 : algebraMap k F (PlaceValue₂ V a - c) = (a - algebraMap k F c) - (a - algebraMap k F (PlaceValue₂ V a)) := by
    rw [map_sub]; ring
  have h3 := Valuation.map_sub V.1.valuation (a - algebraMap k F c) (a - algebraMap k F (PlaceValue₂ V a))
  rw [← h2, h1] at h3
  exact absurd h3 (not_le.2 (max_lt h hs))

theorem valuation_sub_placeValue_lt_one₃ [IsAlgClosed k] (hF : IsFunField k F) (V : HPlace k F) {a : F}
    (ha : a ∈ V.1) : V.1.valuation (a - algebraMap k F (PlaceValue₂ V a)) < 1 := by
  obtain ⟨c, hc⟩ := CPDeg1_value hF V ha
  rw [placeValue_eq_of_valuation_sub_lt_one₂ V hc]; exact hc

theorem placeValue_algebraMap₃ (V : HPlace k F) (c : k) : PlaceValue₂ V (algebraMap k F c) = c :=
  placeValue_eq_of_valuation_sub_lt_one₂ V (by simp)

theorem placeValue_one_eq_one₂ (V : HPlace k F) : PlaceValue₂ V (1 : F) = 1 := by
  have := placeValue_algebraMap₃ V (1 : k); rwa [map_one] at this

theorem placeValue_mul₄ [IsAlgClosed k] (hF : IsFunField k F) (V : HPlace k F) {a b : F}
    (ha : a ∈ V.1) (hb : b ∈ V.1) : PlaceValue₂ V (a * b) = PlaceValue₂ V a * PlaceValue₂ V b := by
  apply placeValue_eq_of_valuation_sub_lt_one₂
  have h1 := valuation_sub_placeValue_lt_one₃ hF V ha
  have h2 := valuation_sub_placeValue_lt_one₃ hF V hb
  have e : a * b - algebraMap k F (PlaceValue₂ V a * PlaceValue₂ V b) =
      a * (b - algebraMap k F (PlaceValue₂ V b)) + algebraMap k F (PlaceValue₂ V b) * (a - algebraMap k F (PlaceValue₂ V a)) := by
    rw [map_mul]; ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 ha)) h2
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 _))) h1

theorem placeValue_ne_zero_of_valuation_eq_one [IsAlgClosed k] (hF : IsFunField k F) (V : HPlace k F) {a : F}
    (ha : V.1.valuation a = 1) : PlaceValue₂ V a ≠ 0 := by
  intro h0
  have h1 := valuation_sub_placeValue_lt_one₃ hF V ((V.1.valuation_le_one_iff _).1 ha.le)
  rw [h0, map_zero, sub_zero, ha] at h1
  exact lt_irrefl _ h1

theorem inv_mem_place_of_valuation_eq_one {V : HPlace k F} {a : F} (ha : V.1.valuation a = 1) : a⁻¹ ∈ V.1 := by
  rw [← V.1.valuation_le_one_iff, map_inv₀, ha, inv_one]

theorem placeValue_inv₂ [IsAlgClosed k] (hF : IsFunField k F) (V : HPlace k F) {a : F}
    (ha : V.1.valuation a = 1) : PlaceValue₂ V a⁻¹ = (PlaceValue₂ V a)⁻¹ := by
  have ha0 : a ≠ 0 := by intro h; rw [h, map_zero] at ha; exact zero_ne_one ha
  have hm := placeValue_mul₄ hF V ((V.1.valuation_le_one_iff _).1 ha.le) (inv_mem_place_of_valuation_eq_one ha)
  rw [mul_inv_cancel₀ ha0, placeValue_one_eq_one₂] at hm
  exact (eq_inv_of_mul_eq_one_right hm.symm)

end O
end PadicSections
