import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NoInvolution.Involution

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace PlaceValueProductConjugate

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {C : Cv k Ω}

theorem const_val (V : C.CurvePlace₂) {x : Ω} (hx : x ≠ 0) : V.1.valuation (algebraMap Ω C.F x) = 1 := by
  have h1 : algebraMap Ω C.F x ∈ V.1 := V.2.1 x
  have h2 : algebraMap Ω C.F x⁻¹ ∈ V.1 := V.2.1 x⁻¹
  have a1 := (ValuationSubring.valuation_le_one_iff V.1 _).2 h1
  have a2 := (ValuationSubring.valuation_le_one_iff V.1 _).2 h2
  have hm : V.1.valuation (algebraMap Ω C.F x) * V.1.valuation (algebraMap Ω C.F x⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hx, map_one, map_one]
  by_contra hne
  have hlt : V.1.valuation (algebraMap Ω C.F x) < 1 := lt_of_le_of_ne a1 hne
  have := mul_lt_one_of_lt_of_le hlt a2
  rw [hm] at this
  exact lt_irrefl _ this

theorem const_lt (V : C.CurvePlace₂) {x : Ω} (h : V.1.valuation (algebraMap Ω C.F x) < 1) : x = 0 := by
  by_contra hx
  rw [const_val V hx] at h
  exact lt_irrefl _ h

theorem value_eq_of_valuation_lt_one (V : C.CurvePlace₂) {f : C.F} {a : Ω} (h : V.1.valuation (f - algebraMap Ω C.F a) < 1) :
    C.vl V f = a := by
  have hex : ∃ b : Ω, V.1.valuation (f - algebraMap Ω C.F b) < 1 := ⟨a, h⟩
  unfold Cv.vl
  rw [dif_pos hex]
  have hb := Classical.choose_spec hex
  have hd : V.1.valuation (algebraMap Ω C.F (a - Classical.choose hex)) < 1 := by
    have e : algebraMap Ω C.F (a - Classical.choose hex) =
        (f - algebraMap Ω C.F (Classical.choose hex)) - (f - algebraMap Ω C.F a) := by
      rw [map_sub]; ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hb h)
  have := const_lt V hd
  exact (sub_eq_zero.1 this).symm

theorem valuation_sub_value_lt_one₂ (V : C.CurvePlace₂) {f : C.F} (h : ∃ a : Ω, V.1.valuation (f - algebraMap Ω C.F a) < 1) :
    V.1.valuation (f - algebraMap Ω C.F (C.vl V f)) < 1 := by
  obtain ⟨a, ha⟩ := h
  rw [value_eq_of_valuation_lt_one V ha]; exact ha

theorem value_algebraMap_eq (V : C.CurvePlace₂) (a : Ω) : C.vl V (algebraMap Ω C.F a) = a :=
  value_eq_of_valuation_lt_one V (by rw [sub_self, map_zero]; exact zero_lt_one)

theorem value_add_of_valuation_lt_one (V : C.CurvePlace₂) {f g : C.F} {a b : Ω} (ha : V.1.valuation (f - algebraMap Ω C.F a) < 1)
    (hb : V.1.valuation (g - algebraMap Ω C.F b) < 1) : C.vl V (f + g) = a + b := by
  apply value_eq_of_valuation_lt_one
  have e : f + g - algebraMap Ω C.F (a + b) = (f - algebraMap Ω C.F a) + (g - algebraMap Ω C.F b) := by
    rw [map_add]; ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ha hb)

theorem value_mul_of_valuation_lt_one (V : C.CurvePlace₂) {f g : C.F} {a b : Ω} (ha : V.1.valuation (f - algebraMap Ω C.F a) < 1)
    (hb : V.1.valuation (g - algebraMap Ω C.F b) < 1) (hg : g ∈ V.1) : C.vl V (f * g) = a * b := by
  apply value_eq_of_valuation_lt_one
  have e : f * g - algebraMap Ω C.F (a * b) =
      (f - algebraMap Ω C.F a) * g + algebraMap Ω C.F a * (g - algebraMap Ω C.F b) := by
    rw [map_mul]; ring
  rw [e]
  have hg1 := (ValuationSubring.valuation_le_one_iff V.1 g).2 hg
  have ha1 := (ValuationSubring.valuation_le_one_iff V.1 _).2 (V.2.1 a)
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]; exact mul_lt_one_of_lt_of_le ha hg1
  · rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le hb ha1

theorem vl_gp_lift_eq (h0 : C.IsCurveModel) (σ : Ω ≃ₐ[k] Ω) (V : C.CurvePlace₂) {f : C.F} {a : Ω}
    (ha : V.1.valuation (f - algebraMap Ω C.F a) < 1) :
    C.vl (C.gp σ V) ((C.lift σ).σ f) = σ a := by
  apply value_eq_of_valuation_lt_one
  have hl := (h0.2.2.2.2.2.2.1 σ).1
  change (B.HPlace.push (C.lift σ) V).1.valuation _ < 1
  have := (B.HPlace.push_lt_iff (C.lift σ) V ((C.lift σ).σ f - algebraMap Ω C.F (σ a)) 1).2
  apply this
  rw [map_one, map_sub, RingEquiv.symm_apply_apply]
  have e : (C.lift σ).σ.symm (algebraMap Ω C.F (σ a)) = algebraMap Ω C.F a := by
    rw [RingEquiv.symm_apply_eq, hl a]
  rw [e]
  exact ha

end PlaceValueProductConjugate

end PadicSections.G.Mv
