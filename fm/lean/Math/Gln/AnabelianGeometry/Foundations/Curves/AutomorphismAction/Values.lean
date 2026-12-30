import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismAction.PushforwardDimension
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties
namespace ExpansionUnderAutomorphism

open PadicSections.B GaloisActionLift DivisorPushAutomorphism

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

theorem laurentCoeff_eq_of_isExp₂ {V : C.CurvePlace₂} {t f : C.F} {a : ℤ → Ω} (hu : ∃! a, C.IsExp V t f a)
    (ha : C.IsExp V t f a) (j : ℤ) : C.cf V t j f = a j := by
  unfold Cv.cf
  rw [dif_pos ⟨a, ha⟩]
  rw [hu.unique (Classical.choose_spec (⟨a, ha⟩ : ∃ a, C.IsExp V t f a)) ha]

theorem isExp_push (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) {V : C.CurvePlace₂} {t f : C.F} {a : ℤ → Ω}
    (ha : C.IsExp V t f a) :
    C.IsExp (C.gp σ V) ((C.lift σ).σ t) ((C.lift σ).σ f) (fun i => σ (a i)) := by
  obtain ⟨M, hM, hN⟩ := ha
  refine ⟨M, fun i hi => by simp [hM i hi], fun N => ?_⟩
  have e : (C.lift σ).σ f - ∑ i ∈ Finset.Icc (-(N : ℤ)) M,
      algebraMap Ω C.F (σ (a i)) * ((C.lift σ).σ t) ^ (-i) =
      (C.lift σ).σ (f - ∑ i ∈ Finset.Icc (-(N : ℤ)) M, algebraMap Ω C.F (a i) * t ^ (-i)) := by
    rw [map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_zpow₀, lift_alg C hC]
  rw [e, ← map_zpow₀]
  change (HPlace.push (C.lift σ) V).1.valuation _ ≤ (HPlace.push (C.lift σ) V).1.valuation _
  rw [HPlace.push_le_iff, RingEquiv.symm_apply_apply, map_zpow₀, RingEquiv.symm_apply_apply,
    map_zpow₀]
  exact hN N

theorem val_const (V : C.CurvePlace₂) {c : Ω} (hc : c ≠ 0) : V.1.valuation (algebraMap Ω C.F c) = 1 := by
  have h1 : V.1.valuation (algebraMap Ω C.F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 : V.1.valuation (algebraMap Ω C.F c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  have h3 : V.1.valuation (algebraMap Ω C.F c) * V.1.valuation (algebraMap Ω C.F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  by_contra hne
  have hlt : V.1.valuation (algebraMap Ω C.F c) < 1 := lt_of_le_of_ne h1 hne
  have : V.1.valuation (algebraMap Ω C.F c) * V.1.valuation (algebraMap Ω C.F c⁻¹) < 1 :=
    mul_lt_one_of_lt_of_le hlt h2
  rw [h3] at this; exact lt_irrefl _ this

theorem placeValue_eq_of_valuation_sub_lt_one₅ (V : C.CurvePlace₂) {f : C.F} {a : Ω} (h : V.1.valuation (f - algebraMap Ω C.F a) < 1) :
    C.vl V f = a := by
  unfold Cv.vl
  rw [dif_pos ⟨a, h⟩]
  have hb := Classical.choose_spec (⟨a, h⟩ : ∃ a : Ω, V.1.valuation (f - algebraMap Ω C.F a) < 1)
  set b := Classical.choose (⟨a, h⟩ : ∃ a : Ω, V.1.valuation (f - algebraMap Ω C.F a) < 1)
  by_contra hne
  have hd : V.1.valuation (algebraMap Ω C.F (a - b)) < 1 := by
    have : algebraMap Ω C.F (a - b) = (f - algebraMap Ω C.F b) - (f - algebraMap Ω C.F a) := by
      rw [map_sub]; ring
    rw [this]
    exact lt_of_le_of_lt (V.1.valuation.map_sub _ _) (max_lt hb h)
  rw [val_const C V (sub_ne_zero.2 (Ne.symm hne))] at hd
  exact lt_irrefl _ hd

end ExpansionUnderAutomorphism
end PadicSections.G.ThetaVarieties
