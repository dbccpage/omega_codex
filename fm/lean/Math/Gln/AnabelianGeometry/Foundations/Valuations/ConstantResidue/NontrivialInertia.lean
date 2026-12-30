import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantResidue.TrivialValuationCriterion

noncomputable section

namespace PadicSections
namespace G
namespace HE

variable (p : ℕ) [Fact p.Prime]

open Polynomial

theorem inertialResidue_ratfunc (W : ValuationSubring (RatFuncZModClosure p)) (hX : cX p ∈ W)
    (hno : ∀ c ∈ kSet (K := RatFunc (ZMod p)) p, ¬ W.valuation (cX p - c) < 1)
    (r : RatFunc (ZMod p)) : algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p) r ∈ W := by
  have hev : ∀ f : (ZMod p)[X], algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)
      (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) f) = aeval (cX p) f := by
    intro f
    rw [← RatFunc.aeval_X_left_eq_algebraMap, cX, aeval_algebraMap_apply]
  rw [← RatFunc.num_div_denom r, map_div₀, hev, hev, ← W.valuation_le_one_iff, map_div₀,
    noConstantResidue_poly p W hX hno _ (RatFunc.denom_ne_zero r), div_one]
  by_cases h0 : r.num = 0
  · rw [h0, map_zero, map_zero]; exact zero_le
  · rw [noConstantResidue_poly p W hX hno _ h0]

theorem mem_of_no_constant_residue (W : ValuationSubring (RatFuncZModClosure p)) (hX : cX p ∈ W)
    (hno : ∀ c ∈ kSet (K := RatFunc (ZMod p)) p, ¬ W.valuation (cX p - c) < 1)
    (a : RatFuncZModClosure p) : a ∈ W := by
  classical
  have hi : IsIntegral (RatFunc (ZMod p)) a := Algebra.IsIntegral.isIntegral a
  obtain ⟨f, hfm, hfa⟩ := hi
  have hl : f.map (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)) ∈ lifts W.subtype := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_map]
    exact ⟨⟨_, inertialResidue_ratfunc p W hX hno _⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_degree_eq_and_monic hl (hfm.map _)
  have hint : IsIntegral W a := by
    refine ⟨q, hqm, ?_⟩
    rw [eval₂_eq_eval_map]
    have : q.map (algebraMap W (RatFuncZModClosure p)) = f.map (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)) := hq
    rw [this, eval_map_algebraMap]
    exact hfa
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := W) (K := RatFuncZModClosure p)).mp hint
  rw [← hy]; exact y.2

theorem exists_const_residue_X_of_nontrivial_inertia (W : ValuationSubring (RatFuncZModClosure p)) (hW : ∃ x : RatFuncZModGaloisGroup p, x ≠ 1 ∧ InertAt x W)
    (hX : cX p ∈ W) : ∃ c ∈ kSet (K := RatFunc (ZMod p)) p, W.valuation (cX p - c) < 1 := by
  by_contra h
  have hno : ∀ c ∈ kSet (K := RatFunc (ZMod p)) p, ¬ W.valuation (cX p - c) < 1 :=
    fun c hc hl => h ⟨c, hc, hl⟩
  obtain ⟨x, hx1, hxI⟩ := hW
  have hb : ∃ b, x b ≠ b := by
    by_contra hb
    push Not at hb
    exact hx1 (AlgEquiv.ext hb)
  obtain ⟨b, hb⟩ := hb
  have hne : x b - b ≠ 0 := sub_ne_zero.mpr hb
  have hv1 : W.valuation (x b - b) ≤ 1 :=
    (W.valuation_le_one_iff _).mpr (mem_of_no_constant_residue p W hX hno _)
  have hv2 : W.valuation (x b - b)⁻¹ ≤ 1 :=
    (W.valuation_le_one_iff _).mpr (mem_of_no_constant_residue p W hX hno _)
  have hlt := hxI.2 b (mem_of_no_constant_residue p W hX hno b)
  rw [map_inv₀] at hv2
  have hpos : 0 < W.valuation (x b - b) := by
    rw [zero_lt_iff]; exact (_root_.map_ne_zero _).mpr hne
  have : 1 ≤ W.valuation (x b - b) := by
    have := mul_le_mul_right hv2 (W.valuation (x b - b))
    rwa [mul_inv_cancel₀ hpos.ne', mul_one] at this
  exact absurd hlt (not_lt.mpr this)

end HE
end G
end PadicSections
