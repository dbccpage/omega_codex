import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Approximation.FrobeniusCongruenceBase
import Gln.AnabelianGeometry.Foundations.Valuations.ConjugacyOfPlaces.Approximation
import Gln.AnabelianGeometry.Foundations.Valuations.ConjugacyOfPlaces.RankOne

noncomputable section

namespace PadicSections
namespace G

theorem exists_approx_at_place_one_at_finset (p : ℕ) [Fact p.Prime] (L : IntermediateField (RatFunc (ZMod p)) (HE.RatFuncZModClosure p))
    (W : ValuationSubring (HE.RatFuncZModClosure p)) (hW : W ≠ ⊤) (S : Finset (ValuationSubring (HE.RatFuncZModClosure p)))
    (hSt : ∀ U ∈ S, U ≠ ⊤) (hSd : ∀ U ∈ S, ∃ x ∈ L, ¬ (x ∈ W ↔ x ∈ U)) (x₀ c₀ : HE.RatFuncZModClosure p)
    (hx₀L : x₀ ∈ L) (hx₀W : x₀ ∈ W) (hx₀ : W.valuation (x₀ - c₀) < 1) :
    ∃ f ∈ L, W.valuation (f - c₀) < 1 ∧ ∀ U ∈ S, U.valuation (f - 1) < 1 := by
  classical
  have hS : IsFiniteFunctionFieldSetting p (ZMod p) (RatFunc (ZMod p)) (HE.RatFuncZModClosure p) :=
    ⟨Fact.out, inferInstance, inferInstance, ratFunc_isFunField (ZMod p), inferInstance⟩
  obtain ⟨y, hyL, hyW, hyS⟩ :=
    finitePlaceApproximation_holds p (ZMod p) (RatFunc (ZMod p)) (HE.RatFuncZModClosure p) hS L W S hW hSt hSd
  have hex : ∀ U ∈ S, ∃ N : ℕ, ∀ N' : ℕ, N ≤ N' →
      U.valuation ((x₀ - 1) * (1 - y) ^ N') < 1 := by
    intro U hU
    have hv1 : U.valuation (1 - y) < 1 := by
      rw [show 1 - y = -(y - 1) by ring, Valuation.map_neg]
      exact hyS U hU
    by_cases hx1 : x₀ - 1 = 0
    · exact ⟨0, fun N' _ => by rw [hx1, zero_mul, map_zero]; exact zero_lt_one⟩
    obtain ⟨N, hN⟩ := closurePlacesRankOne_holds p (ZMod p) (RatFunc (ZMod p)) (HE.RatFuncZModClosure p) hS U (hSt U hU)
      (1 - y) (x₀ - 1)⁻¹ hv1 (inv_ne_zero hx1)
    refine ⟨N, fun N' hN' => ?_⟩
    have hb : 0 < U.valuation (x₀ - 1)⁻¹ := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (inv_ne_zero hx1))
    have h1 : U.valuation (1 - y) ^ N' ≤ U.valuation (1 - y) ^ N :=
      pow_le_pow_of_le_one zero_le hv1.le hN'
    rw [show (x₀ - 1) * (1 - y) ^ N' = (1 - y) ^ N' / (x₀ - 1)⁻¹ by rw [div_inv_eq_mul, mul_comm],
      map_div₀, div_lt_one₀ hb, map_pow]
    exact lt_of_le_of_lt h1 hN
  choose! NU hNU using hex
  set N := ∑ U ∈ S, NU U with hNdef
  refine ⟨1 + (x₀ - 1) * (1 - y) ^ N, L.add_mem L.one_mem (L.mul_mem (L.sub_mem hx₀L L.one_mem)
    (pow_mem (L.sub_mem L.one_mem hyL) N)), ?_, fun U hU => ?_⟩
  · have hyW' : y ∈ W := (W.valuation_le_one_iff _).1 hyW.le
    have h1W : 1 - y ∈ W := sub_mem W.one_mem hyW'
    have hr1 : IsLocalRing.residue W ⟨1 - y, h1W⟩ = IsLocalRing.residue W ⟨1, W.one_mem⟩ :=
      (valuation_sub_lt_one_iff_residue_eq W h1W W.one_mem).1 (by
        rw [show 1 - y - 1 = -y by ring, Valuation.map_neg]; exact hyW)
    have h2 : W.valuation ((1 - y) ^ N - 1) < 1 := by
      rw [valuation_sub_lt_one_iff_residue_eq W (W.toSubring.pow_mem h1W N) W.one_mem]
      calc IsLocalRing.residue W ⟨(1 - y) ^ N, W.toSubring.pow_mem h1W N⟩
          = IsLocalRing.residue W ((⟨1 - y, h1W⟩ : W) ^ N) := congrArg _ (Subtype.ext (by simp))
        _ = IsLocalRing.residue W ⟨1, W.one_mem⟩ := by
          rw [map_pow, hr1]
          have : (⟨1, W.one_mem⟩ : W) = 1 := rfl
          rw [this, map_one, one_pow]
    rw [show 1 + (x₀ - 1) * (1 - y) ^ N - c₀ = (x₀ - c₀) + (x₀ - 1) * ((1 - y) ^ N - 1) by ring]
    apply Valuation.map_add_lt _ hx₀
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2
      (sub_mem hx₀W W.one_mem))).trans_lt h2
  · rw [show 1 + (x₀ - 1) * (1 - y) ^ N - 1 = (x₀ - 1) * (1 - y) ^ N by ring]
    exact hNU U hU N (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hU)

end G
end PadicSections
