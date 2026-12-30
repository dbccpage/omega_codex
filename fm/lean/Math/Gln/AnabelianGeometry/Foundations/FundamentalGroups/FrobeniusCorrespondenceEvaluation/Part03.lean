import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceEvaluation.CorrespondenceStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceConjugation.PrimeFieldConstants
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceEvaluation.FrobeniusFixedElements

noncomputable section

namespace PadicSections
namespace G

theorem kummerValueAtFrobenius_holds : KummerValueAtFrobenius := by
  intro p _ x W n q hFr c hc hXc A B hA hB hAc hBc hq hqd w hw hwq hζ
  have hN : q * ((p ^ n - 1) / q) = p ^ n - 1 := Nat.mul_div_cancel' hqd
  set N := (p ^ n - 1) / q with hNdef
  have hv1 : ∀ y ∈ HE.kSet (K := RatFunc (ZMod p)) p, W.valuation y ≤ 1 := by
    intro y hy
    by_cases h0 : y = 0
    · simp [h0]
    · exact (valuation_eq_one_of_mem_frobeniusPeriodicSet p W hy h0).le
  have hc1 := hv1 c hc
  have hX1 : W.valuation (HE.cX p) ≤ 1 := by
    have e : HE.cX p = (HE.cX p - c) + c := by ring
    rw [e]
    exact Valuation.map_add_le _ hXc.le hc1
  have hunit : ∀ P : Polynomial (HE.RatFuncZModClosure p), (∀ k, P.coeff k ∈ HE.kSet (K := RatFunc (ZMod p)) p) →
      P.eval c ≠ 0 → W.valuation (P.eval c) = 1 ∧ W.valuation (P.eval (HE.cX p)) = 1 ∧
        W.valuation (P.eval (HE.cX p) - P.eval c) < 1 := by
    intro P hP hPc
    have hd := valuation_eval_sub_eval_lt_one W hX1 hc1 hXc P (fun k => hv1 _ (hP k))
    have h1 : W.valuation (P.eval c) = 1 := valuation_eq_one_of_mem_frobeniusPeriodicSet p W (eval_mem_frobeniusPeriodicSet p P hP hc) hPc
    refine ⟨h1, ?_, hd⟩
    have e : P.eval (HE.cX p) = P.eval c + (P.eval (HE.cX p) - P.eval c) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [h1]; exact hd), h1]
  obtain ⟨hAc1, hAX1, hAd⟩ := hunit A hA hAc
  obtain ⟨hBc1, hBX1, hBd⟩ := hunit B hB hBc
  have hw1 : W.valuation w = 1 := by
    refine valueGroup_eq_one_of_pow_eq_one W (m := q) (by omega) ?_
    rw [← Valuation.map_pow, hwq, Valuation.map_div, hAX1, hBX1, div_one]
  have hwW : w ∈ W := (W.valuation_le_one_iff w).mp hw1.le
  have hF := hFr.2.2 w hwW
  have hpn : 1 ≤ p ^ n := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have key1 : W.valuation (x w / w - w ^ (p ^ n - 1)) < 1 := by
    have e : x w / w - w ^ (p ^ n - 1) = (x w - w ^ (p ^ n)) / w := by
      have : w ^ (p ^ n) = w ^ (p ^ n - 1) * w := by
        rw [← pow_succ, Nat.sub_add_cancel hpn]
      rw [this]; field_simp
    rw [e, Valuation.map_div, hw1, div_one]
    exact hF
  have key2 : w ^ (p ^ n - 1) = (A.eval (HE.cX p) / B.eval (HE.cX p)) ^ N := by
    rw [← hN, pow_mul, hwq]
  have hBX0 : B.eval (HE.cX p) ≠ 0 := by
    intro h; rw [h, Valuation.map_zero] at hBX1; exact zero_ne_one hBX1
  have hab : W.valuation (A.eval (HE.cX p) / B.eval (HE.cX p) - A.eval c / B.eval c) < 1 := by
    have e : A.eval (HE.cX p) / B.eval (HE.cX p) - A.eval c / B.eval c =
        ((A.eval (HE.cX p) - A.eval c) * B.eval c + (-(A.eval c * (B.eval (HE.cX p) - B.eval c)))) /
          (B.eval (HE.cX p) * B.eval c) := by
      field_simp; ring
    rw [e, Valuation.map_div, Valuation.map_mul, hBX1, hBc1, mul_one, div_one]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [Valuation.map_mul, hBc1, mul_one]; exact hAd
    · rw [Valuation.map_neg, Valuation.map_mul, hAc1, one_mul]; exact hBd
  have key3 : W.valuation ((A.eval (HE.cX p) / B.eval (HE.cX p)) ^ N - (A.eval c / B.eval c) ^ N) < 1 :=
    valuation_pow_sub_pow_lt_one_of_le_one W (by rw [Valuation.map_div, hAX1, hBX1, div_one])
      (by rw [Valuation.map_div, hAc1, hBc1, div_one]) hab N
  have hlt : W.valuation (x w / w - (A.eval c / B.eval c) ^ N) < 1 := by
    have e : x w / w - (A.eval c / B.eval c) ^ N = (x w / w - w ^ (p ^ n - 1)) +
        ((A.eval (HE.cX p) / B.eval (HE.cX p)) ^ N - (A.eval c / B.eval c) ^ N) := by
      rw [key2]; ring
    rw [e]; exact Valuation.map_add_lt _ key1 key3
  have hζS : x w / w ∈ frobeniusPeriodicSet (F := HE.RatFuncZModClosure p) p := by
    refine ⟨n, hFr.1, ?_⟩
    have : p ^ n = q * N + 1 := by omega
    rw [this, pow_succ, pow_mul, hζ, one_pow, one_mul]
  have hrS : (A.eval c / B.eval c) ^ N ∈ frobeniusPeriodicSet (F := HE.RatFuncZModClosure p) p :=
    pow_mem_frobeniusPeriodicSet p (div_mem_frobeniusPeriodicSet p (eval_mem_frobeniusPeriodicSet p A hA hc) (eval_mem_frobeniusPeriodicSet p B hB hc)) N
  by_contra hne
  have h1 := valuation_eq_one_of_mem_frobeniusPeriodicSet p W (sub_mem_frobeniusPeriodicSet p hζS hrS) (sub_ne_zero.mpr hne)
  rw [h1] at hlt
  exact lt_irrefl _ hlt

end G
end PadicSections
