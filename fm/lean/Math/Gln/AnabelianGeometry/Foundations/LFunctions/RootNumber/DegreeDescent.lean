import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.RootNumber.FiniteSums

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem traceSumTerm_mul_pow_eq_pow_pred (pi : B.HPlace ka K → Kˣ) (y : HE.GK K → PadicAlgCl l)
    (χ : Ide ka K →* (PadicAlgCl l)ˣ) {e n : ℕ} (hn : 1 ≤ n) (x : B.HPlace ka K)
    (hd : x.deg ∣ e * l ^ (n - 1)) (hd0 : 0 < x.deg) :
    traceSumTerm pi y χ (e * l ^ n) x = traceSumTerm pi (fun t => y (t ^ l)) (χ ^ l) (e * l ^ (n - 1)) x := by
  obtain ⟨c, hc⟩ := hd
  have h1 : e * l ^ (n - 1) / x.deg = c := by rw [hc, Nat.mul_div_cancel_left c hd0]
  have h2 : e * l ^ n / x.deg = c * l := by
    have : e * l ^ n = x.deg * (c * l) := by
      rw [← mul_assoc, ← hc, mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
    rw [this, Nat.mul_div_cancel_left _ hd0]
  simp only [traceSumTerm, h1, h2]
  rw [MonoidHom.pow_apply, Units.val_pow_eq_pow_val, ← pow_mul, ← pow_mul, mul_comm l c]

theorem norm_tS_sub_tS_pow_pred_le (hF : DivisorPlaceFiniteness ka K) (pi : B.HPlace ka K → Kˣ) (S : Finset (B.HPlace ka K))
    (y : HE.GK K → PadicAlgCl l) (χ : Ide ka K →* (PadicAlgCl l)ˣ)
    (hχ : ∀ z, ‖(χ z : PadicAlgCl l)‖ = 1) {Bd : ℝ} (hB : 0 ≤ Bd) (hy : ∀ t, ‖y t‖ ≤ Bd)
    {e n : ℕ} (he : 0 < e) (hn : 1 ≤ n) :
    ‖tS pi S y χ (e * l ^ n) - tS pi S (fun t => y (t ^ l)) (χ ^ l) (e * l ^ (n - 1))‖ ≤
      ‖(l : PadicAlgCl l)‖ ^ n * Bd := by
  have hl0 : 0 < l := (Fact.out : l.Prime).pos
  have hm1 : 0 < e * l ^ n := Nat.mul_pos he (pow_pos hl0 _)
  have hm0 : 0 < e * l ^ (n - 1) := Nat.mul_pos he (pow_pos hl0 _)
  rw [tS_eq_sum_traceSumTerm hF pi S _ _ hm1, tS_eq_sum_traceSumTerm hF pi S _ _ hm0]
  set s1 := placesDegreeDvd hF (e * l ^ (n - 1))
  set s2 := placesDegreeDvd hF (e * l ^ n)
  have hsub : s1 ⊆ s2 := fun x hx => by
    rw [mem_placesDegreeDvd_iff hF hm1]
    exact ((mem_placesDegreeDvd_iff hF hm0 x).1 hx).trans
      (mul_dvd_mul_left e (pow_dvd_pow l (Nat.sub_le n 1)))
  have hre : (∑ x ∈ s1, if x ∉ S then traceSumTerm pi (fun t => y (t ^ l)) (χ ^ l) (e * l ^ (n - 1)) x
      else 0) = ∑ x ∈ s2, if x ∈ s1 then (if x ∉ S then
        traceSumTerm pi (fun t => y (t ^ l)) (χ ^ l) (e * l ^ (n - 1)) x else 0) else 0 := by
    rw [← Finset.sum_subset hsub (fun x _ hx => if_neg hx)]
    exact Finset.sum_congr rfl fun x hx => (if_pos hx).symm
  rw [hre, ← Finset.sum_sub_distrib]
  have hB' : 0 ≤ ‖(l : PadicAlgCl l)‖ ^ n * Bd := mul_nonneg (pow_nonneg (norm_nonneg _) _) hB
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB' fun x hx2 => ?_
  have hd2 := (mem_placesDegreeDvd_iff hF hm1 x).1 hx2
  have hdeg0 : 0 < x.deg := Nat.pos_of_ne_zero fun h => by
    rw [h, zero_dvd_iff] at hd2; omega
  by_cases hS : x ∈ S
  · simp [hS, hB']
  by_cases h1 : x ∈ s1
  · have hd1 := (mem_placesDegreeDvd_iff hF hm0 x).1 h1
    rw [if_pos h1, if_pos hS, if_pos hS, traceSumTerm_mul_pow_eq_pow_pred pi y χ hn x hd1 hdeg0, sub_self, norm_zero]
    exact hB'
  · rw [if_neg h1, if_pos hS, sub_zero]
    have hd1 : ¬ x.deg ∣ e * l ^ (n - 1) := fun h => h1 ((mem_placesDegreeDvd_iff hF hm0 x).2 h)
    obtain ⟨c, hc⟩ := prime_pow_dvd_of_dvd_of_not_dvd_pred (Fact.out : l.Prime) hn hd2 hd1
    refine (norm_traceSumTerm_le pi y χ hχ hy _ x).trans ?_
    rw [hc, Nat.cast_mul, norm_mul, Nat.cast_pow, norm_pow]
    refine mul_le_mul_of_nonneg_right ?_ hB
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _)
      (IsUltrametricDist.norm_natCast_le_one _ _)

end FunctionFieldLFunctionRoots
end G
end PadicSections
