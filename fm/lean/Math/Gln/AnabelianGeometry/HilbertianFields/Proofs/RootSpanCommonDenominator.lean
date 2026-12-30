import Gln.AnabelianGeometry.HilbertianFields.AbsoluteValueStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs
open Polynomial Filter
namespace RootSpanCommonDenominatorLemmas
variable {K : Type} [Field K] {R : Subring K}

theorem exists_denominator_mem_subring (hR : ∀ z : K, ∃ a ∈ R, ∃ b ∈ R, z = a / b) (z : K) : ∃ d ∈ R, d ≠ 0 ∧ d * z ∈ R := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hR z
  by_cases b0 : b = 0
  · exact ⟨1, R.one_mem, one_ne_zero, by simp [b0]⟩
  · exact ⟨b, hb, b0, by rwa [mul_div_cancel₀ a b0]⟩

theorem exists_common_denominator_family₂ (hR : ∀ z : K, ∃ a ∈ R, ∃ b ∈ R, z = a / b) {ι : Type} (f : ι → K) (s : Finset ι) :
    ∃ d ∈ R, d ≠ 0 ∧ ∀ i ∈ s, d * f i ∈ R := by
  classical
  choose d hd d0 hf using fun i => exists_denominator_mem_subring hR (f i)
  refine ⟨∏ i ∈ s, d i, prod_mem fun i _ => hd i, Finset.prod_ne_zero_iff.2 fun i _ => d0 i, fun i hi => ?_⟩
  rw [← Finset.prod_erase_mul s d hi, mul_assoc]
  exact mul_mem (prod_mem fun j _ => hd j) (hf i)

theorem isIntegral_of_mem_subring {x : K} (hx : x ∈ R) : IsIntegral R x := isIntegral_algebraMap (x := (⟨x, hx⟩ : R))

theorem isIntegral_mul_root_of_coeff_mem {q : K[X]} (hq : q.Monic) {s ξ : K} (hs : s ∈ R) (hc : ∀ i, s * q.coeff i ∈ R) (h : q.eval ξ = 0) :
    IsIntegral R (s * ξ) := by
  have hl : q.scaleRoots s ∈ lifts (algebraMap R K) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    refine ⟨⟨(q.scaleRoots s).coeff i, ?_⟩, rfl⟩
    rw [coeff_scaleRoots]
    rcases lt_trichotomy i q.natDegree with hi | rfl | hi
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hi)
      rw [hn, pow_succ, mul_comm, mul_assoc]
      exact mul_mem (pow_mem hs n) (hc i)
    · rw [hq.coeff_natDegree, one_mul]
      exact pow_mem hs _
    · rw [coeff_eq_zero_of_natDegree_lt hi, zero_mul]
      exact R.zero_mem
  obtain ⟨p, hp, -, hm⟩ := lifts_and_degree_eq_and_monic hl ((monic_scaleRoots_iff s).2 hq)
  refine ⟨p, hm, ?_⟩
  rw [eval₂_eq_eval_map, hp, scaleRoots_eval_mul, h, mul_zero]

end RootSpanCommonDenominatorLemmas
open RootSpanCommonDenominatorLemmas

theorem root_span_common_denominator : HilbertianFields.RootSpanCommonDenominator := by
  intro I K _ R U x y g hR hxy Δ hΔ
  induction hΔ using Submodule.span_induction with
  | mem ξ h =>
    obtain ⟨h, hm, hg, hξ⟩ := h
    obtain ⟨d, hd, d0, hc⟩ := exists_common_denominator_family₂ hR (fun p : ℕ × ℕ => (h.coeff p.1).coeff p.2) (h.support ×ˢ Finset.range (g + 1))
    refine ⟨d, hd, d0, hξ.mono fun j hj => ?_⟩
    obtain ⟨hx, hy, y0⟩ := hxy j
    refine isIntegral_mul_root_of_coeff_mem (hm.map (evalRingHom (x j / y j))) (mul_mem hd (pow_mem hy g)) (fun i => ?_) (by rwa [map_evalRingHom_eval])
    rw [coeff_map, coe_evalRingHom]
    by_cases hi : i ∈ h.support
    · rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hg i)), Finset.mul_sum]
      refine sum_mem fun l hl => ?_
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ (Finset.mem_range.1 hl))
      have e : d * y j ^ (l + n) * ((h.coeff i).coeff l * (x j / y j) ^ l) = d * (h.coeff i).coeff l * (x j ^ l * y j ^ n) := by
        have e1 : y j ^ l * (x j / y j) ^ l = x j ^ l := by rw [← mul_pow, mul_div_cancel₀ _ y0]
        rw [← e1]
        ring
      rw [e]
      exact mul_mem (hc (i, l) (Finset.mem_product.2 ⟨hi, hl⟩)) (mul_mem (pow_mem hx l) (pow_mem hy n))
    · have h0 : h.coeff i = 0 := by simpa using hi
      rw [h0, eval_zero, mul_zero]
      exact R.zero_mem
  | zero => exact ⟨1, R.one_mem, one_ne_zero, Eventually.of_forall fun j => by simpa using isIntegral_zero⟩
  | add a b _ _ ha hb =>
    obtain ⟨d, hd, d0, ha⟩ := ha
    obtain ⟨e, he, e0, hb⟩ := hb
    refine ⟨d * e, mul_mem hd he, mul_ne_zero d0 e0, (ha.and hb).mono fun j hj => ?_⟩
    have h : d * e * y j ^ g * (a + b) j = e * (d * y j ^ g * a j) + d * (e * y j ^ g * b j) := by
      rw [Pi.add_apply]
      ring
    rw [h]
    exact ((isIntegral_of_mem_subring he).mul hj.1).add ((isIntegral_of_mem_subring hd).mul hj.2)
  | smul c a _ ha =>
    obtain ⟨d, hd, d0, ha⟩ := ha
    obtain ⟨e, he, e0, hc⟩ := exists_denominator_mem_subring hR c
    refine ⟨e * d, mul_mem he hd, mul_ne_zero e0 d0, ha.mono fun j hj => ?_⟩
    have h : e * d * y j ^ g * (c • a) j = e * c * (d * y j ^ g * a j) := by
      rw [Pi.smul_apply, smul_eq_mul]
      ring
    rw [h]
    exact (isIntegral_of_mem_subring hc).mul hj

end HilbertianFields.HilbertianProofs
