import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity

noncomputable section

open Finset Polynomial PadicSections.K.LeadingCoeffIntegrality PadicSections.K.IntegralClosureLeadingCoeff

namespace PadicSections.G.HR

theorem exists_integral_fraction_unit_denom (K L : Type*) [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (W : ValuationSubring L) (x : L) (hx : x ∈ W) :
    ∃ b s : L, b ∈ (integralClosure (PadicSections.K.S3ValT.A0 K L W) L).toSubring ∧
      s ∈ (integralClosure (PadicSections.K.S3ValT.A0 K L W) L).toSubring ∧
      W.valuation s = 1 ∧ x * s = b := by
  set B := (integralClosure (PadicSections.K.S3ValT.A0 K L W) L).toSubring with hB
  have hLC : HasLeadingCoeffProperty B := lcProp_intCl _
  obtain ⟨f, hf0, hfx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) x
  set N := f.natDegree
  let c : ℕ → L := fun i => algebraMap K L (f.coeff i)
  obtain ⟨m, hm, hmax⟩ := (range (N + 1)).exists_max_image (fun i => W.valuation (c i))
    ⟨N, by simp⟩
  have hcN : c N ≠ 0 := by
    intro h
    exact leadingCoeff_ne_zero.mpr hf0 ((map_eq_zero_iff _ (algebraMap K L).injective).mp h)
  have hcm : c m ≠ 0 := by
    intro h
    have := hmax N (by simp)
    rw [h, map_zero] at this
    exact hcN ((Valuation.zero_iff _).mp (le_antisymm this zero_le))
  have hvm : 0 < W.valuation (c m) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hcm)
  let d : ℕ → L := fun i => c i / c m
  have hdK : ∀ i, d i = algebraMap K L (f.coeff i / f.coeff m) := by
    intro i; simp [d, c, map_div₀]
  have hle : ∀ i ≤ N, W.valuation (d i) ≤ 1 := by
    intro i hi
    simp only [d, map_div₀]
    exact (div_le_one₀ hvm).mpr (hmax i (by simpa [Nat.lt_succ_iff] using hi))
  have hd : ∀ i ≤ N, d i ∈ B := by
    intro i hi
    have h0 : d i ∈ PadicSections.K.S3ValT.A0 K L W := by
      refine Subring.mem_inf.mpr ⟨(W.valuation_le_one_iff _).mp (hle i hi), ?_⟩
      exact ⟨_, (hdK i).symm⟩
    show IsIntegral _ (d i)
    exact isIntegral_algebraMap (x := (⟨d i, h0⟩ : PadicSections.K.S3ValT.A0 K L W))
  have hdm : W.valuation (d m) = 1 := by
    simp [d, div_self hcm]
  have hrel0 : ∑ i ∈ range (N + 1), c i * x ^ i = 0 := by
    rw [← hfx, aeval_eq_sum_range]; simp [c, Algebra.smul_def, N]
  have hrel : ∑ i ∈ range (N + 1), d i * x ^ i = 0 := by
    have : ∑ i ∈ range (N + 1), d i * x ^ i = (∑ i ∈ range (N + 1), c i * x ^ i) / c m := by
      rw [sum_div]; refine sum_congr rfl fun i _ => ?_; simp only [d]; ring
    rw [this, hrel0, zero_div]
  set S := (range (N + 1)).filter (fun i => W.valuation (d i) = 1) with hS
  have hSne : S.Nonempty := ⟨m, by simp [hS, hdm]; simpa using hm⟩
  set j := S.max' hSne with hj
  have hjS : j ∈ S := S.max'_mem hSne
  have hjN : j ≤ N := by
    have := (Finset.mem_filter.mp hjS).1; simpa [Nat.lt_succ_iff] using this
  have hdj : W.valuation (d j) = 1 := (Finset.mem_filter.mp hjS).2
  have hgt : ∀ i ≤ N, j < i → W.valuation (d i) < 1 := by
    intro i hi hji
    refine lt_of_le_of_ne (hle i hi) fun h => ?_
    have : i ∈ S := Finset.mem_filter.mpr ⟨by simpa [Nat.lt_succ_iff] using hi, h⟩
    exact absurd (S.le_max' i this) (by omega)
  have hT : ∀ k, eS d N k x ∈ B := relation_tail_mem B hLC d N x hd hrel
  have hxv : W.valuation x ≤ 1 := (W.valuation_le_one_iff x).mpr hx
  have hsmall : W.valuation (x * eS d N (j + 1) x) < 1 := by
    unfold eS
    rw [mul_sum]
    refine Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_
    rw [map_mul, map_mul, map_pow]
    have hi' : j + 1 + i ≤ N := by simp at hi; omega
    have h1 : W.valuation (d (j + 1 + i)) < 1 := hgt _ hi' (by omega)
    calc W.valuation x * (W.valuation (d (j + 1 + i)) * W.valuation x ^ i)
        ≤ 1 * (W.valuation (d (j + 1 + i)) * 1) := by
          gcongr
          exact pow_le_one₀ zero_le hxv
      _ < 1 := by simpa using h1
  have hTj : W.valuation (eS d N j x) = 1 := by
    rw [relationTail_eq_add_mul_succ d N j x hjN, Valuation.map_add_eq_of_lt_left _ (by rw [hdj]; exact hsmall), hdj]
  have hj0 : j ≠ 0 := by
    intro h0
    have := pow_mul_relationTail_add_sum d N x 0 (by omega)
    simp only [pow_zero, one_mul, range_zero, sum_empty, add_zero] at this
    rw [h0, this, hrel, map_zero] at hTj
    exact zero_ne_one hTj
  refine ⟨eS d N (j - 1) x - d (j - 1), eS d N j x, ?_, hT j, hTj, ?_⟩
  · exact B.sub_mem (hT _) (hd _ (by omega))
  · have := relationTail_eq_add_mul_succ d N (j - 1) x (by omega)
    rw [show j - 1 + 1 = j by omega] at this
    rw [this]; ring

end PadicSections.G.HR

namespace PadicSections.G.HR

theorem place_ext_on_integralClosure (K L Ω : Type*) [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    [Field Ω] (W : ValuationSubring L) (π π' : W →+* Ω)
    (hB : ∀ (b : L) (hb : b ∈ (integralClosure (PadicSections.K.S3ValT.A0 K L W) L).toSubring),
      π ⟨b, intCl_le _ W inf_le_left b hb⟩ = π' ⟨b, intCl_le _ W inf_le_left b hb⟩) :
    π = π' := by
  ext ⟨x, hx⟩
  obtain ⟨b, s, hb, hs, hv, hxs⟩ := exists_integral_fraction_unit_denom K L W x hx
  set sW : W := ⟨s, intCl_le _ W inf_le_left s hs⟩
  have hu : IsUnit sW := (W.valuation_eq_one_iff sW).mpr hv
  have hmul : (⟨x, hx⟩ : W) * sW = ⟨b, intCl_le _ W inf_le_left b hb⟩ := Subtype.ext hxs
  have e1 := congrArg π hmul
  have e2 := congrArg π' hmul
  rw [map_mul] at e1 e2
  have hs' : π sW = π' sW := hB s hs
  have hne : π sW ≠ 0 := (hu.map π).ne_zero
  rw [hB b hb, ← e2, hs'] at e1
  exact mul_right_cancel₀ (hs' ▸ hne) e1

end PadicSections.G.HR
