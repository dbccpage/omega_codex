import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.ArtinHasse.FunctionalEquation

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open PowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K]

theorem pTypicalLog_sum {ι : Type} (s : Finset ι) (c : ι → ℕ → K) :
    lg p (fun n : ℕ => ∑ i ∈ s, c i n) = ∑ i ∈ s, lg p (c i) := by
  ext m
  rw [map_sum]
  simp only [lg, coeff_mk]
  split_ifs
  · rw [Finset.sum_div]
  · rw [Finset.sum_const_zero]

theorem pTypicalLog_add (c d : ℕ → K) : lg p (fun n : ℕ => c n + d n) = lg p c + lg p d := by
  ext m
  rw [map_add]
  simp only [lg, coeff_mk]
  split_ifs
  · rw [add_div]
  · rw [add_zero]

theorem pTypicalLog_const_mul (r : K) (c : ℕ → K) : lg p (fun n : ℕ => r * c n) = C r * lg p c := by
  ext m
  rw [coeff_C_mul]
  simp only [lg, coeff_mk]
  split_ifs
  · rw [mul_div_assoc]
  · rw [mul_zero]

theorem teichmuller_pTypicalLog_pow_p_pow_eq_rescale (a : K) :
    lg p (fun n : ℕ => a ^ (p ^ n)) = rescale a (lg p fun _ : ℕ => (1 : K)) := by
  ext m
  rw [coeff_rescale]
  simp only [lg, coeff_mk]
  split_ifs with h
  · rw [show a ^ m = a ^ (p ^ Nat.log p m) from congrArg (a ^ ·) h, div_eq_mul_one_div]
  · rw [mul_zero]

theorem ex1_sum [CharZero K] {ι : Type} (s : Finset ι) (f : ι → PowerSeries K)
    (hf : ∀ i ∈ s, constantCoeff (f i) = 0) : ex1 (∑ i ∈ s, f i) = ∏ i ∈ s, ex1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, ex1_zero₂]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h1 : constantCoeff (∑ i ∈ s, f i) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [ex1_add (hf a (Finset.mem_insert_self a s)) h1,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem teich_int [IsUltrametricDist K] [CharZero K] (hAH : ArtinHasseIntegrality p)
    (hp : ‖(p : K)‖ = (p : ℝ)⁻¹) {a : K} (ha : ‖a‖ ≤ 1) (i : ℕ) :
    HasIntegralCoeffs₄ (ex1 (lg p fun n : ℕ => (p : K) ^ i * a ^ (p ^ n))) := by
  have hL0 := constantCoeff_pTypicalLog (p := p) (fun _ : ℕ => (1 : K))
  have hr0 : constantCoeff (rescale a (lg p fun _ : ℕ => (1 : K))) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply, hL0,
      mul_zero]
  rw [pTypicalLog_const_mul, teichmuller_pTypicalLog_pow_p_pow_eq_rescale]
  have e : C ((p : K) ^ i) * rescale a (lg p fun _ : ℕ => (1 : K)) =
      (p ^ i) • rescale a (lg p fun _ : ℕ => (1 : K)) := by
    rw [nsmul_eq_mul, Nat.cast_pow, ← map_natCast (C (R := K)) p, map_pow]
  rw [e, ex1_nsmul hr0, ex1_rescale hL0]
  exact hasIntegralCoeffs₄_pow (hasIntegralCoeffs₄_rescale (hAH K hp) ha) _

end

end AbsoluteGrothendieck.TiltCurvesLeaf
