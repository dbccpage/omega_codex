import Gln.ArtinConjecture.GaloisFields.Families.WeightEstimate.SchurTest
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.TraceWeightEstimate
open ArtinGalois.AW ArtinGalois.AW.Places

set_option maxHeartbeats 800000 in
theorem e0w_of_traceMean (hT : ArtinGaloisProofs.TraceWeightEstimate.TrMean) : ArtinGaloisProofs.TraceWeightEstimate.E0W := by
  intro hWU hWS c B W hW i a ha hsupp
  haveI : ∀ v, IsProbabilityMeasure (W.hμ v) := hW.a3.prob
  have hP := (ArtinGalois.MeanValueTheory.basicEstimates_holds).1.2.2.1 B c W hW.pl hW.a3
  haveI : IsProbabilityMeasure W.μK := hP.1
  set F := ha.toFinset with hFd
  have hF : ∀ p ∈ F, pl p ∉ W.S ∧ 2 * deg p ≤ W.n := fun p hp => hsupp p (ha.mem_toFinset.1 hp)
  have hg : ∀ g, ∑ᶠ p, a p * W.x i p g = ∑ p ∈ F, a p * W.x i p g := fun g =>
    finsum_eq_sum_of_support_subset _ (fun p hp => by
      rw [hFd, Set.Finite.coe_toFinset]; exact left_ne_zero_of_mul hp)
  have hS : ∑ᶠ p, ‖a p‖ ^ 2 = ∑ p ∈ F, ‖a p‖ ^ 2 :=
    finsum_eq_sum_of_support_subset _ (fun p hp => by
      rw [hFd, Set.Finite.coe_toFinset]; intro h0; apply hp; simp [h0])
  simp only [hg]
  rw [hS]
  have hxc : ∀ p, Continuous (fun g : W.K => W.x i p g) := fun p =>
    (continuous_xf W i p).comp (continuous_apply (pl p))
  have hxb : ∀ p g, ‖W.x i p g‖ ≤ W.N + 1 := fun p g => ((hP.2 i).2.2.1 p g).2
  have hxm : ∀ p, Measurable (fun g : W.K => W.x i p g) := fun p =>
    (continuous_xf W i p).measurable.comp (measurable_pi_apply (pl p))
  have hint : ∀ p q, Integrable (fun g => W.x i p g * conj (W.x i q g)) W.μK := fun p q =>
    Integrable.of_bound ((hxm p).mul (Complex.continuous_conj.measurable.comp (hxm q))).aestronglyMeasurable
      ((W.N + 1) * (W.N + 1))
      (ae_of_all _ fun g => by
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul (hxb p g) (hxb q g) (norm_nonneg _) (by positivity))
  set G : B.P → B.P → ℂ := fun p q => ∫ g, W.x i p g * conj (W.x i q g) ∂W.μK with hGd
  have hG0 : ∀ p ∈ F, ∀ q, pl p ≠ pl q → G p q = 0 := fun p hp q hpq =>
    cross0 hT hWU hWS hW i p q (hF p hp).2 hpq
  have hGb : ∀ p q, ‖G p q‖ ≤ (W.N + 1) * (W.N + 1) := fun p q => by
    have := norm_integral_le_of_norm_le_const (μ := W.μK) (C := (W.N + 1) * (W.N + 1))
      (f := fun g => W.x i p g * conj (W.x i q g)) (ae_of_all _ fun g => by
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul (hxb p g) (hxb q g) (norm_nonneg _) (by positivity))
    simpa using this
  have hexp : ∀ g, ((‖∑ p ∈ F, a p * W.x i p g‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ F, ∑ q ∈ F, (a p * conj (a q)) * (W.x i p g * conj (W.x i q g)) := fun g => by
    rw [show ((‖∑ p ∈ F, a p * W.x i p g‖ ^ 2 : ℝ) : ℂ) = (∑ p ∈ F, a p * W.x i p g) * star (∑ p ∈ F, a p * W.x i p g) by
      rw [show star (∑ p ∈ F, a p * W.x i p g) = conj (∑ p ∈ F, a p * W.x i p g) from rfl, Complex.mul_conj,
        Complex.normSq_eq_norm_sq], show star (∑ p ∈ F, a p * W.x i p g) = conj (∑ p ∈ F, a p * W.x i p g) from rfl, map_sum,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul]; ring
  have hcint : Integrable (fun g => ((‖∑ p ∈ F, a p * W.x i p g‖ ^ 2 : ℝ) : ℂ)) W.μK := by
    simp only [hexp]
    exact integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => (hint p q).const_mul _
  have hre : ∫ g, ‖∑ p ∈ F, a p * W.x i p g‖ ^ 2 ∂W.μK =
      (∑ p ∈ F, ∑ q ∈ F, (a p * conj (a q)) * G p q).re := by
    have e1 : ∫ g, ((‖∑ p ∈ F, a p * W.x i p g‖ ^ 2 : ℝ) : ℂ) ∂W.μK =
        ∑ p ∈ F, ∑ q ∈ F, (a p * conj (a q)) * G p q := by
      simp only [hexp]
      rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => (hint p q).const_mul _]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [integral_finsetSum _ fun q _ => (hint p q).const_mul _]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [integral_const_mul]
    rw [← e1, integral_complex_ofReal, Complex.ofReal_re]
  rw [hre]
  have hb1 : (∑ p ∈ F, ∑ q ∈ F, (a p * conj (a q)) * G p q).re ≤
      ∑ p ∈ F, ∑ q ∈ F, (if pl p = pl q then ‖a p‖ * ‖a q‖ else 0) * ((W.N + 1) * (W.N + 1)) := by
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    by_cases h : pl p = pl q
    · rw [if_pos h, norm_mul, norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (hGb p q) (by positivity)
    · rw [if_neg h, hG0 p hp q h, mul_zero, norm_zero, zero_mul]
  have hb2 : ∑ p ∈ F, ∑ q ∈ F, (if pl p = pl q then ‖a p‖ * ‖a q‖ else 0) ≤
      ∑ p ∈ F, ‖a p‖ ^ 2 * ((F.filter (fun q => pl p = pl q)).card : ℝ) :=
    schur_sym F (fun p q => pl p = pl q) (fun p q h => h.symm) (fun p => ‖a p‖)
  have hb3 : ∑ p ∈ F, ‖a p‖ ^ 2 * ((F.filter (fun q => pl p = pl q)).card : ℝ) ≤ ∑ p ∈ F, ‖a p‖ ^ 2 * W.n :=
    Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
      (count_place W F (fun q hq => (hF q hq).2) p) (sq_nonneg _)
  have e2 : ∑ p ∈ F, ∑ q ∈ F, (if pl p = pl q then ‖a p‖ * ‖a q‖ else 0) * ((W.N + 1) * (W.N + 1)) =
      (∑ p ∈ F, ∑ q ∈ F, (if pl p = pl q then ‖a p‖ * ‖a q‖ else 0)) * ((W.N + 1) * (W.N + 1)) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => (Finset.sum_mul _ _ _).symm
  rw [e2] at hb1
  have hN0 : (0 : ℝ) ≤ (W.N + 1) * (W.N + 1) := by positivity
  calc (∑ p ∈ F, ∑ q ∈ F, (a p * conj (a q)) * G p q).re
      ≤ (∑ p ∈ F, ∑ q ∈ F, (if pl p = pl q then ‖a p‖ * ‖a q‖ else 0)) * ((W.N + 1) * (W.N + 1)) := hb1
    _ ≤ (∑ p ∈ F, ‖a p‖ ^ 2 * W.n) * ((W.N + 1) * (W.N + 1)) := mul_le_mul_of_nonneg_right (hb2.trans hb3) hN0
    _ = (W.n * (W.N + 1) ^ 2 : ℝ) * ∑ p ∈ F, ‖a p‖ ^ 2 := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        ring

end ArtinGaloisProofs.TraceWeightEstimate
