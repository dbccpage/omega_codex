import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.PartialLFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BoundedOrderTwistBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.RankinSelbergIntegrals

theorem dslope_bound {H : ℂ → ℂ} {s₀ : ℂ} (hs₀ : s₀.re = 1) (hd : DifferentiableOn ℂ H {s | 0 < s.re})
    (h0 : H s₀ = 0) {R R' B : ℝ} (hR : 1 < R) (hR' : R + ‖s₀‖ + 3 ≤ R')
    (hB : ∀ z : ℂ, 1 / R' < z.re → ‖z‖ < R' → ‖H z‖ ≤ B) :
    ∀ s : ℂ, 1 / R < s.re → ‖s‖ < R → ‖dslope H s₀ s‖ ≤ 2 * B := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hLd : DifferentiableOn ℂ (dslope H s₀) {s | 0 < s.re} :=
    (differentiableOn_dslope (hopen.mem_nhds (by simp [hs₀]))).2 hd
  have hval : ∀ z, z ≠ s₀ → dslope H s₀ z = H z / (z - s₀) := by
    intro z hz; rw [dslope_of_ne _ hz, slope_def_field, h0, sub_zero]
  have hRe : ∀ z : ℂ, |z.re - 1| ≤ ‖z - s₀‖ := by
    intro z; have := Complex.abs_re_le_norm (z - s₀); simpa [Complex.sub_re, hs₀] using this
  have h0s := norm_nonneg s₀
  intro s hs1 hs2
  have hfar : ∀ z : ℂ, 1 / 2 ≤ ‖z - s₀‖ → 1 / R' < z.re → ‖z‖ < R' → ‖dslope H s₀ z‖ ≤ 2 * B := by
    intro z hz h1 h2
    have hne : z - s₀ ≠ 0 := fun h => by rw [h, norm_zero] at hz; norm_num at hz
    rw [hval z (sub_ne_zero.1 hne), norm_div, div_le_iff₀ (norm_pos_iff.2 hne)]
    have := hB z h1 h2
    nlinarith [norm_nonneg (H z), mul_le_mul_of_nonneg_right this (norm_nonneg (z - s₀))]
  have hR'1 : 1 / R' < 1 / R := one_div_lt_one_div_of_lt (by linarith) (by linarith)
  by_cases hsn : 1 / 2 ≤ ‖s - s₀‖
  · exact hfar s hsn (hR'1.trans hs1) (by linarith)
  rw [not_le] at hsn
  have hU : frontier (Metric.ball s₀ (1 / 2)) = Metric.sphere s₀ (1 / 2) := frontier_ball s₀ (by norm_num)
  have hcl : closure (Metric.ball s₀ (1 / 2)) = Metric.closedBall s₀ (1 / 2) := closure_ball s₀ (by norm_num)
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball s₀ (1 / 2)) Metric.isBounded_ball ?_ ?_ ?_
  · refine DifferentiableOn.diffContOnCl (hLd.mono ?_)
    rw [hcl]; intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have := hRe z; simp only [Set.mem_ofPred_eq]; rw [abs_le] at this; linarith
  · intro z hz
    rw [hU, mem_sphere_iff_norm] at hz
    have := hRe z; rw [abs_le] at this
    refine hfar z hz.ge ?_ ?_
    · have : 1 / R' < 1 / 2 := by rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    · have := norm_sub_norm_le z s₀
      linarith
  · rw [hcl, Metric.mem_closedBall, dist_eq_norm]; exact hsn.le

theorem eul_tw (m : Multiset ℂ) (c X : ℂ) : eulerFactorPolynomial (ten m {1}) (c * X) = eulerFactorPolynomial (m.map (· * c)) X := by
  induction m using Multiset.induction_on with
  | empty => simp [eulerFactorPolynomial, ten]
  | cons z m ih =>
    simp only [eulerFactorPolynomial, ten, Multiset.cons_bind, Multiset.map_singleton, Multiset.map_cons, Multiset.prod_cons,
      Multiset.singleton_add] at ih ⊢
    rw [ih]; ring

theorem one_le_logSize_of_two_le_norm {k : Type} [Field k] [NumberField k] (hq : ∀ v : Pl k, 2 ≤ q v) (S : Finset (Pl k)) : 1 ≤ lg S := by
  unfold lg
  have : 0 ≤ ∑ v ∈ S, Real.log (q v) := Finset.sum_nonneg fun v _ => Real.log_nonneg (by linarith [hq v])
  linarith

end GeneralLinearForms.Proofs₂.BoundedOrderTwistBound
