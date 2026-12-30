import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.Translation.TaylorSeries

namespace AbsoluteGrothendieck.TransportRankOne.Res
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.L0 AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset MvPowerSeries
  Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem rescale_C_cpSeries {h : ℕ} (a : Fin h → ℂ_[p]) (c : ℂ_[p]) :
    rescale a (C c : padicComplexPowerSeries p h) = C c := by
  ext n
  rw [coeff_rescale, coeff_C]
  split_ifs with hn
  · subst hn
    simp
  · rw [mul_zero]

theorem rescale_X_cpSeries {h : ℕ} (a : Fin h → ℂ_[p]) (i : Fin h) :
    rescale a (X i : padicComplexPowerSeries p h) = C (a i) * X i := by
  ext n
  rw [coeff_rescale, coeff_C_mul, coeff_X]
  split_ifs with hn
  · subst hn
    simp [Finsupp.prod_single_index]
  · rw [mul_zero, mul_zero]

theorem rescale_pderiv_cpSeries {h : ℕ} {a : Fin h → ℂ_[p]} (i : Fin h) (ha : a i ≠ 0) (G : padicComplexPowerSeries p h) :
    rescale a (pderiv (R := ℂ_[p]) i G) = C (a i)⁻¹ * pderiv (R := ℂ_[p]) i (rescale a G) := by
  classical
  ext K
  rw [coeff_rescale, coeff_pderiv, coeff_C_mul, coeff_pderiv, coeff_rescale,
    Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  have e : ∏ s, a s ^ ((K + Finsupp.single i 1 : Fin h →₀ ℕ) s) = (∏ s, a s ^ K s) * a i := by
    simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single i (fun b _ hb => by rw [Finsupp.single_eq_of_ne hb, pow_zero])
      (fun hi => absurd (Finset.mem_univ i) hi), Finsupp.single_eq_same, pow_one]
  rw [e]
  field_simp

theorem taylorSeriesAt_pderiv {h : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {z : Fin h → ℂ_[p]}
    (hz : ∀ i, ‖z i‖ ≤ r) {f : padicComplexPowerSeries p h} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r) (i : Fin h) :
    taylorSeriesAt z (pderiv (R := ℂ_[p]) i f) = pderiv (R := ℂ_[p]) i (taylorSeriesAt z f) := by
  ext K
  rw [taylorSeriesAt_coeff, taylorCoeffAt_pderiv hr0 hr1 hz hf i K, coeff_pderiv, taylorSeriesAt_coeff]
  push_cast
  ring

theorem taylorSeriesAt_one_add_X {h : ℕ} {r : ℝ} (hr0 : 0 < r) {z : Fin h → ℂ_[p]} (hz : ∀ i, ‖z i‖ ≤ r)
    (i : Fin h) : taylorSeriesAt z (1 + X i : padicComplexPowerSeries p h) = C (z i + 1) + X i := by
  rw [taylorSeriesAt_add hr0 hz (one_mem _) (X_mem_tateAlgebraEqualRadius₃ r i), ← map_one (C (σ := Fin h) (R := ℂ_[p])),
    taylorShift_C, taylorShift_X hr0 hz i, map_add, map_one]
  ring

theorem torsionShift_add {h : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) {f g : padicComplexPowerSeries p h} (hf : ConvergesOnOpenPolydisc₂ p f)
    (hg : ConvergesOnOpenPolydisc₂ p g) : shift p ζ (f + g) = shift p ζ f + shift p ζ g := by
  obtain ⟨r, hr, -, hz⟩ := exists_admissibleRadius_of_torsionPoint hζ (s := 0) zero_lt_one
  rw [shift_eq_rescale_taylorSeriesAt, shift_eq_rescale_taylorSeriesAt, shift_eq_rescale_taylorSeriesAt, taylorSeriesAt_add (rs_pos hr) hz (hf r hr) (hg r hr), map_add]

theorem torsionShift_mul {h : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) {f g : padicComplexPowerSeries p h} (hf : ConvergesOnOpenPolydisc₂ p f)
    (hg : ConvergesOnOpenPolydisc₂ p g) : shift p ζ (f * g) = shift p ζ f * shift p ζ g := by
  obtain ⟨r, hr, -, hz⟩ := exists_admissibleRadius_of_torsionPoint hζ (s := 0) zero_lt_one
  rw [shift_eq_rescale_taylorSeriesAt, shift_eq_rescale_taylorSeriesAt, shift_eq_rescale_taylorSeriesAt, taylorSeriesAt_mul (rs_pos hr) hz (hf r hr) (hg r hr), map_mul]

theorem torsionShift_C {h : ℕ} (ζ : Fin h → ℂ_[p]) (a : ℂ_[p]) : shift p ζ (C a) = C a := by
  rw [shift_eq_rescale_taylorSeriesAt, taylorShift_C, rescale_C_cpSeries]

theorem invariantDerivation_mem_tateAlgebra₂ {h : ℕ} {r : ℝ} (hr0 : 0 < r) {f : padicComplexPowerSeries p h} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r)
    (i : Fin h) : AbsoluteGrothendieck.SenOperatorDepthTwo.E.invariantDerivationPadicComplex p i f ∈ tateAlgebraEqualRadius ℂ_[p] h r :=
  mul_mem (add_mem (one_mem _) (X_mem_tateAlgebraEqualRadius₃ r i)) (a_pderiv_mem hr0 hf i)

theorem Hd_invariantDerivation {h : ℕ} {f : padicComplexPowerSeries p h} (hf : ConvergesOnOpenPolydisc₂ p f) (i : Fin h) : ConvergesOnOpenPolydisc₂ p (AbsoluteGrothendieck.SenOperatorDepthTwo.E.invariantDerivationPadicComplex p i f) :=
  fun r hr => invariantDerivation_mem_tateAlgebra₂ (rs_pos hr) (hf r hr) i

theorem shift_invariantDerivation {h : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) (i : Fin h) {f : padicComplexPowerSeries p h}
    (hf : ConvergesOnOpenPolydisc₂ p f) : shift p ζ (AbsoluteGrothendieck.SenOperatorDepthTwo.E.invariantDerivationPadicComplex p i f) = AbsoluteGrothendieck.SenOperatorDepthTwo.E.invariantDerivationPadicComplex p i (shift p ζ f) := by
  obtain ⟨r, hr, -, hz⟩ := exists_admissibleRadius_of_torsionPoint hζ (s := 0) zero_lt_one
  have hr0 := rs_pos hr
  have hne : ζ i ≠ 0 := by
    intro h0
    have := norm_torsionPoint_eq_one hζ i
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  unfold AbsoluteGrothendieck.SenOperatorDepthTwo.E.invariantDerivationPadicComplex AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.powerSeriesPartialDeriv
  rw [shift_eq_rescale_taylorSeriesAt, shift_eq_rescale_taylorSeriesAt, taylorSeriesAt_mul hr0 hz (add_mem (one_mem _) (X_mem_tateAlgebraEqualRadius₃ r i))
    (a_pderiv_mem hr0 (hf r hr) i), taylorSeriesAt_one_add_X hr0 hz, taylorSeriesAt_pderiv hr0 hr.2.1 hz (hf r hr),
    map_mul, map_add, rescale_C_cpSeries, rescale_X_cpSeries, rescale_pderiv_cpSeries i hne, sub_add_cancel]
  have e : (C (ζ i) + C (ζ i) * X i : padicComplexPowerSeries p h) * C (ζ i)⁻¹ = 1 + X i := by
    rw [add_mul, mul_comm (C (ζ i)) (X i), mul_assoc, ← map_mul, mul_inv_cancel₀ hne, map_one, mul_one]
  rw [← mul_assoc, e]

end
end AbsoluteGrothendieck.TransportRankOne.Res
