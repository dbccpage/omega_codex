import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslation.PolydiscTranslation

namespace AbsoluteGrothendieck.W72.TorsionTranslation
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.L0 MvPowerSeries Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem rescale_C_polydisc (ζ : Fin h → ℂ_[p]) (c : ℂ_[p]) : rescale ζ (C c : padicComplexPowerSeries p h) = C c := by
  ext n
  rw [coeff_rescale, coeff_C]
  split_ifs with hn
  · subst hn; simp
  · simp

theorem R_X (ζ : Fin h → ℂ_[p]) (i : Fin h) : rescale ζ (X i : padicComplexPowerSeries p h) = C (ζ i) * X i := by
  ext n
  rw [coeff_rescale, coeff_C_mul, coeff_X]
  split_ifs with hn
  · subst hn; rw [Finsupp.prod_single_index (h := fun s m => ζ s ^ m) (pow_zero _)]; simp
  · simp

theorem R_pderiv (ζ : Fin h → ℂ_[p]) (i : Fin h) (G : padicComplexPowerSeries p h) :
    pderiv (R := ℂ_[p]) i (rescale ζ G) = C (ζ i) * rescale ζ (pderiv (R := ℂ_[p]) i G) := by
  ext n
  rw [coeff_pderiv, coeff_rescale, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    show ((Finsupp.single i 1).prod fun x => HPow.hPow (ζ x)) = ζ i from by
      rw [Finsupp.prod_single_index (by simp)]; simp, coeff_C_mul, coeff_rescale, coeff_pderiv]
  ring

theorem shift_th {ζ : Fin h → ℂ_[p]} (hz : ∀ i, ‖ζ i - 1‖ < 1) {f : padicComplexPowerSeries p h}
    (hf : ∀ r ∈ admissibleNormRadii ℂ_[p] p, f ∈ tateAlgebraEqualRadius ℂ_[p] h r) (i : Fin h) :
    shift p ζ (multiplicativePartialDeriv i f) = multiplicativePartialDeriv i (shift p ζ f) := by
  obtain ⟨r', hr', -, hzr⟩ := exists_admissibleRadius_ge hz (r0 := 0) one_pos
  have hr0 := pos_of_mem_admissibleNormRadii₂ hr'
  have hf' := hf r' hr'
  set z : Fin h → ℂ_[p] := fun i => ζ i - 1 with hzdef
  have hz' : ∀ i, ‖z i‖ ≤ r' := hzr
  have h1 : (1 + X i : padicComplexPowerSeries p h) ∈ tateAlgebraEqualRadius ℂ_[p] h r' := add_mem (one_mem _) (X_mem_tateAlgebraEqualRadius₃ r' i)
  have hT1 : taylorSeriesAt z (1 + X i) = C (ζ i) + X i := by
    rw [AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset.taylorSeriesAt_add hr0 hz' (one_mem _) (X_mem_tateAlgebraEqualRadius₃ r' i), ← map_one (C (σ := Fin h) (R := ℂ_[p])),
      AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset.taylorShift_C, AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset.taylorShift_X hr0 hz' i, hzdef, map_sub, map_one]
    ring
  have hTd : taylorSeriesAt z (pderiv (R := ℂ_[p]) i f) = pderiv (R := ℂ_[p]) i (taylorSeriesAt z f) := by
    ext K
    rw [taylorSeriesAt_coeff, taylorCoeffAt_pderiv hr0 hr'.2.1 hz' hf' i K, coeff_pderiv, taylorSeriesAt_coeff]
    push_cast; ring
  rw [shift_eq_rescale_taylorSeriesAt₂, shift_eq_rescale_taylorSeriesAt₂, multiplicativePartialDeriv, multiplicativePartialDeriv, ← hzdef,
    taylorSeriesAt_mul hr0 hz' h1 (a_pderiv_mem hr0 hf' i), hT1, hTd, map_mul, map_add, rescale_C_polydisc, R_X,
    R_pderiv]
  ring

end
end AbsoluteGrothendieck.W72.TorsionTranslation
