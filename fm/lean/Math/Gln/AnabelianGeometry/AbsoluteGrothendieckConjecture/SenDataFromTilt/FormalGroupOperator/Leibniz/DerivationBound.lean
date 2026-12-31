import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Operator.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.MultiplicativeFormalGroup.Basic

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem lb_prod (r : ℝ) (t : Fin 1 →₀ ℕ) :
    t.prod (fun (_ : Fin 1) (k : ℕ) => r ^ k) = r ^ (t 0) := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero r), Fin.prod_univ_one]

theorem lb_log_mem {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r := by
  have hinj : Function.Injective (fun t : Fin 1 →₀ ℕ => t 0) := fun s t h => by
    rw [finOne_eq_single s, finOne_eq_single t]
    exact congrArg (Finsupp.single 0) h
  have hlim : Filter.Tendsto (fun n : ℕ => (n : ℝ) * r ^ n) Filter.cofinite (nhds 0) := by
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_self_mul_const_pow_of_lt_one hr0 hr1
  show Filter.Tendsto (fun t : Fin 1 →₀ ℕ => ‖coeff t (mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p])‖ *
    t.prod (fun _ k => r ^ k)) Filter.cofinite (nhds 0)
  refine squeeze_zero (fun t => ?_) (fun t => ?_) (hlim.comp hinj.tendsto_cofinite)
  · rw [lb_prod]
    positivity
  · rw [lb_prod, Function.comp_apply]
    exact mul_le_mul_of_nonneg_right (mulFormalLog_coeff_norm padicComplex_norm_prime₄ t) (pow_nonneg hr0 _)

theorem lb_X_mem (r : ℝ) : (X 0 : MvPowerSeries (Fin 1) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r := by
  rw [MvPowerSeries.X_def]
  exact MvPowerSeries.isRestricted_monomial _ _ _

theorem logEulerDeriv_mem_and_gaussNorm_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (f : MvPowerSeries (Fin 1) ℂ_[p])
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) :
    (mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p]) * mulInvariantDerivation f ∈ tateAlgebraEqualRadius ℂ_[p] 1 r ∧
    polyradiusGaussNorm (fun _ : Fin 1 => r) ((mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p]) * mulInvariantDerivation f) ≤
      polyradiusGaussNorm (fun _ : Fin 1 => r) (mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p]) *
        polyradiusGaussNorm (fun _ : Fin 1 => r) (1 + X 0 : MvPowerSeries (Fin 1) ℂ_[p]) / r *
          polyradiusGaussNorm (fun _ : Fin 1 => r) f := by
  have hrh : ∀ _ : Fin 1, (0 : ℝ) < r := fun _ => hr0
  have hL := lb_log_mem (p := p) hr0.le hr1
  have h1X : (1 + X 0 : MvPowerSeries (Fin 1) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r :=
    Subring.add_mem _ (Subring.one_mem _) (lb_X_mem r)
  have hd : pderiv (R := ℂ_[p]) 0 f ∈ tateAlgebraEqualRadius ℂ_[p] 1 r := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.isRestricted_powerSeriesPartialDeriv hrh 0 hf
  have hdl : polyradiusGaussNorm (fun _ : Fin 1 => r) (pderiv (R := ℂ_[p]) 0 f) ≤
      polyradiusGaussNorm (fun _ : Fin 1 => r) f / r := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_powerSeriesPartialDeriv_le hrh 0 hf
  have hm : (1 + X 0) * pderiv (R := ℂ_[p]) 0 f ∈ tateAlgebraEqualRadius ℂ_[p] 1 r := Subring.mul_mem _ h1X hd
  rw [mulInvariantDerivation_apply]
  refine ⟨Subring.mul_mem _ hL hm, ?_⟩
  rw [AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_mul hrh hL hm, AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_mul hrh h1X hd]
  have hg0 := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg (fun _ : Fin 1 => r) (mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p])
  have hg1 := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg (fun _ : Fin 1 => r) (1 + X 0 : MvPowerSeries (Fin 1) ℂ_[p])
  calc _ ≤ polyradiusGaussNorm (fun _ : Fin 1 => r) (mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p]) *
        (polyradiusGaussNorm (fun _ : Fin 1 => r) (1 + X 0 : MvPowerSeries (Fin 1) ℂ_[p]) *
          (polyradiusGaussNorm (fun _ : Fin 1 => r) f / r)) := by
        gcongr
    _ = _ := by ring

theorem logEulerDeriv_bounded : logEulerDerivBounded := by
  intro p _ hp3 r hr0 hr1
  refine ⟨polyradiusGaussNorm (fun _ : Fin 1 => r) (mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p]) *
    polyradiusGaussNorm (fun _ : Fin 1 => r) (1 + X 0 : MvPowerSeries (Fin 1) ℂ_[p]) / r,
    div_nonneg (mul_nonneg (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg _ _) (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg _ _))
      hr0.le, fun f hf => ?_⟩
  exact logEulerDeriv_mem_and_gaussNorm_le hr0 hr1 f hf

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
