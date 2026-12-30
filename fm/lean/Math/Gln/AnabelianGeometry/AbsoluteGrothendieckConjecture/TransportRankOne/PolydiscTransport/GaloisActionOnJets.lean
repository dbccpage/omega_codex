import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.KernelAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenTransport.ConjugateAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenTransport.Substitution

namespace AbsoluteGrothendieck.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem galois_smul_zero_padicComplex (σ : padicAbsGaloisGroup p) : σ • (0 : ℂ_[p]) = 0 := by rw [padicAbsGalois_smul_def, map_zero]

theorem smul_tsum {ι : Type} (σ : padicAbsGaloisGroup p) (a : ι → ℂ_[p]) : σ • ∑' i, a i = ∑' i, σ • a i := by
  by_cases hs : Summable a
  · simp only [padicAbsGalois_smul_def]
    exact hs.map_tsum (galoisExtendCompletion σ) (galoisExtendCompletion_continuous σ)
  · have hn : ¬ Summable (fun i => σ • a i) := by
      intro h'
      have := h'.map (galoisExtendCompletion σ⁻¹) (galoisExtendCompletion_continuous _)
      apply hs
      convert this using 1
      funext i
      simp only [Function.comp_apply, ← padicAbsGalois_smul_def]
      exact (inv_smul_smul σ (a i)).symm
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hn, galois_smul_zero_padicComplex]

theorem smul_tay {h : ℕ} (σ : padicAbsGaloisGroup p) (z : Fin h → ℂ_[p]) (f : padicIntMvPowerSeries p h) (I : Fin h →₀ ℕ) :
    σ • padicSeriesTaylorCoeff p z f I = padicSeriesTaylorCoeff p (fun i => σ • z i) f I := by
  unfold padicSeriesTaylorCoeff
  rw [smul_tsum]
  congr 1
  funext J
  have e : ∀ x : ℂ_[p], σ • x = MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ x := fun _ => rfl
  simp only [e, map_mul, map_prod, map_pow, map_natCast]
  rw [← e, AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport.iota_fix]

theorem smul_jet {h R : ℕ} (σ : padicAbsGaloisGroup p) (k : ℕ) (z : Fin h → ℂ_[p]) (m : Fin R → padicIntMvPowerSeries p h) :
    (fun r I => σ • padicSeriesVecJet p k z m r I) = padicSeriesVecJet p k (fun i => σ • z i) m := by
  funext r I
  unfold padicSeriesVecJet
  split_ifs
  · exact smul_tay σ z (m r) I
  · exact galois_smul_zero_padicComplex σ
