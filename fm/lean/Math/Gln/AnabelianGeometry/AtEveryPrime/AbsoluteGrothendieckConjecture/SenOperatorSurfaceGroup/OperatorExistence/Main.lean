import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.OperatorExistence.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.WeightsWellDefined
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.IntermediateStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.OperatorExistence.FiniteDimension

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence
open AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules Polynomial

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem th_main_atEveryPrime : AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistsAtEveryPrime p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ hyp N hNn hNo
  have hfd : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p N) := th_fd_atEveryPrime ρ hyp N hNo
  have hD0 := diffQuotientLimitZero_holds_atEveryPrime hyp.1
  obtain ⟨H, ι, _, bs, w, hH, hHH0, hK, hw⟩ := th_basis ρ hyp.2.2.2.2.2 N hNo
  refine ⟨hfd, ⟨_, th_spec hD0 ρ N bs w H hH hHH0 hK hw⟩,
    fun Th Th' h1 h2 => th_unique ρ N bs w H hH hHH0 hK hw Th Th' h1 h2,
    ⟨Finset.univ.image w, fun Th hTh => th_poly ρ N bs w H hH hHH0 hK hw Th hTh⟩,
    fun d => ⟨⟨th_conj N hNn d, th_conj_spec N hNn d⟩,
      fun c c' h1 h2 => th_conj_unique N hNn d c c' h1 h2,
      fun Th c hTh hc => th_comm ρ hyp.2.2.2.2.1 hyp.2.1 N hNn hNo bs w H hH hHH0 hK hw d
        Th c hTh hc⟩⟩

end

end AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence
