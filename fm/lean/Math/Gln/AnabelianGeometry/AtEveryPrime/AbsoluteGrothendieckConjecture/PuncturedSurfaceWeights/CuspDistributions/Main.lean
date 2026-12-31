import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspDistributions.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.IntermediateStatements


namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspDistribution
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem kap_main_atEveryPrime : CuspDistributionOnClassFunctionsAtEveryPrime p := by
  intro hCuspFormOfCuspidalRep hp F _ _ _ _ _ _ g n α β x hP hM e hec he1 Q hQ
  have hmal := (hCuspFormOfCuspidalRep hp F g n α β x hP hM).2.2
  exact kap_gen p x e hec he1 (fun c => kap_inj p hM c (e c) (hec c) (he1 c)) hmal Q hQ

end

end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspDistribution
