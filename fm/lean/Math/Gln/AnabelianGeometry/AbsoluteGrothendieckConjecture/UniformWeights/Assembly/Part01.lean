import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CappingStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.WeightZero
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.Reduction.Lemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.LocalEquivalence

namespace AbsoluteGrothendieck.UniformWeights.UniformWeightsAssembly
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.T0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem as_w : WeightConditionOfSenWeights p := by
  intro hW H0 F _ _ _ _ _ _ ρ g a b hG hS hH hN hJ
  obtain ⟨-, ⟨s, -, -, -, -, hU⟩, -⟩ := SenWeightsSurfaceGroups.weightTheoremNoStableClass_holds p H0 F ρ g a b hG hS hH hN
  exact hW H0 F ρ g a b s ⟨hG, hS, hH, hU⟩ hJ

theorem curveGroupOfWeightCondition_of_capping (hC : CappingOfWeightCondition p) : CurveGroupOfWeightCondition p := by
  intro hW G1 H0 F _ _ _ _ _ _ ρ1 ρ g n α β x c0 hM hJ hE hc hn hN
  have hZ := cuspSupportOfNoStableClass_holds p H0 F ρ g n α β x hM (CrossedProductTowers.TowerReduction₂.noStableNoncuspidalClass_of_ext hM hE hN)
  exact (CurveSurfaceGroup.localTheoremIff_holds p hM.1.1 G1 H0 F ρ1 ρ g n α β x c0 hM.1.2.2.1 hM.2.1 hE hc hn hN).1
    ⟨hM.1.2.2.2.2.2, hC hW H0 F ρ g n α β x hM hZ hJ⟩

end
end AbsoluteGrothendieck.UniformWeights.UniformWeightsAssembly
