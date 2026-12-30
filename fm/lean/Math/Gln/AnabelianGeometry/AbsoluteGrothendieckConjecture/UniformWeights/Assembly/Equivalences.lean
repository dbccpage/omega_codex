import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.Assembly.CocycleTwist
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CuspEquivalences
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Main

namespace AbsoluteGrothendieck.UniformWeights.UniformWeightsAssembly
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.T0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem IffZ_of_CapP (hC : CappingForCondition p (cM p)) : IffZ p (cM p) := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM hZ c hc
  exact ⟨hC H0 F ρ g n α β x hM hZ, fun hW => SenOperatorOnFunctions.Top.inertiaFrobeniusOutsideFiniteSet_holds p H0 F ρ g n α β x hM hW c hc⟩

theorem as_inst : ExistsInstanceWithCusps p (cM p) := by
  intro hp g n hn h3
  obtain ⟨G1, H0, F, i1, i2, i3, i4, i5, i6, ρ1, ρ, α, β, x, hM, hW, -, -, hc, -⟩ :=
    CurveSurfaceGroup.existsGraphMovingExtension_holds₂ p hp g n ⟨0, hn⟩ h3
  exact ⟨H0, F, i1, i2, i3, i4, i5, i6, ρ, α, β, x, hM, SenOperatorOnFunctions.Top.inertiaFrobeniusOutsideFiniteSet_holds p H0 F ρ g n α β x hM hW _ hc⟩

theorem as_inst_imp {J J' : ActionCondition₂ p} (h : ConditionImplies p J J') (hI : ExistsInstanceWithCusps p J) : ExistsInstanceWithCusps p J' := by
  intro hp g n hn h3
  obtain ⟨H0, F, i1, i2, i3, i4, i5, i6, ρ, α, β, x, hM, hJ⟩ := hI hp g n hn h3
  exact ⟨H0, F, i1, i2, i3, i4, i5, i6, ρ, α, β, x, hM, h H0 F ρ hM.1.2.1 hM.1.2.2.2.2.1 hJ⟩

theorem IffP1_of_CapP (hC : CappingForCondition p (cM p)) : LocalTheoremEquivalenceWithCusps p (cM p) := by
  intro hp G1 H0 F _ _ _ _ _ _ ρ1 ρ g n α β x c0 hP hM hE hA hN
  have ha : CurveSurfaceGroup.Act p ρ1 ρ := ⟨hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1⟩
  obtain ⟨k1, k2, k3⟩ := CurveSurfaceGroup.as_marked hE
  constructor
  · rintro ⟨h1, h2⟩
    have hH : MarkedGaloisHypotheses p H0 F ρ α β x := ⟨⟨hp, k1, hP, CurveSurfaceGroup.freeP_of_markSys hM, k2, h1⟩, hM, k3⟩
    exact ProPCurveIsomorphisms.localTheoremPositiveCusps_holds p G1 H0 F ρ1 ρ g n α β x c0 hH
      (hC H0 F ρ g n α β x hH (cuspSupportOfNoStableClass_holds p H0 F ρ g n α β x hH (CrossedProductTowers.TowerReduction₂.noStableNoncuspidalClass_of_ext hH hE hN)) h2) hE
      ((CurveSurfaceGroup.curveGroup_hypotheses_hold p).lang G1 H0 F ρ1 ρ ha (CurveSurfaceGroup.as_fg F hP (CurveSurfaceGroup.freeP_of_markSys hM)) h1) hA hN
  · intro hX
    obtain ⟨_, _, _, -, -, h1, -, -, h2, -⟩ := CurveSurfaceGroup.localTheoremConverse_holds₄ p hp G1 H0 F ρ1 ρ g n x c0 hM.2.1 ha hX
    have hH : MarkedGaloisHypotheses p H0 F ρ α β x := ⟨⟨hp, k1, hP, CurveSurfaceGroup.freeP_of_markSys hM, k2, h1.1.2.2.2.2.2⟩, hM, k3⟩
    exact ⟨h1.1.2.2.2.2.2, SenOperatorOnFunctions.Top.inertiaFrobeniusOutsideFiniteSet_holds p H0 F ρ g n α β x hH h2 c0 hA⟩

theorem IffP_of_CapP (hC : CappingForCondition p (cM p)) : LocalTheoremEquivalence₂ p (cM p) :=
  fun hp G1 H0 F _ _ _ _ _ _ ρ1 ρ g n α β x c0 hP hM hE hA _ hN =>
    IffP1_of_CapP p hC hp G1 H0 F ρ1 ρ g n α β x c0 hP hM hE hA hN

end
end AbsoluteGrothendieck.UniformWeights.UniformWeightsAssembly
