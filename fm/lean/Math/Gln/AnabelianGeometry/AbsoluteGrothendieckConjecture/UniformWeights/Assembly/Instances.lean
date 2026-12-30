import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.Assembly.Equivalences
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.LocalEquivalence

namespace AbsoluteGrothendieck.UniformWeights.UniformWeightsAssembly
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.T0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem as_imp_refl (J : ActionCondition₂ p) : ConditionImplies p J J := fun _ _ _ _ _ _ _ _ _ _ _ h => h

theorem as_good {J : ActionCondition₂ p} (h : ConditionImplies p (cM p) J) {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ρ : H0 →* MulAut F} {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hM : MarkedGaloisHypotheses p H0 F ρ α β x) (hW : OnlyWeightsZeroOne p ρ)
    (c : Fin n) (hc : MagnusFoxCusps.AtCusp p ρ (x c)) : J H0 F ρ :=
  h H0 F ρ hM.1.2.1 hM.1.2.2.2.2.1 (SenOperatorOnFunctions.Top.inertiaFrobeniusOutsideFiniteSet_holds p H0 F ρ g n α β x hM hW c hc)

theorem IffW_of_ImpP_of_AllP {J : ActionCondition₂ p} (h : ConditionImplies p (cM p) J) (hA : AllP p J) : IffW p J :=
  fun H0 F _ _ _ _ _ _ ρ g n α β x hM c hc => ⟨hA H0 F ρ g n α β x hM, fun hW => as_good p h hM hW c hc⟩

theorem IffN_of_ImpP_of_curveGroupIffCuspSection {J : ActionCondition₂ p} (h : ConditionImplies p (cM p) J) (hI : SmoothCurveNoNode.CurveGroupEquivalence p) (hC : CappingForCondition p J) : ConditionsIffGroupOfCurve p J := by
  intro hp G1 H0 F _ _ _ _ _ _ ρ1 ρ g n α β x c0 hP hM hE hA
  rw [← hI hp G1 H0 F ρ1 ρ g n α β x c0 hP hM hE hA]
  obtain ⟨k1, k2, k3⟩ := CurveSurfaceGroup.as_marked hE
  refine and_congr_right fun h1 => and_congr_left fun hN => ?_
  have hH : MarkedGaloisHypotheses p H0 F ρ α β x := ⟨⟨hp, k1, hP, CurveSurfaceGroup.freeP_of_markSys hM, k2, h1⟩, hM, k3⟩
  exact ⟨hC H0 F ρ g n α β x hH (cuspSupportOfNoStableClass_holds p H0 F ρ g n α β x hH (CrossedProductTowers.TowerReduction₂.noStableNoncuspidalClass_of_ext hH hE hN)),
    fun hW => as_good p h hH hW c0 hA⟩

theorem as_instf {J : ActionCondition₂ p} (h : ConditionImplies p (cM p) J) (hI : SmoothCurveNoNode.ExistsCurveGroupInstance p) : ExistsInstanceOfLocalHypotheses p J := by
  intro hp g n c0 h3
  obtain ⟨G1, H0, F, i1, i2, i3, i4, i5, i6, ρ1, ρ, α, β, x, hM, hW, hE, -, hc, hN, hX⟩ := hI hp g n c0 h3
  exact ⟨G1, H0, F, i1, i2, i3, i4, i5, i6, ρ1, ρ, α, β, x, hM, as_good p h hM hW c0 hc, hE, hc, hN,
    cuspSupportOfNoStableClass_holds p H0 F ρ g n α β x hM (CrossedProductTowers.TowerReduction₂.noStableNoncuspidalClass_of_ext hM hE hN), hX⟩

end
end AbsoluteGrothendieck.UniformWeights.UniformWeightsAssembly
