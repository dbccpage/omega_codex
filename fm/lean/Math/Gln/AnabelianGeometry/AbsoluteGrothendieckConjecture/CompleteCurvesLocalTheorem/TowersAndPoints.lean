import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.TowerPoints.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Theorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.OpennessWithWeights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.WeightZero
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.SmoothCurveNoNode
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNodeTheorems

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceTowers AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers AbsoluteGrothendieck.ClosedSurfaceTowers.CompleteCurveRecognition Topology
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base Arith)
variable (p : ℕ) [Fact p.Prime]

def CompleteCurveTowerExists : Prop := ∀ (X : Base p) (A : Arith X), NoStableMaximalProcyclicClass p X.ρ → ∃ T : Pre A, T.Tower
def CompleteCurveClassPointsExist : Prop := ∀ (X : Base p) (A : Arith X), NoStableMaximalProcyclicClass p X.ρ → Pts A

variable {p} in
theorem uf_of_noStableProcyclicClass (X : Base p) (h : NoStableMaximalProcyclicClass p X.ρ) : ClosedSurfaceClasses.L0.HasUniformSymmetricWeights p X := by
  obtain ⟨-, ⟨s, -, h1, -, -, h2⟩, -⟩ := SenWeightsSurfaceGroups.weightTheoremNoStableClass_holds p X.H0 X.F X.ρ X.g X.α X.β X.hyp.1 X.hyp.2.1 X.hyp.2.2 h
  exact ⟨s, h2, h1⟩

theorem localTheoremCompleteCurves_of_towers_points (hT : CompleteCurveTowerExists p) (hP : CompleteCurveClassPointsExist p) : LocalTheoremCompleteCurvesFromWeights p := by
  intro G1 H0 F _ _ _ _ _ _ ρ1 ρ g a b h1 h2 h3 h4 h5 h7
  have hns := noNodeRestrictsToInertia_holds p _ (as_arith h1 h2 h3 h4 h5) h7
  obtain ⟨T, hT⟩ := hT _ (as_arith h1 h2 h3 h4 h5) hns
  exact closedSurfaceTowers_End p _ (as_arith h1 h2 h3 h4 h5) ⟨T, hT, UnramifiedTowerOpen.unramifiedTowerOpen_Op p _ _ T hT⟩ (hP _ _ hns)

theorem localTheoremEquivalence_of_localTheorem (hL : LocalTheoremCompleteCurvesFromWeights p) : ClosedTheoremAsEquivalence p := by
  intro hp G1 H0 F _ _ _ _ _ _ ρ1 ρ g a b hP hS hA
  refine ⟨fun ⟨h1, h2, h3, h4⟩ => hL G1 H0 F ρ1 ρ g a b ⟨hp, ?_, hP, ⟨g, a, b, hS⟩, ?_, h1⟩ hS hA h3 h2 h4,
    fun h => ?_⟩
  · have e : (H0 : Set (padicInertiaSubgroup p)) = Subtype.val ⁻¹' (G1 : Set (padicAbsGaloisGroup p)) := Set.ext hA.2.2.1
    rw [e]
    exact hA.1.preimage continuous_subtype_val
  · have e : (fun q : H0 × F => ρ q.1 q.2) = fun q : H0 × F => ρ1 ⟨_, (hA.2.2.1 q.1).1 q.1.2⟩ q.2 :=
      funext fun q => by rw [hA.2.2.2 q.1 _ rfl]
    show Continuous fun q : H0 × F => ρ q.1 q.2
    rw [e]
    exact hA.2.1.comp ((((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).subtype_mk _).prodMk
      continuous_snd)
  · obtain ⟨h1, h2, -, -, -, h5⟩ := localTheoremConverse_holds p hp G1 H0 F ρ1 ρ g hS.1 hA h
    exact ⟨h1.2.2.2.2.2, h2, h5 a b hS, NodalSurfaceGroup.smoothCurveGroupNoNode_holds₂ p hp G1 H0 F ρ1 ρ g hS.1 hA h⟩

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂
