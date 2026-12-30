import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Reduction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Statement

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
open ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts
open scoped Pointwise
def CompleteCurveLocalGroup : Prop := CurvesOverTowers.ForallCurvesWithCusps fun p _ X A => CurveAtEachPlace.V.SecondAutomorphismAuxCondition A → ∃ (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (E : HyperbolicCurves.Cu X Y.Q), E.J = A.J ∧ (∀ q, ∃ s ∈ E.J, E.π s = q) ∧ (∀ s ∈ K.ProPQuotientKernel₂ A, E.π s = 1) ∧ (∀ V ∈ A.C, ∀ s ∈ A.J, s • V = V → E.π s = 1) ∧
  (∀ N : OpenNormalSubgroup Y.Q, ∃ H, A.IsCoveringGroup H ∧ ∀ s, s ∈ H ↔ s ∈ A.J ∧ E.π s ∈ N) ∧ ∀ S : Set X.Ω, S.Finite → IR.IrreducibleOnCofinalLayers p {k | ∃ s ∈ X.PointwiseFixingSubgroup S, ∃ (κ : _) (q : Y.Q), E.IsCompatibleAutomorphismPair s κ ∧ k = ⇑(MulAut.conj q * κ)}
end ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
