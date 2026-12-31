import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Reduction.Part02

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts
def DPc : Prop := CurvesOverTowers.ForallCurvesWithCusps fun p _ _ D => D.C = ∅ → (∃ H, D.IsCoveringGroup H ∧ (H.subgroupOf D.J).Normal ∧ (∃ e, H.relIndex D.J = p ^ e) ∧ ∃ a ∈ D.J, ∃ b ∈ D.J, a * b * a⁻¹ * b⁻¹ ∉ H) → V.SecondAutomorphismAuxCondition D
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
