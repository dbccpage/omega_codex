import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.AbelConverse.AbelRelationFiniteExtension
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Notation


section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.AbelRelationFiniteExtension
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.Tp
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  Matrix Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

def ab_P_atEveryPrime {X : CtxAtEveryPrime p} {M : L0.ModAtEveryPrime X} (z : PtAtEveryPrime M) : Prop :=
  ∃ (N : ℕ) (hh : ℤ_[p]) (μ : Fin N → M.B) (U : Subgroup (padicInertiaSubgroup p)), IsOpen (U : Set (padicInertiaSubgroup p)) ∧ hh ≠ 0 ∧
    (∀ c, μ c ≠ 0) ∧ (∀ u ∈ U, ∀ j c, u • form (z.c j) (μ c) = form (z.c j) (μ c)) ∧
    ∀ XX, z.Reps XX → ∀ j k, ∑ x ∈ XX, (z.m x : z.G.CC) * z.E x j k =
        ∑ c, z.G.io (GaussFieldAbelConverse.zc p hh * form (z.c j) (μ c) * form (z.c k) (μ c)) / z.β (μ c)

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.AbelRelationFiniteExtension

end
