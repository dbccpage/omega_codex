import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Definitions.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Definitions.TowerStatements

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower.LevelAbelRelation
open AbsoluteGrothendieck.CompleteCurveLocalTheorem.PointsSpecialisationsForms AbsoluteGrothendieck.CompleteCurveLocalTheorem.PointsSpecialisationsForms.Tp
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0
  Matrix Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def ab_P {X : Ctx p} {M : L0.Mod X} (z : Pt M) : Prop :=
  ∃ (N : ℕ) (hh : ℤ_[p]) (μ : Fin N → M.B) (U : Subgroup (padicInertiaSubgroup p)), IsOpen (U : Set (padicInertiaSubgroup p)) ∧ hh ≠ 0 ∧
    (∀ c, μ c ≠ 0) ∧ (∀ u ∈ U, ∀ j c, u • form (z.c j) (μ c) = form (z.c j) (μ c)) ∧
    ∀ XX, z.Reps XX → ∀ j k, ∑ x ∈ XX, (z.m x : z.G.CC) * z.E x j k =
        ∑ c, z.G.io (GaussFieldAbelConverse.zc p hh * form (z.c j) (μ c) * form (z.c k) (μ c)) / z.β (μ c)

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower.LevelAbelRelation
end
