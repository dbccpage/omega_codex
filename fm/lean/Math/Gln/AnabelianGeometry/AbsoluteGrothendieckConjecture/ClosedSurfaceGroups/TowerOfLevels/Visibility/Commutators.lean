import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Definitions.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Definitions.TowerStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Classes.ClassesOfPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Classes.ClassStabiliser
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Classes.FoxRange

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.W80.I
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0 Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.CompleteCurveLocalTheorem.W72 AbsoluteGrothendieck.CompleteCurveLocalTheorem.W72.LevelTowerAux2 AbsoluteGrothendieck.CompleteCurveLocalTheorem.W72.Step AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} (M : Mod X)

theorem ab_mul_of_mem₂ {v w : X.F} (hv : v ∈ M.V) (hw : w ∈ M.V) : M.ab (v * w) = M.ab v + M.ab w := by
  obtain ⟨-, -, act, -, -, U, hP, -⟩ := (exists_pair_foxDerivationMatrix M)
  exact abelianCoords_mul hP.2.2.1 hv hw

theorem ab_inv_of_mem₂ {v : X.F} (hv : v ∈ M.V) : M.ab v⁻¹ = -M.ab v := by
  obtain ⟨-, -, act, -, -, U, hP, -⟩ := (exists_pair_foxDerivationMatrix M)
  have := ab_mul_of_mem₂ M hv (M.V.inv_mem hv)
  rw [mul_inv_cancel, abelianCoords_one hP.2.2.1] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.W80.I
end

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.W80.I
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0 Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.CompleteCurveLocalTheorem.W72 AbsoluteGrothendieck.CompleteCurveLocalTheorem.W72.LevelTowerAux2
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} (M : Mod X)

theorem commutator_mem_and_ab_eq_zero {a b : X.F} (ha : a ∈ M.V) (hb : b ∈ M.V) :
    a * b * a⁻¹ * b⁻¹ ∈ M.V ∧ M.ab (a * b * a⁻¹ * b⁻¹) = 0 := by
  have h1 := M.V.mul_mem ha hb
  have h2 := M.V.mul_mem h1 (M.V.inv_mem ha)
  refine ⟨M.V.mul_mem h2 (M.V.inv_mem hb), ?_⟩
  rw [ab_mul_of_mem₂ M h2 (M.V.inv_mem hb), ab_mul_of_mem₂ M h1 (M.V.inv_mem ha), ab_mul_of_mem₂ M ha hb, ab_inv_of_mem₂ M ha, ab_inv_of_mem₂ M hb]
  abel

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.W80.I
end
