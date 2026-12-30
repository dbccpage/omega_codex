import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Tower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Classes.BasisMultiplicityAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Classes.ClassStabiliser
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Classes.PairRange

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80.I
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72.TowerAuxiliaryBeta AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72.Step AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} (M : Mod X)

theorem ab_mul_eq_add₃ {v w : X.F} (hv : v ∈ M.V) (hw : w ∈ M.V) : M.ab (v * w) = M.ab v + M.ab w := by
  obtain ⟨-, -, act, -, -, U, hP, -⟩ := (exists_pair_foxDerivationMatrix₂ M)
  exact abelianCoords_mul hP.2.2.1 hv hw

theorem ab_inv_eq_neg₂ {v : X.F} (hv : v ∈ M.V) : M.ab v⁻¹ = -M.ab v := by
  obtain ⟨-, -, act, -, -, U, hP, -⟩ := (exists_pair_foxDerivationMatrix₂ M)
  have := ab_mul_eq_add₃ M hv (M.V.inv_mem hv)
  rw [mul_inv_cancel, abelianCoords_one hP.2.2.1] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80.I
end

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80.I
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72.TowerAuxiliaryBeta
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} (M : Mod X)

theorem commutator_mem_and_ab_eq_zero₃ {a b : X.F} (ha : a ∈ M.V) (hb : b ∈ M.V) :
    a * b * a⁻¹ * b⁻¹ ∈ M.V ∧ M.ab (a * b * a⁻¹ * b⁻¹) = 0 := by
  have h1 := M.V.mul_mem ha hb
  have h2 := M.V.mul_mem h1 (M.V.inv_mem ha)
  refine ⟨M.V.mul_mem h2 (M.V.inv_mem hb), ?_⟩
  rw [ab_mul_eq_add₃ M h2 (M.V.inv_mem hb), ab_mul_eq_add₃ M h1 (M.V.inv_mem ha), ab_mul_eq_add₃ M ha hb, ab_inv_eq_neg₂ M ha, ab_inv_eq_neg₂ M hb]
  abel

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80.I
end
