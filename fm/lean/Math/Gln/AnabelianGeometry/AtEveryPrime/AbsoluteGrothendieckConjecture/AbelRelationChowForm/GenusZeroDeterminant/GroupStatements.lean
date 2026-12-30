import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.GenusZeroDeterminant.GroupStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.Statement

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroDeterminant
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def CuspClassesOnlySumRelationAtEveryPrime : Prop := InCAtEveryPrime p → GaussFieldCocycleHypothesesAtEveryPrime p → ∀ X : CtxAtEveryPrime p, X.g = 0 → 3 ≤ X.n → NoStableNoncuspidalClass p X.ρ X.x → ∀ (M : ModAtEveryPrime X), M.IsFull →
    ∀ (g' n' : ℕ) (α' β' : Fin g' → M.V) (y : Fin n' → M.V), MarkSys p α' β' y → AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x M.V y →
    ∀ s : Fin n' → ℤ_[p], ∑ e, s e • M.ab (y e : X.F) = 0 → ∀ e e', s e = s e'

end

end AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroDeterminant
