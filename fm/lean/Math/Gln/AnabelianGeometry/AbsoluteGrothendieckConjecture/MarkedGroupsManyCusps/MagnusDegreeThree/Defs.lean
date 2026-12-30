import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.ActionOnCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.TruncatedTensorDerivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.LengthTwoBlock
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.RelatorFixed
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.SurfaceRelatorCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DegreeThreeAlgebra
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeExists

namespace AbsoluteGrothendieck.MagnusFoxCusps.ReducedMagnusExpansion

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo
  AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def magnusCoordHandleWords {V : Type} {g m : ℕ} (μ : V → List (Fin (g * 2 + m)) → ℤ_[p]) :
    V → List (Fin (g * 2)) → ℤ_[p] :=
  fun v w => μ v (w.map (ab m))

def includeGenusWord {g n : ℕ} (m : ℕ) (w : nonemptyWordLe (g * 2) n) : nonemptyWordLe (g * 2 + m) n :=
  ⟨w.1.map (ab m), by simpa using w.2⟩

def WordInclusionMatrix {g : ℕ} (m : ℕ) (j : nonemptyWordLe (g * 2) 2) (i : nonemptyWordLe (g * 2 + m) 2) : ℤ_[p] :=
  if i = includeGenusWord m j then 1 else 0

def SurfaceCoordinateActionMatrix (H0 : Subgroup (padicInertiaSubgroup p)) {V : Type} [Group V] {g m : ℕ} (ρ : H0 →* MulAut V)
    (α β : Fin g → V) (μ : V → List (Fin (g * 2 + m)) → ℤ_[p]) (n : ℕ) :
    padicInertiaSubgroup p → Matrix (nonemptyWordLe (g * 2) n) (nonemptyWordLe (g * 2) n) ℤ_[p] :=
  magnusActionMatrix p H0 (gn α β) ρ (magnusCoordHandleWords p μ) n

def Blk {g m : ℕ} (Θ : nonemptyWordLe (g * 2 + m) 2 → nonemptyWordLe (g * 2 + m) 2 → ℂ_[p])
    (Θb : nonemptyWordLe (g * 2) 2 → nonemptyWordLe (g * 2) 2 → ℂ_[p]) : Prop :=
  (∀ j j', Θ (includeGenusWord m j) (includeGenusWord m j') = Θb j j') ∧
    ∀ j i, (∀ j', i ≠ includeGenusWord m j') → Θ (includeGenusWord m j) i = 0

end

end AbsoluteGrothendieck.MagnusFoxCusps.ReducedMagnusExpansion
