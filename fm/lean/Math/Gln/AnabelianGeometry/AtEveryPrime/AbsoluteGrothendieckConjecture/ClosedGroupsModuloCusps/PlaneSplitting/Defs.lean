import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.PlaneSplitting.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ThickLeaves.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.PlaneLattice

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.PlaneSplitting
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology Matrix
open AbsoluteGrothendieck.L0 (GaussField₂ form Eqv)
open AbsoluteGrothendieck.T0 (PS LeafSeriesFractionField Gen WeightedEulerOperator EulerDerivationFractionField ik sK onL zA HolomorphicFunctions HLe PLe WtF DatAtEveryPrime)
open AbsoluteGrothendieck.LeafAlmostInvariantDescent (CharacterSumFunctions br GenericAtAllScales pr)
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.ConstantClassPlane (wg SrcAtEveryPrime)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {p} {X : Up.L0.CtxAtEveryPrime p} {M : Up.L0.ModAtEveryPrime X} {z : Up.L0.PtAtEveryPrime M} (s : SrcAtEveryPrime z)

def btAtEveryPrime : Fin 2 → (Fin M.h → ℤ_[p]) → s.G.CC := ![s.β, s.γ]

def restrictToPlaneAtEveryPrime (f : padicComplexPowerSeries p M.h) : PS 1 s.G.CC := onL s.G.io (btAtEveryPrime s) f

def MidAtEveryPrime (c : Fin M.R → padicIntMvPowerSeries p M.h) (r : Fin 2 → ℝ) : Prop :=
  ∀ x : s.G.CC, ∃ XX : Finset s.G.CC, (∀ y ∈ XX, ∀ y' ∈ XX, Eqv s.β y y' → y = y') ∧
    (∀ y ∈ XX, Eqv s.β x y → y = x) ∧ ∀ n : ℕ,
    Fam p (btAtEveryPrime s) (pr p n r) (M.T.map (restrictToPlaneAtEveryPrime s) + Matrix.diagonal fun _ => restrictToPlaneAtEveryPrime s (OpenSubgroupModule.lg p M.lam))
      (fun i => br (btAtEveryPrime s) (s.δ i) - 1) (fun i => restrictToPlaneAtEveryPrime s (zA p (c i)))
      (fun r0 l0 i => restrictToPlaneAtEveryPrime s (zA p (kos p s.δ r0 l0 i))) XX

end

def PlaneEigenvectorFamiliesExistAtEveryPrime (Q : Prop → Prop) : Prop := ∀ (X : Up.L0.CtxAtEveryPrime p) (M : Up.L0.ModAtEveryPrime X) (z : Up.L0.PtAtEveryPrime M) (s : SrcAtEveryPrime z) (H : Subgroup s.Γ),
    s.IsPlaneBase H → s.OnP → ∀ (g : ℕ) (α β : Fin g → M.V) (y : Fin 1 → M.V) (cu : Fin M.R → ConstantClassPlane.IteratedPowerSeries s.G.CC),
    AbsoluteGrothendieck.CuspedSurfaceGroupWeights.MarkSys p α β y → AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x M.V y → cu = (fun r : Fin M.R => s.iwasawaToPlane (M.D (y 0) r)) →
    ConstantClassPlane.ThP s.T cu = cu → (s.γ = 0 ∨ ∑ r : Fin M.R, s.β (s.δ r) * ConstantClassPlane.co (cu r) 0 1 ≠ 0) → Q (s.γ = 0) →
    ∀ r : Fin 2 → ℝ, GenericAtAllScales (btAtEveryPrime s) r → Dom p (btAtEveryPrime s) r → MidAtEveryPrime s (M.D (y 0)) r

def DegeneratePlaneFamiliesExistAtEveryPrime : Prop := PlaneEigenvectorFamiliesExistAtEveryPrime p id

def NondegeneratePlaneFamiliesExistAtEveryPrime : Prop := PlaneEigenvectorFamiliesExistAtEveryPrime p Not

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.PlaneSplitting
