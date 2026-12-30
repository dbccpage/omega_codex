import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Definitions.GaussPointStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Definitions.Notation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.Statement

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def SectionGivesBlockAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (L : Subfield z.G.CC) (x0 : z.G.CC)
    (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL))
    (res : isometricAutFixing A.H →* A.U) (cc : RingAut z.G.CC → X.F), A.io = z.G.io → GaussFieldAbelConverse.IsRes A res → z.Grp A.U →
    (∀ σ : isometricAutFixing A.H, cc σ.1 ∈ M.V) →
    (∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1)) →
    (∀ W : Subgroup X.F, IsOpen (W : Set X.F) →
      factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W)) →
    z.G.IsContinuousHomOnOpenSubgroup (fun δ => M.ab (cc δ.1)) ∧
    (z.G.hy (fun δ => M.ab (cc δ.1)) ≠ 0 →
      (∀ k, ∑ j, z.G.θ j * z.G.frm (z.c j) (fun i => z.G.hy (fun δ => M.ab (cc δ.1)) i k) = 0) →
      ∃ x, z.Cl x ∧ z.eta x = - z.G.hy (fun δ => M.ab (cc δ.1)) ∧ ∀ σ : isometricAutFixing A.H,
        z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 x - x = - z.β (M.ab (cc σ.1)))

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.W80
export _root_.AbsoluteGrothendieck.W80 (IsometryFixesDerivationKernelAtEveryPrime)

end AbsoluteGrothendieck.CompleteCurveLocalTheorem.W80

end
