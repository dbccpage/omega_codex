import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.GenusZeroDeterminant.FoxMatrixStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.Statement

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroDeterminant
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ModuleMatrixEqPushedFoxAtEveryPrime : Prop := InCAtEveryPrime p → GaussFieldCocycleHypothesesAtEveryPrime p → ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h)
    (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)), M.IsFull → Pair p X.ρ M.V act M.ab →
    IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U →
    ∀ (H1 : Subgroup (padicInertiaSubgroup p)) (h1 : H1 ≤ X.H0) (ρ1 : H1 →* MulAut M.V),
    (∀ (σ : H1) (v : M.V), ((ρ1 σ v : M.V) : X.F) = X.ρ ⟨σ, h1 σ.2⟩ v) →
    ∀ (b' : Fin M.R → (⊤ : Subgroup M.V)), (∀ r, ((b' r : M.V) : X.F) = (M.b r : X.F)) →
    IsFreeProPBasis p (⊤ : Subgroup M.V) M.R b' →
    ∀ (a : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) ℤ_[p]) (UA : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.R)),
    AbsoluteGrothendieck.DeterminantFactorization.IsFoxMatrixOfAction p ρ1 b' a UA → ∀ σ : padicInertiaSubgroup p, σ ∈ H1 → σ ∈ act.G →
      U σ = (UA σ).map (AbsoluteGrothendieck.DeterminantFactorization.push p fun r => M.ab (M.b r : X.F))

end

end AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroDeterminant
