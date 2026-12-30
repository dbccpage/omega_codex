import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Statements

namespace AbsoluteGrothendieck.WeightTowerSplitting
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Dp_Cut : Prop := ∀ (A : ChainFormData p) (act : OpenInertiaAction p A.h) (U : padicInertiaSubgroup p → Matrix (Fin A.R) (Fin A.R) (padicIntMvPowerSeries p A.h))
    (N : Matrix (Fin A.h) (Fin A.h) ℂ_[p]) (T : Matrix (Fin A.R) (Fin A.R) (padicComplexPowerSeries p A.h)) (s : ℤ → ℕ),
    A.Gal act U N T s → ∀ ζ, Tor p ζ → ζ ≠ 1 → ∀ (k : Fin (2 * neg s + 1) → Fin A.R → ℂ_[p])
      (M : padicInertiaSubgroup p → Matrix (Fin (2 * neg s + 1)) (Fin (2 * neg s + 1)) ℂ_[p]) (H : Subgroup (padicInertiaSubgroup p)),
      IsOpen (H : Set (padicInertiaSubgroup p)) → LinearIndependent ℂ_[p] k → (∀ i, A.dz ζ ⬝ᵥ k i = 0) →
      A.SpanOfValuesAt ζ ≤ Submodule.span ℂ_[p] (Set.range k) →
      (∀ σ ∈ H, ∀ i, (U σ).map (ev p ζ) *ᵥ (fun r => (σ : padicAbsGaloisGroup p) • k i r) = ∑ j, M σ i j • k j) →
      ∃ (γ : ℤ) (H' : Subgroup (padicInertiaSubgroup p)) (x : ℂ_[p]), γ ≤ neg s ∧ IsOpen (H' : Set (padicInertiaSubgroup p)) ∧ x ≠ 0 ∧
        ∀ σ ∈ H', (M σ).det * (σ : padicAbsGaloisGroup p) • x = chi p (σ : padicAbsGaloisGroup p) ^ (γ + 1) * x

end
end AbsoluteGrothendieck.WeightTowerSplitting
