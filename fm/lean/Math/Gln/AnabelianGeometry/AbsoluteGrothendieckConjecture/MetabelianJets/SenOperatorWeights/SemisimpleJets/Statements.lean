import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Statements

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Jet
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Filter Topology
open AbsoluteGrothendieck.L0 (form chi shift dZ)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def relationSpanModOrder (M : Dat p) (ζ : Fin M.h → ℂ_[p]) (j : ℕ) : Submodule ℂ_[p] (Fin M.R → padicComplexPowerSeries p M.h) :=
  Submodule.span ℂ_[p] {x | ∃ c : Fin M.f → padicComplexPowerSeries p M.h, ∀ r I, multiIndexTotalDegree I < j →
    MvPowerSeries.coeff I (x r) = MvPowerSeries.coeff I (∑ k, c k * shift p ζ (zA p (M.ρ k r)))}
def senOperatorAt (M : Dat p) (ζ : Fin M.h → ℂ_[p]) (x : Fin M.R → padicComplexPowerSeries p M.h) : Fin M.R → padicComplexPowerSeries p M.h :=
  SenOperatorOnVectors p M.N (M.T.map (shift p ζ)) x
def jetsSpannedByIntegralEigenvectors (M : Dat p) (ζ : Fin M.h → ℂ_[p]) (j : ℕ) : Prop :=
  ∃ (n : ℕ) (u : Fin n → Fin M.R → padicComplexPowerSeries p M.h) (w : Fin n → ℤ),
    (∀ i, senOperatorAt p M ζ (u i) - (w i : padicComplexPowerSeries p M.h) • u i ∈ relationSpanModOrder p M ζ j) ∧
    ∀ v, ∃ a : Fin n → ℂ_[p], v - ∑ i, a i • u i ∈ relationSpanModOrder p M ζ j
open Classical in
def surfaceGroupLiftSection (X : SurfaceGroupLiftData p) (y : X.F) : X.Ph := if h : ∃ z, X.pr z = y then h.choose else 1
def relationFunctionalsWeightSpanned : Prop := ∀ (X : SurfaceGroupLiftData p) (_ : AugmentationJetsHodgeTate p X.ρ) (M : OpenSubgroupAugmentationModule X) (ζ : Fin M.h → ℂ_[p]), (∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1) → ∀ j : ℕ,
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ M.act.G ∧
      ∀ l : (Fin M.R → padicComplexPowerSeries p M.h) →ₗ[ℂ_[p]] ℂ_[p], (∀ x ∈ relationSpanModOrder p M.toDat ζ j, l x = 0) →
        (fun y : M.V => l fun r => shift p ζ (zA p (M.D (surfaceGroupLiftSection p X (y : X.F)) r))) ∈
          WeightFunctionSpan p (acW p X.ρ M.V) H Set.univ
def senEigenspanOfWeightVectors : Prop := ∀ (X : SurfaceGroupLiftData p) (M : OpenSubgroupAugmentationModule X) (ζ : Fin M.h → ℂ_[p]), (∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1) → ∀ j : ℕ,
    (∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ M.act.G ∧
      ∀ l : (Fin M.R → padicComplexPowerSeries p M.h) →ₗ[ℂ_[p]] ℂ_[p], (∀ x ∈ relationSpanModOrder p M.toDat ζ j, l x = 0) →
        (fun y : M.V => l fun r => shift p ζ (zA p (M.D (surfaceGroupLiftSection p X (y : X.F)) r))) ∈
          WeightFunctionSpan p (acW p X.ρ M.V) H Set.univ) → jetsSpannedByIntegralEigenvectors p M.toDat ζ j
def semisimpleJetsOfEigenspan : Prop := ∀ (M : Dat p) (ζ : Fin M.h → ℂ_[p]), (∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1) → ∀ j : ℕ,
    jetsSpannedByIntegralEigenvectors p M ζ j → ∃ l : List ℤ, l.Nodup ∧ ∀ v : Fin M.R → padicComplexPowerSeries p M.h, ∃ c : Fin M.f → padicComplexPowerSeries p M.h,
      ∀ r I, multiIndexTotalDegree I < j →
        MvPowerSeries.coeff I (l.foldr (fun w x => SenOperatorOnVectors p M.N (M.T.map (shift p ζ)) x - (w : padicComplexPowerSeries p M.h) • x) v r) =
          MvPowerSeries.coeff I (∑ k, c k * shift p ζ (zA p (M.ρ k r)))

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Jet
