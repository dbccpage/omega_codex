import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Statements

namespace AbsoluteGrothendieck.OpenSubgroupModule.Jet
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Filter Topology
open AbsoluteGrothendieck.L0 (form chi shift dZ)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def relationJetSubmodule (M : Dat p) (ζ : Fin M.h → ℂ_[p]) (j : ℕ) : Submodule ℂ_[p] (Fin M.R → padicComplexPowerSeries p M.h) :=
  Submodule.span ℂ_[p] {x | ∃ c : Fin M.f → padicComplexPowerSeries p M.h, ∀ r I, multiIndexTotalDegree I < j →
    MvPowerSeries.coeff I (x r) = MvPowerSeries.coeff I (∑ k, c k * shift p ζ (zA p (M.ρ k r)))}
def senOperatorAtTorsionPoint (M : Dat p) (ζ : Fin M.h → ℂ_[p]) (x : Fin M.R → padicComplexPowerSeries p M.h) : Fin M.R → padicComplexPowerSeries p M.h :=
  SenOperatorOnVectors p M.N (M.T.map (shift p ζ)) x
def jetsSpannedByEigenvectors (M : Dat p) (ζ : Fin M.h → ℂ_[p]) (j : ℕ) : Prop :=
  ∃ (n : ℕ) (u : Fin n → Fin M.R → padicComplexPowerSeries p M.h) (w : Fin n → ℤ),
    (∀ i, senOperatorAtTorsionPoint p M ζ (u i) - (w i : padicComplexPowerSeries p M.h) • u i ∈ relationJetSubmodule p M ζ j) ∧
    ∀ v, ∃ a : Fin n → ℂ_[p], v - ∑ i, a i • u i ∈ relationJetSubmodule p M ζ j
open Classical in
def projectionLift (X : Ctx p) (y : X.F) : X.Ph := if h : ∃ z, X.pr z = y then h.choose else 1
def functionalsSpannedByWeightVectors : Prop := ∀ (X : Ctx p) (M : Mod X) (ζ : Fin M.h → ℂ_[p]), (∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1) → ∀ j : ℕ,
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ M.act.G ∧
      ∀ l : (Fin M.R → padicComplexPowerSeries p M.h) →ₗ[ℂ_[p]] ℂ_[p], (∀ x ∈ relationJetSubmodule p M.toDat ζ j, l x = 0) →
        (fun y : M.V => l fun r => shift p ζ (zA p (M.D (projectionLift p X (y : X.F)) r))) ∈
          WeightFunctionSpan p (acW p X.ρ M.V) H Set.univ
def eigenvectorsOfWeightVectors : Prop := ∀ (X : Ctx p) (M : Mod X) (ζ : Fin M.h → ℂ_[p]), (∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1) → ∀ j : ℕ,
    (∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ M.act.G ∧
      ∀ l : (Fin M.R → padicComplexPowerSeries p M.h) →ₗ[ℂ_[p]] ℂ_[p], (∀ x ∈ relationJetSubmodule p M.toDat ζ j, l x = 0) →
        (fun y : M.V => l fun r => shift p ζ (zA p (M.D (projectionLift p X (y : X.F)) r))) ∈
          WeightFunctionSpan p (acW p X.ρ M.V) H Set.univ) → jetsSpannedByEigenvectors p M.toDat ζ j
def semisimpleJetsOfEigenvectors : Prop := ∀ (M : Dat p) (ζ : Fin M.h → ℂ_[p]), (∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1) → ∀ j : ℕ,
    jetsSpannedByEigenvectors p M ζ j → ∃ l : List ℤ, l.Nodup ∧ ∀ v : Fin M.R → padicComplexPowerSeries p M.h, ∃ c : Fin M.f → padicComplexPowerSeries p M.h,
      ∀ r I, multiIndexTotalDegree I < j →
        MvPowerSeries.coeff I (l.foldr (fun w x => SenOperatorOnVectors p M.N (M.T.map (shift p ζ)) x - (w : padicComplexPowerSeries p M.h) • x) v r) =
          MvPowerSeries.coeff I (∑ k, c k * shift p ζ (zA p (M.ρ k r)))

theorem semisimpleJets_of_weightVectors_of_eigenvectors (hA : functionalsSpannedByWeightVectors p) (hB : eigenvectorsOfWeightVectors p) (hC : semisimpleJetsOfEigenvectors p) : Jet_Cut p := fun X M ζ hζ j =>
  hC M.toDat ζ hζ j (hB X M ζ hζ j (hA X M ζ hζ j))

end
end AbsoluteGrothendieck.OpenSubgroupModule.Jet
