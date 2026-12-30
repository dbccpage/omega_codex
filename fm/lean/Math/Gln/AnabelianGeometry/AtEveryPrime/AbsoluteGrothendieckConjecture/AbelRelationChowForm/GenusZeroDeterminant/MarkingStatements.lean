import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.GenusZeroDeterminant.MarkingStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.Statement

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroDeterminant
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def GenusZeroOpenSubgroupMarkingAtEveryPrime : Prop := ∀ X : CtxAtEveryPrime p, X.g = 0 → 3 ≤ X.n → NoStableNoncuspidalClass p X.ρ X.x → ∀ V : Subgroup X.F, IsOpen (V : Set X.F) →
    ∃ (g' n' : ℕ) (α' β' : Fin g' → V) (y : Fin n' → V) (H1 : Subgroup (padicInertiaSubgroup p)) (h1 : H1 ≤ X.H0)
      (ρ1 : H1 →* MulAut V), 3 ≤ n' ∧ MarkSys p α' β' y ∧ AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x V y ∧
      (∀ (σ : H1) (v : V), ((ρ1 σ v : V) : X.F) = X.ρ ⟨σ, h1 σ.2⟩ v) ∧ MarkedGaloisHypothesesAtEveryPrime p H1 V ρ1 α' β' y ∧
      GaloisEigenclassElements p ρ1 ⊆ Cusp y

def FoxMatrixPushesToModuleAtEveryPrime : Prop := InCAtEveryPrime p → GaussFieldCocycleHypothesesAtEveryPrime p → ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h)
    (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)), M.IsFull → Pair p X.ρ M.V act M.ab →
    IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U →
    ∀ (H1 : Subgroup (padicInertiaSubgroup p)) (h1 : H1 ≤ X.H0) (ρ1 : H1 →* MulAut M.V),
    (∀ (σ : H1) (v : M.V), ((ρ1 σ v : M.V) : X.F) = X.ρ ⟨σ, h1 σ.2⟩ v) →
    ∀ (b' : Fin M.R → (⊤ : Subgroup M.V)), (∀ r, ((b' r : M.V) : X.F) = (M.b r : X.F)) →
    IsFreeProPBasis p (⊤ : Subgroup M.V) M.R b' →
    ∀ (a : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) ℤ_[p]) (UA : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.R)),
    AbsoluteGrothendieck.DeterminantFactorization.IsFoxMatrixOfAction p ρ1 b' a UA →
    ∃ H' : Subgroup (padicInertiaSubgroup p), IsOpen (H' : Set (padicInertiaSubgroup p)) ∧ H' ≤ H1 ∧ H' ≤ act.G ∧
      (∀ σ ∈ H', U σ = (UA σ).map (AbsoluteGrothendieck.DeterminantFactorization.push p fun r => M.ab (M.b r : X.F))) ∧
      (∀ σ ∈ H', ∀ f : padicIntMvPowerSeries p M.R, openActionSubst p act σ (AbsoluteGrothendieck.DeterminantFactorization.push p (fun r => M.ab (M.b r : X.F)) f) =
        AbsoluteGrothendieck.DeterminantFactorization.push p (fun r => M.ab (M.b r : X.F)) (AbsoluteGrothendieck.DeterminantFactorization.push p (a σ) f)) ∧
      (∀ σ ∈ H', ∀ u : Fin M.R → ℤ_[p], act σ (toV p (u ᵥ* Matrix.of fun r => M.ab (M.b r : X.F))) =
        toV p ((u ᵥ* a σ) ᵥ* Matrix.of fun r => M.ab (M.b r : X.F))) ∧
      ∀ (n : ℕ) (xs : Fin n → M.V) (xv : Fin n → Fin M.R → ℤ_[p]),
        AbsoluteGrothendieck.DeterminantFactorization.Coord p b' (fun e => (⟨xs e, Subgroup.mem_top _⟩ : (⊤ : Subgroup M.V))) xv →
        ∀ e, M.ab (xs e : X.F) = xv e ᵥ* Matrix.of fun r => M.ab (M.b r : X.F)

def DetWeightEqAddCuspWeightsAtEveryPrime : Prop := GaussFieldCocycleHypothesesAtEveryPrime p → 2 ≤ p → ∀ (R h N : ℕ) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (UA : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p R)) (Y : Matrix (Fin R) (Fin h) ℤ_[p])
    (H : Subgroup (padicInertiaSubgroup p)) (w : ℤ) (cA : padicInertiaSubgroup p → padicIntMvPowerSeries p R) (x : Fin N → Fin R → ℤ_[p])
    (φ : Fin N → ℂ_[p] → ℂ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, U σ = (UA σ).map (AbsoluteGrothendieck.DeterminantFactorization.push p Y)) →
    (∀ σ ∈ H, (UA σ).det = MvPowerSeries.C ((inertiaCyclotomicChar p σ ^ w : ℤ_[p]ˣ) : ℤ_[p]) * cA σ) →
    (∀ σ ∈ H, MvPowerSeries.constantCoeff (cA σ) = 1) → AbsoluteGrothendieck.DeterminantFactorization.HasCharacterSenWeights p cA (AbsoluteGrothendieck.DeterminantFactorization.cuspWeightSum p x φ) →
    ∀ ξ : Fin h → ℂ_[p], AbsoluteGrothendieck.DeterminantFactorization.Tor p ξ → ∀ (k : ℤ) (H2 : Subgroup (padicInertiaSubgroup p)) (l : ℂ_[p]),
      IsOpen (H2 : Set (padicInertiaSubgroup p)) → l ≠ 0 →
      (∀ σ ∈ H2, AbsoluteGrothendieck.DeterminantFactorization.ev p ξ (U σ).det * l = cyclotomicCharPow p σ k * σ • l) →
      (k : ℂ_[p]) = w + ∑ e, φ e (AbsoluteGrothendieck.DeterminantFactorization.ev p ξ (AbsoluteGrothendieck.DeterminantFactorization.grp p (x e ᵥ* Y)))

end

end AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroDeterminant
