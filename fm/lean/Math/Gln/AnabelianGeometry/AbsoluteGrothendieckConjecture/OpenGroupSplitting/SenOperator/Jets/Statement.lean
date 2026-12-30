import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.OpenAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Jets.EigenvectorStatement

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.O

open AbsoluteGrothendieck.GaussPointSenTheory.J
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  MvPowerSeries

noncomputable section

def jetEigenvectorsAtTorsionPoint : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (d e : ℕ)
    (act : OpenInertiaAction p (d + 1 + e))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])),
    openActionHodgeTateData p d e act c up →
    ∀ (R : ℕ) (H0 H1 : Subgroup (padicInertiaSubgroup p))
      (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e)))
      (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (n1 : ℕ) (c' : ℝ),
    galoisOpenActionCocycleData p (d + 1 + e) R act H0 U → isSenOperatorOnSeries p d e act c up H0 H1 U T0 n1 c' →
    ∀ (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (u : Fin e → padicComplexPowerSeries p (d + 1 + e)),
    isLogHodgeTateDecomposition p d e c up th u →
    ∀ (N : ℕ) (z : Fin (d + 1 + e) → ℂ_[p]), (∀ i, (1 + z i) ^ (p ^ N) = 1) →
    ∀ m : ℕ, (∀ i, ‖z i‖ ≤ torsionPointRadius p m) → ∀ k : ℕ,
    ∃ (κ : Type) (_ : Fintype κ) (ev : κ → (Fin R × multiIndexDegLe (d + 1 + e) k → ℂ_[p]))
      (wt : κ → ℕ),
      LinearIndependent ℂ_[p] ev ∧ (k = 0 → ∀ t, wt t ≤ 1) ∧
      (∀ t, jetOperator c th z k T0 (ev t) = (wt t : ℂ_[p]) • ev t) ∧
      (∀ t, ∃ v : Fin R → padicComplexPowerSeries p (d + 1 + e),
        (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) (torsionPointRadius p m)) ∧ jetCoeffsAt z k v = ev t) ∧
      (∀ v : Fin R → padicComplexPowerSeries p (d + 1 + e),
        (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) (torsionPointRadius p m)) →
        jetCoeffsAt z k (fun r => senDerivation₂ p d e c th (v r) + (T0.mulVec v) r) =
          jetOperator c th z k T0 (jetCoeffsAt z k v)) ∧
      ∀ v : Fin R → padicComplexPowerSeries p (d + 1 + e),
        (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) (torsionPointRadius p m)) →
        ∃ a : κ → ℂ_[p], jetCoeffsAt z k v = ∑ t, a t • ev t

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.O
