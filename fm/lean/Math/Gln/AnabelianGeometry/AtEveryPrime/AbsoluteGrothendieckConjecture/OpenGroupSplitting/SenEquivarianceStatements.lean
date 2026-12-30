import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenEquivarianceStatements

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def SenCommutesEquivariantMapAtEveryPrime : Prop := 2 ≤ p → ∀ (d e : ℕ) (act : OpenInertiaAction p (d + 1 + e))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])),
    openActionHodgeTateData p d e act c up → ∀ (R R' : ℕ) (H0 H1 H0' H1' H : Subgroup (padicInertiaSubgroup p))
      (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e)))
      (U' : padicInertiaSubgroup p → Matrix (Fin R') (Fin R') (padicIntMvPowerSeries p (d + 1 + e)))
      (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e)))
      (T0' : Matrix (Fin R') (Fin R') (padicComplexPowerSeries p (d + 1 + e))) (n1 n1' : ℕ) (c1 c1' : ℝ),
    isSenOperatorOnSeries p d e act c up H0 H1 U T0 n1 c1 → isSenOperatorOnSeries p d e act c up H0' H1' U' T0' n1' c1' →
    ∀ (n : ℕ) (Φ : Matrix (Fin R') (Fin R) (padicComplexPowerSeries p (d + 1 + e))),
      (∀ i j, Φ i j ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) (torsionPointRadius p n)) → IsOpen (H : Set (padicInertiaSubgroup p)) →
      (∀ σ ∈ H, Φ * cocycleOverPadicComplex p U σ = cocycleOverPadicComplex p U' σ * Φ.map (semilinearSeriesAction₂ p act σ)) →
      ∀ (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (u : Fin e → padicComplexPowerSeries p (d + 1 + e)),
        isLogHodgeTateDecomposition p d e c up th u → Φ.map (senDerivation₂ p d e c th) + T0' * Φ = Φ * T0

def SenOperatorUniquenessAtEveryPrime : Prop := 2 ≤ p → ∀ (d e : ℕ) (act : OpenInertiaAction p (d + 1 + e))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])),
    openActionHodgeTateData p d e act c up → ∀ (R : ℕ) (H0 H1 H0' H1' H : Subgroup (padicInertiaSubgroup p))
      (U U' : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e)))
      (T0 T0' : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (n1 n1' : ℕ) (c1 c1' : ℝ),
    isSenOperatorOnSeries p d e act c up H0 H1 U T0 n1 c1 → isSenOperatorOnSeries p d e act c up H0' H1' U' T0' n1' c1' →
    IsOpen (H : Set (padicInertiaSubgroup p)) → (∀ σ ∈ H, U σ = U' σ) → T0 = T0'

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup
