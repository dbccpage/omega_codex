import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenBaseChangeStatements

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules MvPowerSeries Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def DerivationBaseChangeCompatAtEveryPrime : Prop := 2 ≤ p → ∀ (d e d' e' : ℕ) (act : OpenInertiaAction p (d + 1 + e)) (act' : OpenInertiaAction p (d' + 1 + e'))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (c' : Fin (d' + 1) → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p]))
    (up' : Fin e' → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])),
    openActionHodgeTateData p d e act c up → openActionHodgeTateData p d' e' act' c' up' →
    ∀ (σ0 : padicAbsGaloisGroup p) (κ : padicInertiaSubgroup p ≃* padicInertiaSubgroup p) (M : Fin (d + 1 + e) → Fin (d' + 1 + e') → ℤ_[p])
      (H : Subgroup (padicInertiaSubgroup p)), IsConjugationBy p σ0 κ → IntertwinesAlong₂ p act act' κ M H →
    ∀ (th0 : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (u : Fin e → padicComplexPowerSeries p (d + 1 + e))
      (th' : Fin (d' + 1) → padicComplexPowerSeries p (d' + 1 + e')) (u' : Fin e' → padicComplexPowerSeries p (d' + 1 + e')),
      isLogHodgeTateDecomposition p d e c up th0 u → isLogHodgeTateDecomposition p d' e' c' up' th' u' → ∀ f : padicComplexPowerSeries p (d + 1 + e),
        twistedSubstitutionCp p σ0 M (senDerivation₂ p d e c th0 f) = senDerivation₂ p d' e' c' th' (twistedSubstitutionCp p σ0 M f)

def SenCommutesTwistedEquivariantMapAtEveryPrime : Prop := 2 ≤ p → ∀ (d e d' e' : ℕ) (act : OpenInertiaAction p (d + 1 + e)) (act' : OpenInertiaAction p (d' + 1 + e'))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (c' : Fin (d' + 1) → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p]))
    (up' : Fin e' → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])),
    openActionHodgeTateData p d e act c up → openActionHodgeTateData p d' e' act' c' up' →
    ∀ (σ0 : padicAbsGaloisGroup p) (κ : padicInertiaSubgroup p ≃* padicInertiaSubgroup p) (M : Fin (d + 1 + e) → Fin (d' + 1 + e') → ℤ_[p])
      (H : Subgroup (padicInertiaSubgroup p)), IsConjugationBy p σ0 κ → IntertwinesAlong₂ p act act' κ M H →
    ∀ (R R' : ℕ) (H0 H1 H0' H1' : Subgroup (padicInertiaSubgroup p))
      (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e)))
      (U' : padicInertiaSubgroup p → Matrix (Fin R') (Fin R') (padicIntMvPowerSeries p (d' + 1 + e')))
      (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e)))
      (T0' : Matrix (Fin R') (Fin R') (padicComplexPowerSeries p (d' + 1 + e'))) (n1 n1' : ℕ) (c1 c1' : ℝ),
    isSenOperatorOnSeries p d e act c up H0 H1 U T0 n1 c1 → isSenOperatorOnSeries p d' e' act' c' up' H0' H1' U' T0' n1' c1' →
    ∀ (n : ℕ) (Φ : Matrix (Fin R') (Fin R) (padicComplexPowerSeries p (d' + 1 + e'))),
      (∀ i j, Φ i j ∈ tateAlgebraEqualRadius ℂ_[p] (d' + 1 + e') (torsionPointRadius p n)) →
      (∀ τ ∈ H, Φ * ((U τ).map (psh p M)).map (MvPowerSeries.map (rankOneBaseCp p).ι) =
        cocycleOverPadicComplex p U' (κ τ) * Φ.map (semilinearSeriesAction₂ p act' (κ τ))) →
      ∀ (th' : Fin (d' + 1) → padicComplexPowerSeries p (d' + 1 + e')) (u' : Fin e' → padicComplexPowerSeries p (d' + 1 + e')),
        isLogHodgeTateDecomposition p d' e' c' up' th' u' →
        Φ.map (senDerivation₂ p d' e' c' th') + T0' * Φ = Φ * T0.map (twistedSubstitutionCp p σ0 M)

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup
