import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.IdealsAndModules

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules MvPowerSeries Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def psh {h h' : ℕ} (M : Fin h → Fin h' → ℤ_[p]) (f : padicIntMvPowerSeries p h) : padicIntMvPowerSeries p h' :=
  MvPowerSeries.subst (fun i : Fin h => th p (M i) - 1) f
def twistedSubstitutionCp {h h' : ℕ} (σ0 : padicAbsGaloisGroup p) (M : Fin h → Fin h' → ℤ_[p]) (f : padicComplexPowerSeries p h) : padicComplexPowerSeries p h' :=
  MvPowerSeries.subst (fun i : Fin h => MvPowerSeries.map (rankOneBaseCp p).ι (th p (M i) - 1))
    (MvPowerSeries.map (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ0) f)
def vM {h h' : ℕ} (M : Fin h → Fin h' → ℤ_[p]) (a : padicRationalSpace p h) : padicRationalSpace p h' :=
  fun k => ∑ i, a i * ((M i k : ℤ_[p]) : ℚ_[p])
def IsConjugationBy (σ0 : padicAbsGaloisGroup p) (κ : padicInertiaSubgroup p ≃* padicInertiaSubgroup p) : Prop :=
  ∀ τ : padicInertiaSubgroup p, ((κ τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) = σ0 * (τ : padicAbsGaloisGroup p) * σ0⁻¹
def IntertwinesAlong₂ {h h' : ℕ} (act : OpenInertiaAction p h) (act' : OpenInertiaAction p h') (κ : padicInertiaSubgroup p ≃* padicInertiaSubgroup p)
    (M : Fin h → Fin h' → ℤ_[p]) (H : Subgroup (padicInertiaSubgroup p)) : Prop :=
  IsOpen (H : Set (padicInertiaSubgroup p)) ∧ ∀ τ ∈ H, τ ∈ act.G ∧ κ τ ∈ act'.G ∧
    ∀ a : padicRationalSpace p h, act' (κ τ) (vM p M a) = vM p M (act τ a)

def ConjugationExists : Prop := ∀ σ0 : padicAbsGaloisGroup p, ∃ κ : padicInertiaSubgroup p ≃* padicInertiaSubgroup p, IsConjugationBy p σ0 κ

def DerivationBaseChangeCompat : Prop := 3 ≤ p → ∀ (d e d' e' : ℕ) (act : OpenInertiaAction p (d + 1 + e)) (act' : OpenInertiaAction p (d' + 1 + e'))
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

def SenCommutesTwistedEquivariantMap : Prop := 3 ≤ p → ∀ (d e d' e' : ℕ) (act : OpenInertiaAction p (d + 1 + e)) (act' : OpenInertiaAction p (d' + 1 + e'))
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

def DeterminantStatement : Prop := 3 ≤ p → ∀ (d e : ℕ) (act : OpenInertiaAction p (d + 1 + e))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])),
    openActionHodgeTateData p d e act c up → ∀ (R : ℕ) (H0 H1 H0' H1' : Subgroup (padicInertiaSubgroup p))
      (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e)))
      (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e)))
      (T1 : Matrix (Fin 1) (Fin 1) (padicComplexPowerSeries p (d + 1 + e))) (n1 n1' : ℕ) (c1 c1' : ℝ),
    isSenOperatorOnSeries p d e act c up H0 H1 U T0 n1 c1 →
    isSenOperatorOnSeries p d e act c up H0' H1' (fun σ => Matrix.of fun _ _ : Fin 1 => (U σ).det) T1 n1' c1' →
    T1 0 0 = T0.trace
end
end AbsoluteGrothendieck.SenSplittingMarkedGroup
