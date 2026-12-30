import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.JetStatements

namespace AbsoluteGrothendieck.W71
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def EulerEigenvalueOnFunctionJetsAtEveryPrime : Prop := 2 ≤ p → ∀ (d e : ℕ) act c up, openActionHodgeTateData p d e act c up →
    ∀ (H : Subgroup (padicInertiaSubgroup p)) (f : padicComplexPowerSeries p (d + 1 + e)) (w : ℤ) (k : ℕ), IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, ∀ I, multiIndexTotalDegree I ≤ k → MvPowerSeries.coeff I (semilinearSeriesAction₂ p act σ f) =
      chi p (σ : padicAbsGaloisGroup p) ^ w * MvPowerSeries.coeff I f) →
    ∀ t u, isLogHodgeTateDecomposition p d e c up t u → ∀ I, multiIndexTotalDegree I ≤ k →
      MvPowerSeries.coeff I (senDerivation₂ p d e c t f) = (w : ℂ_[p]) * MvPowerSeries.coeff I f

def EquivariantMapCommutesThetaAtEveryPrime : Prop := 2 ≤ p → ∀ (d e R : ℕ) act c up U T, Bare p d e R act c up U T →
    ∀ (H : Subgroup (padicInertiaSubgroup p)) (φ : Fin R → padicIntMvPowerSeries p (d + 1 + e)), IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, ∀ r, ∑ l, U σ l r * φ l = openActionSubst p act σ (φ r)) →
    ∀ t u, isLogHodgeTateDecomposition p d e c up t u → ∀ r, senDerivation₂ p d e c t (MvPowerSeries.map (GaussFieldAbelConverse.zc p) (φ r)) =
      ∑ l, T l r * MvPowerSeries.map (GaussFieldAbelConverse.zc p) (φ l)

end

end AbsoluteGrothendieck.W71
