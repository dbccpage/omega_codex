import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.TwistedJetStatement

namespace AbsoluteGrothendieck.W71
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ThetaOnTwistedJetsAtEveryPrime : Prop := 2 ≤ p → ∀ (d e : ℕ) act c up, openActionHodgeTateData p d e act c up → ∀ (H : Subgroup (padicInertiaSubgroup p))
    (y : padicInertiaSubgroup p → Fin (d + 1 + e) → ℤ_[p]) (a : Fin (d + 1) → ℂ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, ∀ j, c j (toV p (y σ)) = chi p (σ : padicAbsGaloisGroup p) * (σ : padicAbsGaloisGroup p) • a j - a j) →
    ∀ t u, isLogHodgeTateDecomposition p d e c up t u → ∃ a0 : Fin e → ℂ_[p], ∀ (R : ℕ) U T, Bare p d e R act c up U T →
      ∀ (H' : Subgroup (padicInertiaSubgroup p)) (v : Fin R → padicComplexPowerSeries p (d + 1 + e)) (w : ℤ) (k : ℕ),
      IsOpen (H' : Set (padicInertiaSubgroup p)) →
      (∀ σ ∈ H', ∀ r I, multiIndexTotalDegree I ≤ k → MvPowerSeries.coeff I (semilinearVectorAction₂ p act U σ v r) =
        chi p (σ : padicAbsGaloisGroup p) ^ w * MvPowerSeries.coeff I (MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (y σ)) * v r)) →
      ∀ r I, multiIndexTotalDegree I ≤ k → MvPowerSeries.coeff I (senDerivation₂ p d e c t (v r) + T.mulVec v r) =
        MvPowerSeries.coeff I ((MvPowerSeries.C (w : ℂ_[p]) + ∑ j, MvPowerSeries.C (a j) * t j +
          ∑ l, MvPowerSeries.C (a0 l) * u l) * v r)

end

end AbsoluteGrothendieck.W71
