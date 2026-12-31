import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.SenOperatorForm.DegreewiseSolution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.LogarithmAction

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  MvPowerSeries Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def multiplicativeInvariantDeriv {h : ℕ} (i : Fin h) (f : padicComplexPowerSeries p h) : padicComplexPowerSeries p h := (1 + X i) * pderiv (R := ℂ_[p]) i f

def logCoordDeriv {d e : ℕ} (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (k : Fin (d + 1 + e))
    (f : padicComplexPowerSeries p (d + 1 + e)) : padicComplexPowerSeries p (d + 1 + e) :=
  ∑ i, C (AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.linearFormMatrix c up i k) * multiplicativeInvariantDeriv p i f

def coordinateWeight (d e : ℕ) : Fin (d + 1 + e) → ℂ_[p] :=
  Fin.append (fun _ : Fin (d + 1) => (1 : ℂ_[p])) (fun _ : Fin e => 0)

def existsDifferentiableVectorCoeffwise : Prop :=
  ∀ (d e : ℕ) (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (H0 H1 : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → padicIntMvPowerSeries p (d + 1 + e))
    (T0 : padicComplexPowerSeries p (d + 1 + e)) (n1 : ℕ) (c' : ℝ) (w0 : ℤ),
    p ≠ 2 → abelRelationHypotheses p d e act c up H0 H1 U T0 n1 c' w0 →
    ∀ th uu, isLogHodgeTateDecomposition p d e c up th uu →
    ∃ (v : padicComplexPowerSeries p (d + 1 + e)) (Hv : Subgroup (padicInertiaSubgroup p)),
      IsOpen (Hv : Set (padicInertiaSubgroup p)) ∧ Hv ≤ H1 ∧ constantCoeff v ≠ 0 ∧
      (∀ σ ∈ Hv, inertiaCyclotomicCharVal p σ = 1 → seriesPadicIntToCp p (U σ) * inertiaPowerSeriesAction p act σ v = v) ∧
      ∀ I, Tendsto (fun σ => ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
          (coeff I (seriesPadicIntToCp p (U σ) * inertiaPowerSeriesAction p act σ v) - coeff I v))
        (𝓝[{σ | σ ∈ Hv ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1) (𝓝 (coeff I (senDerivation₂ p d e c th v + T0 * v)))

def derivEqEulerOfFixedSeries : Prop :=
  ∀ (d e : ℕ) (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (uu : Fin e → padicComplexPowerSeries p (d + 1 + e)),
    p ≠ 2 → isHodgeTateDatum p d e act c up → isLogHodgeTateDecomposition p d e c up th uu →
    ∀ (Hc : Subgroup (padicInertiaSubgroup p)) (f g : padicComplexPowerSeries p (d + 1 + e)), IsOpen (Hc : Set (padicInertiaSubgroup p)) →
      (∀ σ ∈ Hc, inertiaCyclotomicCharVal p σ = 1 → inertiaPowerSeriesAction p act σ f = f) →
      (∀ I, Tendsto (fun σ => ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
          (coeff I (inertiaPowerSeriesAction p act σ f) - coeff I f))
        (𝓝[{σ | σ ∈ Hc ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1) (𝓝 (coeff I g))) →
      g = senDerivation₂ p d e c th f

def frobeniusLogDerivFormula : Prop :=
  ∀ (h : ℕ) (c ν : padicIntMvPowerSeries p h), p ≠ 2 → IsUnit c → isFrobeniusLog p c ν → ∀ i : Fin h,
    pderiv (R := ℤ_[p]) i ν * c * mulPPullback p ℤ_[p] c =
      pderiv (R := ℤ_[p]) i c * mulPPullback p ℤ_[p] c -
        (1 + X i) ^ (p - 1) * mulPPullback p ℤ_[p] (pderiv (R := ℤ_[p]) i c) * c

def logCoordDerivCommutation : Prop :=
  ∀ (d e : ℕ) (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (uu : Fin e → padicComplexPowerSeries p (d + 1 + e)),
    isHodgeTateDatum p d e act c up → isLogHodgeTateDecomposition p d e c up th uu → ∀ k f,
      (∀ σ : padicInertiaSubgroup p, logCoordDeriv p c up k (inertiaPowerSeriesAction p act σ f) =
        C (AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.cyclotomicEigenvalue d e σ k) * inertiaPowerSeriesAction p act σ (logCoordDeriv p c up k f)) ∧
      logCoordDeriv p c up k (senDerivation₂ p d e c th f) =
        senDerivation₂ p d e c th (logCoordDeriv p c up k f) + C (coordinateWeight p d e k) * logCoordDeriv p c up k f ∧
      logCoordDeriv p c up k (mulPPullbackCp p f) = C (p : ℂ_[p]) * mulPPullbackCp p (logCoordDeriv p c up k f)

def constOfLogCoordDerivZero : Prop :=
  ∀ (d e : ℕ) (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (f : padicComplexPowerSeries p (d + 1 + e)),
    isHodgeTateDatum p d e act c up → (∀ k, logCoordDeriv p c up k f = 0) → f = C (constantCoeff f)

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
