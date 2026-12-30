import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.EigenRelationStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.Statement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo MvPowerSeries Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ringDerivativeEqLogDerivationAtEveryPrime : Prop :=
  ∀ (hp2 : 2 ≤ p) {h : ℕ} (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]),
    isSemilinearModuleData p H a (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) →
    ∀ (k : ℕ) (Θ : Fin 1 × (Fin h →₀ ℕ) → Fin 1 × (Fin h →₀ ℕ) → ℂ_[p]),
      isNullColMatrix Θ →
      isSenDerivMatrix p H (rescaledActionMatrixAtEveryPrime p hp2 a (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) k) Θ →
    ∀ (Hz : Subgroup (padicInertiaSubgroup p)) (W : padicInertiaSubgroup p → Fin h → Fin h → ℂ_[p]) (P : Matrix (Fin h) (Fin h) ℂ_[p]),
      IsOpen (Hz : Set (padicInertiaSubgroup p)) → Hz ≤ H → (∀ σ ∈ Hz, ∀ i j, W σ i j = (rankOneBaseCp p).ι (a σ j i)) →
      isSenDerivMatrix p Hz W P →
    ∀ f : Fin 1 × (Fin h →₀ ℕ) → ℂ_[p], tendstoZeroCofinite p f →
      sequenceToTateSeries (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) (infiniteMatrixMulVec p Θ f) 0 =
        logDerivation p P (sequenceToTateSeries (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) f 0)

def senOperatorLeibnizAtEveryPrime : Prop :=
  ∀ (hp2 : 2 ≤ p) {h R : ℕ} (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)), isSemilinearModuleData p H a U →
    ∀ (k : ℕ) (Θ : Fin 1 × (Fin h →₀ ℕ) → Fin 1 × (Fin h →₀ ℕ) → ℂ_[p]),
      isNullColMatrix Θ →
      isSenDerivMatrix p H (rescaledActionMatrixAtEveryPrime p hp2 a (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) k) Θ →
    ∀ (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p]),
      isNullColMatrix Th → isSenDerivMatrix p H (rescaledActionMatrixAtEveryPrime p hp2 a U k) Th →
    ∀ (f : Fin 1 × (Fin h →₀ ℕ) → ℂ_[p]) (u w : Fin R × (Fin h →₀ ℕ) → ℂ_[p]),
      tendstoZeroCofinite p f → tendstoZeroCofinite p u → tendstoZeroCofinite p w →
      sequenceToTateSeries (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) w =
        (fun i => sequenceToTateSeries (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) f 0 * sequenceToTateSeries (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) u i) →
      sequenceToTateSeries (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) (infiniteMatrixMulVec p Th w) = fun i =>
        sequenceToTateSeries (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) (infiniteMatrixMulVec p Θ f) 0 * sequenceToTateSeries (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) u i +
          sequenceToTateSeries (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) f 0 * sequenceToTateSeries (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) (infiniteMatrixMulVec p Th u) i

def eigenvectorRelationOfLeibnizAtEveryPrime : Prop :=
  ∀ (hp2 : 2 ≤ p) {h R : ℕ} (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)), isSemilinearModuleData p H a U →
    ∀ (k : ℕ) (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p]),
      isNullColMatrix Th → isSenDerivMatrix p H (rescaledActionMatrixAtEveryPrime p hp2 a U k) Th →
    ∀ P : Matrix (Fin h) (Fin h) ℂ_[p],
      (∀ (f : Fin 1 × (Fin h →₀ ℕ) → ℂ_[p]) (u w : Fin R × (Fin h →₀ ℕ) → ℂ_[p]),
        tendstoZeroCofinite p f → tendstoZeroCofinite p u → tendstoZeroCofinite p w →
        sequenceToTateSeries (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) w =
          (fun i => sequenceToTateSeries (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) f 0 * sequenceToTateSeries (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) u i) →
        sequenceToTateSeries (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) (infiniteMatrixMulVec p Th w) = fun i =>
          logDerivation p P (sequenceToTateSeries (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) f 0) * sequenceToTateSeries (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) u i +
            sequenceToTateSeries (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) f 0 * sequenceToTateSeries (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) (infiniteMatrixMulVec p Th u) i) →
    ∀ v : Fin R → padicIntMvPowerSeries p h,
      (∀ σ ∈ H, U σ *ᵥ (fun j => galoisSubst p a σ (v j)) = fun i => inertiaCyclotomicCharVal p σ • v i) →
      (1 - senMatrixSeries p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th) *ᵥ (fun i => seriesToPadicComplex p (v i)) =
        fun i => logDerivation p P (seriesToPadicComplex p (v i))

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
