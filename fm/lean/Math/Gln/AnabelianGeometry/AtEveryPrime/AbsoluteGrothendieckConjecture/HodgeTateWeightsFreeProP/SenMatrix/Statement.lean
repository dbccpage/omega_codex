import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.Theorems

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.B
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator MvPowerSeries Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

abbrev cpTiltDataAtEveryPrime (hp2 : 2 ≤ p) : CyclotomicTiltData p (AbsoluteGrothendieck.SenDataFromTilt.T1.TiltField p) :=
  AbsoluteGrothendieck.SenDataFromTilt.Top.padicComplexTiltDataAtEveryPrime p hp2

def epsilonSubOneAtEveryPrime (hp2 : 2 ≤ p) : AbsoluteGrothendieck.SenDataFromTilt.T1.TiltField p := (cpTiltDataAtEveryPrime p hp2).eps 0 - 1

def sharpRootEpsilonSubOneAtEveryPrime (hp2 : 2 ≤ p) (n : ℕ) : ℂ_[p] := sharpRadiusElement p (cpTiltDataAtEveryPrime p hp2) (epsilonSubOneAtEveryPrime p hp2) n

def rescaledActionMatrixAtEveryPrime (hp2 : 2 ≤ p) {h R : ℕ} (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (n : ℕ) :
    padicInertiaSubgroup p → Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p] :=
  untiltCocycleMatrix p (cpTiltDataAtEveryPrime p hp2) a U (epsilonSubOneAtEveryPrime p hp2) n

def existsBoundedActionDerivativeAtEveryPrime : Prop :=
  ∀ (hp3 : 2 ≤ p) {h R : ℕ} (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)), isSemilinearModuleData p H a U →
    (∀ n, ‖sharpRootEpsilonSubOneAtEveryPrime p (by omega) n‖ = torsionPointRadius p n) ∧
    ∃ C : ℝ, ∀ n : ℕ, ∃ Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p],
      isNullColMatrix Th ∧ matrixSupNorm Th ≤ (p : ℝ) ^ ((n : ℝ) + C) ∧
      isSenDerivMatrix p H (rescaledActionMatrixAtEveryPrime p (by omega) a U n) Th

def finiteRankSenDerivativeAtEveryPrime : Prop :=
  ∀ (_ : 2 ≤ p) (R : ℕ) (H : Subgroup (padicInertiaSubgroup p)) (V : padicInertiaSubgroup p → Fin R → Fin R → ℂ_[p])
    (Th : Fin R → Fin R → ℂ_[p]) (u : Fin R → Fin R → ℂ_[p]),
    IsOpen (H : Set (padicInertiaSubgroup p)) → LinearIndependent ℂ_[p] u →
    (∀ l, hasSenDerivAt p H V (u l) (infiniteMatrixMulVec p Th (u l))) →
    ∀ v w, hasSenDerivAt p H V v w → w = infiniteMatrixMulVec p Th v

def evalEquivariantAtTorsionAtEveryPrime : Prop :=
  ∀ (hp3 : 2 ≤ p) {h R : ℕ} (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (n : ℕ) (z : Fin h → ℂ_[p]),
    isSemilinearModuleData p H a U → isLevelTorsionPoint p n z →
    (∀ v : Fin R × (Fin h →₀ ℕ) → ℂ_[p], tendstoZeroCofinite p v →
      ∀ i, ‖evalRescaledVector p (sharpRootEpsilonSubOneAtEveryPrime p (by omega) n) z v i‖ ≤ vectorSupNorm p v) ∧
    ∀ σ ∈ H, isTrivialModPow p a n σ → ∀ v : Fin R × (Fin h →₀ ℕ) → ℂ_[p], tendstoZeroCofinite p v →
      evalRescaledVector p (sharpRootEpsilonSubOneAtEveryPrime p (by omega) n) z (semilinearMatrixAction p (rescaledActionMatrixAtEveryPrime p (by omega) a U n) σ v) =
        fun i => ∑ j, fibreMatrix p U z σ i j * σ • evalRescaledVector p (sharpRootEpsilonSubOneAtEveryPrime p (by omega) n) z v j

def senMatrixGaussNormBoundAtEveryPrime : Prop :=
  ∀ (hp3 : 2 ≤ p) {h R : ℕ} (n : ℕ) (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p]),
    isNullColMatrix Th → ∀ i j,
      senMatrixSeries p (sharpRootEpsilonSubOneAtEveryPrime p (by omega) n) Th i j ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p n) ∧
      polyradiusGaussNorm (fun _ => torsionPointRadius p n) (senMatrixSeries p (sharpRootEpsilonSubOneAtEveryPrime p (by omega) n) Th i j) ≤ matrixSupNorm Th

def senMatrixAtTorsionPointAtEveryPrime : Prop :=
  ∀ (hp3 : 2 ≤ p) {h R : ℕ} (H Hz : Subgroup (padicInertiaSubgroup p))
    (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (n : ℕ) (z : Fin h → ℂ_[p]) (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p]),
    isSemilinearModuleData p H a U → isLevelTorsionPoint p n z → IsOpen (Hz : Set (padicInertiaSubgroup p)) → Hz ≤ H →
    (∀ σ ∈ Hz, isTrivialModPow p a n σ) → isNullColMatrix Th →
    isSenDerivMatrix p H (rescaledActionMatrixAtEveryPrime p (by omega) a U n) Th →
    isSenDerivMatrix p Hz (fibreMatrix p U z) (senMatrixAt p (sharpRootEpsilonSubOneAtEveryPrime p (by omega) n) z Th) ∧
    ∀ v : Fin R × (Fin h →₀ ℕ) → ℂ_[p], tendstoZeroCofinite p v →
      evalRescaledVector p (sharpRootEpsilonSubOneAtEveryPrime p (by omega) n) z (infiniteMatrixMulVec p Th v) =
        infiniteMatrixMulVec p (senMatrixAt p (sharpRootEpsilonSubOneAtEveryPrime p (by omega) n) z Th) (evalRescaledVector p (sharpRootEpsilonSubOneAtEveryPrime p (by omega) n) z v)

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.B
