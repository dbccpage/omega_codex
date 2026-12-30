import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.TateAlgebraIsomorphism

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo MvPowerSeries Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def foxMatrixAtZero : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (g : ℕ) (gen : Fin g × Fin 2 → V)
    (ρ : H0 →* MulAut V) (e : Multiplicative ℤ_[p] →* V) (_hp2 : p ≠ 2),
    oneCuspSurfaceHypotheses p H0 V g gen ρ e →
    ∀ (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin (g * 2)) (Fin (g * 2)) ℤ_[p])
      (U : padicInertiaSubgroup p → Matrix (Fin (g * 2)) (Fin (g * 2)) (padicIntMvPowerSeries p (g * 2))),
      basisFoxMatrixData p H0 gen ρ H a U →
    ∀ σ ∈ H, ∀ i j, evalPadicIntSeries p 0 (U σ i j) = (rankOneBaseCp p).ι (a σ j i)

def ringDerivativeEqLogDerivation : Prop :=
  ∀ (hp2 : p ≠ 2) {h : ℕ} (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]),
    isSemilinearModuleData p H a (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) →
    ∀ (k : ℕ) (Θ : Fin 1 × (Fin h →₀ ℕ) → Fin 1 × (Fin h →₀ ℕ) → ℂ_[p]),
      isNullColMatrix Θ →
      isSenDerivMatrix p H (rescaledActionMatrix p hp2 a (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) k) Θ →
    ∀ (Hz : Subgroup (padicInertiaSubgroup p)) (W : padicInertiaSubgroup p → Fin h → Fin h → ℂ_[p]) (P : Matrix (Fin h) (Fin h) ℂ_[p]),
      IsOpen (Hz : Set (padicInertiaSubgroup p)) → Hz ≤ H → (∀ σ ∈ Hz, ∀ i j, W σ i j = (rankOneBaseCp p).ι (a σ j i)) →
      isSenDerivMatrix p Hz W P →
    ∀ f : Fin 1 × (Fin h →₀ ℕ) → ℂ_[p], tendstoZeroCofinite p f →
      sequenceToTateSeries (sharpRootEpsilonSubOne p hp2 k) (infiniteMatrixMulVec p Θ f) 0 =
        logDerivation p P (sequenceToTateSeries (sharpRootEpsilonSubOne p hp2 k) f 0)

def senOperatorLeibniz : Prop :=
  ∀ (hp2 : p ≠ 2) {h R : ℕ} (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)), isSemilinearModuleData p H a U →
    ∀ (k : ℕ) (Θ : Fin 1 × (Fin h →₀ ℕ) → Fin 1 × (Fin h →₀ ℕ) → ℂ_[p]),
      isNullColMatrix Θ →
      isSenDerivMatrix p H (rescaledActionMatrix p hp2 a (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) k) Θ →
    ∀ (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p]),
      isNullColMatrix Th → isSenDerivMatrix p H (rescaledActionMatrix p hp2 a U k) Th →
    ∀ (f : Fin 1 × (Fin h →₀ ℕ) → ℂ_[p]) (u w : Fin R × (Fin h →₀ ℕ) → ℂ_[p]),
      tendstoZeroCofinite p f → tendstoZeroCofinite p u → tendstoZeroCofinite p w →
      sequenceToTateSeries (sharpRootEpsilonSubOne p hp2 k) w =
        (fun i => sequenceToTateSeries (sharpRootEpsilonSubOne p hp2 k) f 0 * sequenceToTateSeries (sharpRootEpsilonSubOne p hp2 k) u i) →
      sequenceToTateSeries (sharpRootEpsilonSubOne p hp2 k) (infiniteMatrixMulVec p Th w) = fun i =>
        sequenceToTateSeries (sharpRootEpsilonSubOne p hp2 k) (infiniteMatrixMulVec p Θ f) 0 * sequenceToTateSeries (sharpRootEpsilonSubOne p hp2 k) u i +
          sequenceToTateSeries (sharpRootEpsilonSubOne p hp2 k) f 0 * sequenceToTateSeries (sharpRootEpsilonSubOne p hp2 k) (infiniteMatrixMulVec p Th u) i

def eigenvectorRelationOfLeibniz : Prop :=
  ∀ (hp2 : p ≠ 2) {h R : ℕ} (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)), isSemilinearModuleData p H a U →
    ∀ (k : ℕ) (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p]),
      isNullColMatrix Th → isSenDerivMatrix p H (rescaledActionMatrix p hp2 a U k) Th →
    ∀ P : Matrix (Fin h) (Fin h) ℂ_[p],
      (∀ (f : Fin 1 × (Fin h →₀ ℕ) → ℂ_[p]) (u w : Fin R × (Fin h →₀ ℕ) → ℂ_[p]),
        tendstoZeroCofinite p f → tendstoZeroCofinite p u → tendstoZeroCofinite p w →
        sequenceToTateSeries (sharpRootEpsilonSubOne p hp2 k) w =
          (fun i => sequenceToTateSeries (sharpRootEpsilonSubOne p hp2 k) f 0 * sequenceToTateSeries (sharpRootEpsilonSubOne p hp2 k) u i) →
        sequenceToTateSeries (sharpRootEpsilonSubOne p hp2 k) (infiniteMatrixMulVec p Th w) = fun i =>
          logDerivation p P (sequenceToTateSeries (sharpRootEpsilonSubOne p hp2 k) f 0) * sequenceToTateSeries (sharpRootEpsilonSubOne p hp2 k) u i +
            sequenceToTateSeries (sharpRootEpsilonSubOne p hp2 k) f 0 * sequenceToTateSeries (sharpRootEpsilonSubOne p hp2 k) (infiniteMatrixMulVec p Th u) i) →
    ∀ v : Fin R → padicIntMvPowerSeries p h,
      (∀ σ ∈ H, U σ *ᵥ (fun j => galoisSubst p a σ (v j)) = fun i => inertiaCyclotomicCharVal p σ • v i) →
      (1 - senMatrixSeries p (sharpRootEpsilonSubOne p hp2 k) Th) *ᵥ (fun i => seriesToPadicComplex p (v i)) =
        fun i => logDerivation p P (seriesToPadicComplex p (v i))

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
