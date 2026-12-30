import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.CocycleLemma
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.Theorems

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.B

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator MvPowerSeries Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def isSemilinearModuleData {h R : ℕ} (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) : Prop :=
  IsOpen (H : Set (padicInertiaSubgroup p)) ∧
  (∀ σ ∈ H, ∀ τ ∈ H, a (σ * τ) = a τ * a σ) ∧
  (∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H →
      ∀ i j, (p : ℤ_[p]) ^ k ∣ a σ i j - (1 : Matrix (Fin h) (Fin h) ℤ_[p]) i j) ∧
  (∀ σ ∈ H, ∀ τ ∈ H, U (σ * τ) = U σ * (U τ).map (galoisSubst p a σ)) ∧
  (∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H →
      ∀ i j, U σ i j - (1 : Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) i j ∈ padicSeriesMaximalIdeal p h ^ k)

abbrev cpTiltData (hp2 : p ≠ 2) : CyclotomicTiltData p (AbsoluteGrothendieck.SenDataFromTilt.T1.TiltField p) :=
  AbsoluteGrothendieck.SenDataFromTilt.Top.padicComplexTiltData p hp2

def epsilonSubOne (hp2 : p ≠ 2) : AbsoluteGrothendieck.SenDataFromTilt.T1.TiltField p := (cpTiltData p hp2).eps 0 - 1

def sharpRootEpsilonSubOne (hp2 : p ≠ 2) (n : ℕ) : ℂ_[p] := sharpRadiusElement p (cpTiltData p hp2) (epsilonSubOne p hp2) n

def rescaledActionMatrix (hp2 : p ≠ 2) {h R : ℕ} (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (n : ℕ) :
    padicInertiaSubgroup p → Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p] :=
  untiltCocycleMatrix p (cpTiltData p hp2) a U (epsilonSubOne p hp2) n

def evalRescaledVector {h R : ℕ} (c : ℂ_[p]) (z : Fin h → ℂ_[p]) (v : Fin R × (Fin h →₀ ℕ) → ℂ_[p]) :
    Fin R → ℂ_[p] :=
  fun i => ∑' M : Fin h →₀ ℕ, v (i, M) * ∏ k, (z k / c) ^ M k

def evalPadicIntSeries {h : ℕ} (z : Fin h → ℂ_[p]) (f : padicIntMvPowerSeries p h) : ℂ_[p] :=
  ∑' M : Fin h →₀ ℕ, (rankOneBaseCp p).ι (coeff M f) * ∏ k, z k ^ M k

def evalCpPowerSeries {h : ℕ} (z : Fin h → ℂ_[p]) (f : MvPowerSeries (Fin h) ℂ_[p]) : ℂ_[p] :=
  ∑' M : Fin h →₀ ℕ, coeff M f * ∏ k, z k ^ M k

def fibreMatrix {h R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (z : Fin h → ℂ_[p]) :
    padicInertiaSubgroup p → Fin R → Fin R → ℂ_[p] :=
  fun σ i j => evalPadicIntSeries p z (U σ i j)

def isLevelTorsionPoint {h : ℕ} (n : ℕ) (z : Fin h → ℂ_[p]) : Prop :=
  ∀ k, (1 + z k) ^ (p ^ n) = 1

def isTrivialModPow {h : ℕ} (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) (n : ℕ) (σ : padicInertiaSubgroup p) :
    Prop :=
  (p : ℤ_[p]) ^ n ∣ inertiaCyclotomicCharVal p σ - 1 ∧
    ∀ i j, (p : ℤ_[p]) ^ n ∣ a σ i j - (1 : Matrix (Fin h) (Fin h) ℤ_[p]) i j

def senMatrixSeries {h R : ℕ} (c : ℂ_[p]) (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p]) :
    Matrix (Fin R) (Fin R) (MvPowerSeries (Fin h) ℂ_[p]) :=
  fun i j => fun M => Th (i, M) (j, 0) * (c ^ M.degree)⁻¹

def senMatrixAt {h R : ℕ} (c : ℂ_[p]) (z : Fin h → ℂ_[p])
    (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p]) : Fin R → Fin R → ℂ_[p] :=
  fun i j => evalCpPowerSeries p z (senMatrixSeries p c Th i j)

def existsBoundedActionDerivative : Prop :=
  ∀ (hp3 : 3 ≤ p) {h R : ℕ} (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)), isSemilinearModuleData p H a U →
    (∀ n, ‖sharpRootEpsilonSubOne p (by omega) n‖ = torsionPointRadius p n) ∧
    ∃ C : ℝ, ∀ n : ℕ, ∃ Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p],
      isNullColMatrix Th ∧ matrixSupNorm Th ≤ (p : ℝ) ^ ((n : ℝ) + C) ∧
      isSenDerivMatrix p H (rescaledActionMatrix p (by omega) a U n) Th

def finiteRankSenDerivative : Prop :=
  ∀ (_ : 3 ≤ p) (R : ℕ) (H : Subgroup (padicInertiaSubgroup p)) (V : padicInertiaSubgroup p → Fin R → Fin R → ℂ_[p])
    (Th : Fin R → Fin R → ℂ_[p]) (u : Fin R → Fin R → ℂ_[p]),
    IsOpen (H : Set (padicInertiaSubgroup p)) → LinearIndependent ℂ_[p] u →
    (∀ l, hasSenDerivAt p H V (u l) (infiniteMatrixMulVec p Th (u l))) →
    ∀ v w, hasSenDerivAt p H V v w → w = infiniteMatrixMulVec p Th v

def evalEquivariantAtTorsion : Prop :=
  ∀ (hp3 : 3 ≤ p) {h R : ℕ} (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (n : ℕ) (z : Fin h → ℂ_[p]),
    isSemilinearModuleData p H a U → isLevelTorsionPoint p n z →
    (∀ v : Fin R × (Fin h →₀ ℕ) → ℂ_[p], tendstoZeroCofinite p v →
      ∀ i, ‖evalRescaledVector p (sharpRootEpsilonSubOne p (by omega) n) z v i‖ ≤ vectorSupNorm p v) ∧
    ∀ σ ∈ H, isTrivialModPow p a n σ → ∀ v : Fin R × (Fin h →₀ ℕ) → ℂ_[p], tendstoZeroCofinite p v →
      evalRescaledVector p (sharpRootEpsilonSubOne p (by omega) n) z (semilinearMatrixAction p (rescaledActionMatrix p (by omega) a U n) σ v) =
        fun i => ∑ j, fibreMatrix p U z σ i j * σ • evalRescaledVector p (sharpRootEpsilonSubOne p (by omega) n) z v j

def senMatrixGaussNormBound : Prop :=
  ∀ (hp3 : 3 ≤ p) {h R : ℕ} (n : ℕ) (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p]),
    isNullColMatrix Th → ∀ i j,
      senMatrixSeries p (sharpRootEpsilonSubOne p (by omega) n) Th i j ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p n) ∧
      polyradiusGaussNorm (fun _ => torsionPointRadius p n) (senMatrixSeries p (sharpRootEpsilonSubOne p (by omega) n) Th i j) ≤ matrixSupNorm Th

def senMatrixAtTorsionPoint : Prop :=
  ∀ (hp3 : 3 ≤ p) {h R : ℕ} (H Hz : Subgroup (padicInertiaSubgroup p))
    (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (n : ℕ) (z : Fin h → ℂ_[p]) (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p]),
    isSemilinearModuleData p H a U → isLevelTorsionPoint p n z → IsOpen (Hz : Set (padicInertiaSubgroup p)) → Hz ≤ H →
    (∀ σ ∈ Hz, isTrivialModPow p a n σ) → isNullColMatrix Th →
    isSenDerivMatrix p H (rescaledActionMatrix p (by omega) a U n) Th →
    isSenDerivMatrix p Hz (fibreMatrix p U z) (senMatrixAt p (sharpRootEpsilonSubOne p (by omega) n) z Th) ∧
    ∀ v : Fin R × (Fin h →₀ ℕ) → ℂ_[p], tendstoZeroCofinite p v →
      evalRescaledVector p (sharpRootEpsilonSubOne p (by omega) n) z (infiniteMatrixMulVec p Th v) =
        infiniteMatrixMulVec p (senMatrixAt p (sharpRootEpsilonSubOne p (by omega) n) z Th) (evalRescaledVector p (sharpRootEpsilonSubOne p (by omega) n) z v)

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.B
