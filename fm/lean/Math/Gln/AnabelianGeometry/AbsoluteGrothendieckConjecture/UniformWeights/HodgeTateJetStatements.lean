import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CappingStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Defs

namespace AbsoluteGrothendieck.UniformWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top
  AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def IsDerivationWithoutConstantTerm {R n : ℕ} (Θ : W0 R n → W0 R n → ℂ_[p]) : Prop :=
  (∀ x y : W0 R n → ℂ_[p], infiniteMatrixMulVec p Θ (truncMul x y) = truncMul (infiniteMatrixMulVec p Θ x) y + truncMul x (infiniteMatrixMulVec p Θ y)) ∧
    ∀ y : W0 R n → ℂ_[p], infiniteMatrixMulVec p Θ y emptyWord = 0
def SSm {R n : ℕ} (T : (W0 R n → ℂ_[p]) → W0 R n → ℂ_[p]) (j : ℕ) : Prop :=
  ∃ (m : ℕ) (e : Fin m → W0 R n → ℂ_[p]) (k : Fin m → ℤ),
    (∀ (l : Fin m) (w : W0 R n), w.1.length < j → T (e l) w = (k l : ℂ_[p]) * e l w) ∧
    ∀ v : W0 R n → ℂ_[p], ∃ t : Fin m → ℂ_[p], ∀ w : W0 R n, w.1.length < j → v w = ∑ l : Fin m, t l * e l w
def ContinuousKilledByDifferences {V : Type} [Group V] [TopologicalSpace V] (j : ℕ) : Set (V → ℂ_[p]) :=
  {φ | Continuous φ ∧ ∀ l : List V, l.length = j → ∀ y : V, dif l (fun z : V => φ (z * y)) = 0}
def SpT {H : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V] (ρ : H →* MulAut V) (f f' : H → V)
    (j : ℕ) : Prop :=
  ∃ H1 : Subgroup (padicInertiaSubgroup p), IsOpen (H1 : Set (padicInertiaSubgroup p)) ∧ H1 ≤ H ∧ ∀ φ ∈ ContinuousKilledByDifferences p (V := V) j,
    φ ∈ Submodule.span ℂ_[p] {ψ : V → ℂ_[p] | ψ ∈ ContinuousKilledByDifferences p (V := V) j ∧ ∃ k : ℤ, ∀ σ : H, (σ : padicInertiaSubgroup p) ∈ H1 →
      ∀ v : V, ψ (f σ * ρ σ v * (f' σ)⁻¹) = cyclotomicCharPow p σ k * ((σ : padicInertiaSubgroup p) • ψ v)}

def DiagonalizableOfWeightOneEigenvector : Prop := ∀ (R n d : ℕ) (Θ : W0 R n → W0 R n → ℂ_[p]) (ℓ ξ : W0 R n → ℂ_[p]), IsDerivationWithoutConstantTerm p Θ →
    SSm p (infiniteMatrixMulVec p Θ) (n + 1) → ℓ emptyWord = 0 → 1 ≤ d → (∀ w : W0 R n, w.1.length < d → ξ w = 0) →
    (∃ w : W0 R n, w.1.length = d ∧ ξ w ≠ 0) → infiniteMatrixMulVec p Θ ξ + truncMul ℓ ξ - truncMul ξ ℓ = ξ →
    SSm p (fun y : W0 R n → ℂ_[p] => infiniteMatrixMulVec p Θ y + truncMul ℓ y - truncMul y ℓ) (n + 1 - d)
def DiagonalizableSubRightMul : Prop := ∀ (R n : ℕ) (Θ : W0 R n → W0 R n → ℂ_[p]) (ℓ : W0 R n → ℂ_[p]), 2 ≤ R → IsDerivationWithoutConstantTerm p Θ →
    SSm p (infiniteMatrixMulVec p Θ) (n + 1) → ℓ emptyWord = 0 →
    SSm p (fun y : W0 R n → ℂ_[p] => infiniteMatrixMulVec p Θ y + truncMul ℓ y - truncMul y ℓ) (n + 1) →
    SSm p (fun y : W0 R n → ℂ_[p] => infiniteMatrixMulVec p Θ y - truncMul y ℓ) n
def Lnk_Cut : Prop := ∀ (H : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V]
    [TotallyDisconnectedSpace V] (ρ : H →* MulAut V) (R : ℕ)
    (b : Fin R → (⊤ : Subgroup V)) (μ : V → List (Fin R) → ℤ_[p]), IsFreeProPContinuousAction p H V ρ b → IsMagnusSeries₂ p b μ →
    ∀ (n j : ℕ) (f f' : H → V) (Θ : W0 R n → W0 R n → ℂ_[p]), Coc p ρ f → Coc p ρ f' → Der p ρ μ n f f' Θ →
      j ≤ n + 1 → (SSm p (infiniteMatrixMulVec p Θ) j ↔ SpT p ρ f f' j)
def Log_Cut : Prop := ∀ (H : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V]
    [TotallyDisconnectedSpace V] (ρ : H →* MulAut V) (R : ℕ)
    (b : Fin R → (⊤ : Subgroup V)) (μ : V → List (Fin R) → ℤ_[p]), IsFreeProPContinuousAction p H V ρ b → IsMagnusSeries₂ p b μ →
    ∀ (f : H → V) (z : V), z ≠ 1 → TwistActsByCharacterPower p ρ f z → ∃ d : ℕ, 1 ≤ d ∧ ∀ (n : ℕ) (Θ : W0 R n → W0 R n → ℂ_[p]), d ≤ n →
      Der p ρ μ n f f Θ → ∃ ξ : W0 R n → ℂ_[p], (∀ w : W0 R n, w.1.length < d → ξ w = 0) ∧
        (∃ w : W0 R n, w.1.length = d ∧ ξ w ≠ 0) ∧ infiniteMatrixMulVec p Θ ξ = ξ

def HodgeTateJetsOfTwist : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ ρ' : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F) (f : H0 → F) (y : F), MarkedGaloisHypotheses p H0 F ρ α β x → Continuous f →
    (∀ σ τ : H0, f (σ * τ) = f σ * ρ σ (f τ)) → (∀ (σ : H0) (z : F), ρ' σ z = f σ * ρ σ z * (f σ)⁻¹) → y ≠ 1 →
    AtCusp p ρ' y → AugmentationJetsHodgeTate p ρ → AugmentationJetsHodgeTate p ρ'
def HodgeTateJetsOfTwistOfParts : Prop := DiagonalizableOfWeightOneEigenvector p → DiagonalizableSubRightMul p → Lnk_Cut p → Log_Cut p → HodgeTateJetsOfTwist p
def HodgeTateJetsPassToClosedSubgroups : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (D : Subgroup F) (ρ1 : H0 →* MulAut D), IsOpen (H0 : Set (padicInertiaSubgroup p)) → ProP p F → IsFreeProP p (⊤ : Subgroup F) →
    isJointlyContinuousAction p H0 F ρ → IsClosed (D : Set F) → IsFreeProP p (⊤ : Subgroup D) →
    (∀ (σ : H0) (v : D), ((ρ1 σ v : D) : F) = ρ σ v) → AugmentationJetsHodgeTate p ρ → AugmentationJetsHodgeTate p ρ1
def AllMarkedFromHodgeTateJets : Prop := HodgeTateJetsOfTwist p → HodgeTateJetsPassToClosedSubgroups p → HodgeTateJetsPassToOpenSubgroups p → CappingOfWeightCondition p → AllMarkedOfWeightCondition p

end
end AbsoluteGrothendieck.UniformWeights
