import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorBound.Statement

namespace AbsoluteGrothendieck.SenOperatorTraceBound
open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def WordMatrixIntegralCocycleAtEveryPrime : Prop := PolynomialFunctionStatement p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (R : ℕ)
    (b : Fin R → (⊤ : Subgroup F)) (μ : F → List (Fin R) → ℤ_[p]), IsFreeProPContinuousActionAtEveryPrime p H0 F ρ b → IsMagnusSeries₂ p b μ →
    ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [MulSemiringAction (padicInertiaSubgroup p) K]
      (ι : ℤ_[p] →+* K) (c : K), (∀ (σ : padicInertiaSubgroup p) (x : K), ‖σ • x‖ = ‖x‖) →
      (Continuous fun σ : padicInertiaSubgroup p => σ • c) → (∀ z, ‖ι z‖ ≤ ‖z‖) →
      (∀ (σ : padicInertiaSubgroup p) (z : ℤ_[p]), σ • ι z = ι z) → 0 < ‖c‖ → ‖c‖ < 1 →
      isIntegralContinuousCocycle p H0 (ScaledWordBasisMatrix p ι c ρ b μ)

def WordDerivativeNormBoundAtEveryPrime : Prop := WordMatrixIntegralCocycleAtEveryPrime p → PolynomialFunctionStatement p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (R : ℕ)
    (b : Fin R → (⊤ : Subgroup F)) (μ : F → List (Fin R) → ℤ_[p]), IsFreeProPContinuousActionAtEveryPrime p H0 F ρ b → IsMagnusSeries₂ p b μ →
    ∃ c0 : ℝ, ∀ n : ℕ, ∃ c : ℂ_[p], 0 < ‖c‖ ∧ ‖c‖ < 1 ∧ (p : ℝ)⁻¹ ≤ ‖c‖ ^ (p ^ n) ∧
      (∀ σ ∈ H0, isNullColMatrix (ScaledWordBasisMatrix p (rankOneBaseCp p).ι c ρ b μ σ)) ∧
      ∃ Th : List (Fin R) → List (Fin R) → ℂ_[p], isNullColMatrix Th ∧
        matrixSupNorm Th ≤ (p : ℝ) ^ ((n : ℝ) + c0) ∧ isSenDerivMatrix p H0 (ScaledWordBasisMatrix p (rankOneBaseCp p).ι c ρ b μ) Th

def BoundFromParts₂AtEveryPrime : Prop := PolynomialFunctionStatement p → MagnusExpansion p → DerivativeNaturalityBoundedMap p → WordMatrixIntegralCocycleAtEveryPrime p → WordDerivativeNormBoundAtEveryPrime p → AugmentationPowerInclusion p →
    CoordinatesContinuousSmallSpan p → BoundStatementAtEveryPrime p

def RelationStatementAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x →
    ∃ (R : ℕ) (b : Fin R → (⊤ : Subgroup F)), IsFreeProPContinuousActionAtEveryPrime p H0 F ρ b ∧ ∀ μ, IsMagnusSeries₂ p b μ →
      Nondeg p fun c => lg p (mu0 p μ 4 (x c) - truncOne)

def CuspPropertyAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (R : ℕ)
    (b : Fin R → (⊤ : Subgroup F)) (μ : F → List (Fin R) → ℤ_[p]), IsFreeProPContinuousActionAtEveryPrime p H0 F ρ b → IsMagnusSeries₂ p b μ →
    ∀ Θ, Der p ρ μ 4 (fun _ => 1) (fun _ => 1) Θ → ∀ (f : H0 → F) (z : F), Coc p ρ f → TwistActsByCharacterPower p ρ f z →
      Tr p ρ μ ⊤ f 1 → ∃ (ξ β : W0 R 4 → ℂ_[p]) (γ : Fin R → ℂ_[p]), Low p 1 ξ ∧ Low p 3 β ∧
        tt p Θ ξ - ξ = truncMul ξ β - truncMul β ξ ∧ (∀ i, ξ (s1 i) = lg p (mu0 p μ 4 z - truncOne) (s1 i)) ∧
        ∀ i j, ξ (s2 i j) = lg p (mu0 p μ 4 z - truncOne) (s2 i j) + ξ (s1 i) * γ j - γ i * ξ (s1 j)

def DerivationWithEigenvectorsAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x → OnlyWeightsZeroOne p ρ →
    ∀ c, AtCusp p ρ (x c) → ∀ (R : ℕ) (b : Fin R → (⊤ : Subgroup F))
      (μ : F → List (Fin R) → ℤ_[p]), IsFreeProPContinuousActionAtEveryPrime p H0 F ρ b → IsMagnusSeries₂ p b μ →
      ∀ Θ, Der p ρ μ 4 (fun _ => 1) (fun _ => 1) Θ → Str p Θ

def PrimitivityStatementAtEveryPrime : Prop := PolynomialFunctionStatement p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (R : ℕ)
    (b : Fin R → (⊤ : Subgroup F)) (μ : F → List (Fin R) → ℤ_[p]), IsFreeProPContinuousActionAtEveryPrime p H0 F ρ b → IsMagnusSeries₂ p b μ →
    ∀ Θ, Der p ρ μ 4 (fun _ => 1) (fun _ => 1) Θ → ∀ y, Prim p y → Prim p (tt p Θ y)

def CovectorEigenformAtEveryPrime : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (H H' : Subgroup (padicInertiaSubgroup p))
    (B : padicInertiaSubgroup p → Matrix I I ℤ_[p]) (Θ : I → I → ℂ_[p]) (s : I → ℂ_[p]) (k : ℤ), 2 ≤ p →
    IsOpen (H' : Set (padicInertiaSubgroup p)) → H' ≤ H → isSenDerivMatrix p H (repMatrixComplexPadic p B) Θ →
    (∀ σ ∈ H', ∀ j', ∑ j, s j * repMatrixComplexPadic p B σ j j' = cyclotomicCharPow p σ k * (σ • s j')) →
    ∀ j', ∑ j, s j * Θ j j' = (k : ℂ_[p]) * s j'

def InertiaSubgroupPropertyAtEveryPrime : Prop := PolynomialFunctionStatement p → CovectorEigenformAtEveryPrime p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (R : ℕ)
    (b : Fin R → (⊤ : Subgroup F)) (μ : F → List (Fin R) → ℤ_[p]), IsFreeProPContinuousActionAtEveryPrime p H0 F ρ b → IsMagnusSeries₂ p b μ →
    homSpannedByWeightsZeroOne p H0 F ρ → Spd p ρ {f | IsJetFunctional p ⊤ 3 f ∧ KillsWeightOneIdeal p ρ ⊤ f} →
    ∀ Θ, Der p ρ μ 4 (fun _ => 1) (fun _ => 1) Θ → Sym p Θ

def FinalStepAtEveryPrime : Prop := PolynomialFunctionStatement p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (R : ℕ)
    (b : Fin R → (⊤ : Subgroup F)) (μ : F → List (Fin R) → ℤ_[p]), IsFreeProPContinuousActionAtEveryPrime p H0 F ρ b → IsMagnusSeries₂ p b μ →
    ∀ Θ, Der p ρ μ 4 (fun _ => 1) (fun _ => 1) Θ → (∀ y, Low p 4 (SenFallingFactorialFour p Θ y)) →
      Spd p ρ {f | Continuous f ∧ f 1 = 0 ∧ ∀ l : List F, l.length = 4 → dif l f = 0}

end

end AbsoluteGrothendieck.SenOperatorTraceBound
