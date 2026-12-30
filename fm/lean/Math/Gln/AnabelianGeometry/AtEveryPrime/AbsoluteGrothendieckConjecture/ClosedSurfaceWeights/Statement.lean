import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.Statement

namespace AbsoluteGrothendieck.ProcyclicUniformWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def U0coreAtEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ →
    ∀ (Ph : Type) [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
      [T2Space Ph] [TotallyDisconnectedSpace Ph] (g : ℕ) (gen : Fin g × Fin 2 → Ph)
      (pr : Ph →* F) (ρt : H0 →* MulAut Ph) (e : Multiplicative ℤ_[p] →* Ph),
      IsSpecialLift p ρ Ph g gen pr ρt e → NoStableMaximalProcyclicClass p ρ →
    (∀ d ∈ GaloisEigenclassElements p ρ, d = 1) ∧ ∃ s : ℤ → ℕ, {k | s k ≠ 0}.Finite ∧ (∀ k, s k = s (1 - k)) ∧
      ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → ∀ Th, ThSpec p ρ N Th → ∀ k : ℤ,
        mult p N Th k = N.index * s k + (if k = 0 then 1 else 0) + (if k = 1 then 1 else 0)

def UniformWeightsOfFinitenessAtEveryPrime : Prop := OrthogonalProcyclicFiniteness p → U0coreAtEveryPrime p

def UniformNonzeroWeightsAtEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ →
    ∀ V N : Subgroup F, IsOpen (V : Set F) → IsOpen (N : Set F) → N ≤ V → (∀ d ∈ GaloisEigenclassElements p ρ, d ∈ V → d ∈ N) →
      ∀ ThV ThN, ThSpec p ρ V ThV → ThSpec p ρ N ThN → ∀ k : ℤ, k ≠ 0 →
        mult p N ThN k = N.relIndex V * mult p V ThV k

def TwistKeepsWeightMultiplicityAtEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ →
    ∀ V M : Subgroup F, IsOpen (V : Set F) → IsOpen (M : Set F) → M.Normal → M ≤ V →
      ∀ ψ ψ' : V →* ℂ_[p]ˣ, (∀ m : V, (m : F) ∈ M → ψ m = 1) → (∀ m : V, (m : F) ∈ M → ψ' m = 1) →
      (∀ d : V, (d : F) ∈ GaloisEigenclassElements p ρ → ψ' d = 1) →
      ∀ Th, ThSpec p ρ M Th → ∀ k : ℤ, k ≠ 0 →
        Module.finrank ℂ_[p] (Module.End.eigenspace Th (k : ℂ_[p]) ⊓ Iso p M V (ψ * ψ') : Submodule ℂ_[p] (ContinuousPadicComplexHoms p M)) =
          Module.finrank ℂ_[p] (Module.End.eigenspace Th (k : ℂ_[p]) ⊓ Iso p M V ψ : Submodule ℂ_[p] (ContinuousPadicComplexHoms p M))

def GaloisMomentDistributionClopenVanishingAtEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ →
    ∀ (j : ℕ) (Q : Dist p F), 1 ≤ j → IsMomentDistribution p ρ j Q →
      ∀ f : LocallyConstant F ℂ_[p], (∀ d ∈ GaloisEigenclassElements p ρ, f d = 0) → Q f = 0

end

end AbsoluteGrothendieck.ProcyclicUniformWeights
