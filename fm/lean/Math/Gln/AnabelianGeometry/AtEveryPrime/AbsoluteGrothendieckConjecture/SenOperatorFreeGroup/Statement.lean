import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.Statement

namespace AbsoluteGrothendieck.SenOperatorFreeProP
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules

noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]

def FreeProPGaloisHypothesesAtEveryPrime (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) : Prop :=
  2 ≤ p ∧ IsOpen (H0 : Set (padicInertiaSubgroup p)) ∧ ProP p F ∧ IsFreeProP p (⊤ : Subgroup F) ∧
    isJointlyContinuousAction p H0 F ρ ∧ openSubgroupHomologyHodgeTate p H0 F ρ

end

def GaloisTheoryStatementAtEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ →
    ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → ∀ (j : ℕ) (d : F)
      (Th c : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)), 1 ≤ j → ThSpec p ρ N Th → CSpecC p N d c →
      (∀ n ∈ N, d * n ∉ GaloisEigenclassElements p ρ) →
      FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p N) ∧ LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) (Th ^ j * c) = 0

def GaloisSenConjOperatorsExistAtEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ →
    ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → ∀ d : F,
      ∃ Th c : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N), ThSpec p ρ N Th ∧ CSpecC p N d c

def GaloisWeightSpaceTraceVanishingAtEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ →
    ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → ∀ (k : ℤ) (d : F)
      (Th c e : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)), k ≠ 0 → ThSpec p ρ N Th → CSpecC p N d c →
      (∀ φ, Th φ = (k : ℂ_[p]) • φ → e φ = φ) →
      (∀ (k' : ℂ_[p]) φ, k' ≠ (k : ℂ_[p]) → Th φ = k' • φ → e φ = 0) →
      (∀ n ∈ N, d * n ∉ GaloisEigenclassElements p ρ) →
      LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) (e * c) = 0

end

end AbsoluteGrothendieck.SenOperatorFreeProP
