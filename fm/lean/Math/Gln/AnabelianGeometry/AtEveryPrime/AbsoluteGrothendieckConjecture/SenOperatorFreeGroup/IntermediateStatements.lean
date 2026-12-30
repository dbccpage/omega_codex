import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.IntermediateStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.Statement

namespace AbsoluteGrothendieck.SenOperatorFreeProP
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments Polynomial

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def TH_Cut_atEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ → ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) →
      FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p N) ∧ (∃ Th, ThSpec p ρ N Th) ∧
      (∀ Th Th', ThSpec p ρ N Th → ThSpec p ρ N Th' → Th = Th') ∧
      (∃ S : Finset ℤ, ∀ Th, ThSpec p ρ N Th →
        aeval Th (∏ k ∈ S, (X - C (k : ℂ_[p]))) = 0) ∧
      ∀ d : F, (∃ c, CSpecC p N d c) ∧ (∀ c c', CSpecC p N d c → CSpecC p N d c' → c = c') ∧
        ∀ Th c, ThSpec p ρ N Th → CSpecC p N d c → Th * c = c * Th

def MomentDistributionExistsAtEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ → ∀ j : ℕ, ∃ Q : Dist p F, IsMomentDistribution p ρ j Q

def InvarianceStepAtEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ → ∀ (j : ℕ) (Q : Dist p F), IsMomentDistribution p ρ j Q →
      ∀ g : F, Inv p Q fun x => g * x * g⁻¹

def CharacterTransformIntegralAtEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ → ∀ (j : ℕ) (Q : Dist p F), IsMomentDistribution p ρ j Q →
      ∀ V : Subgroup F, IsOpen (V : Set F) → HasIntegralCharacterTransform p Q V

def B_Cut_atEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ → ∀ (j : ℕ) (Q : Dist p F), 1 ≤ j → IsMomentDistribution p ρ j Q →
      ∀ V : Subgroup F, IsOpen (V : Set F) → HasCosetGrowthOrder p Q j V

def E_Cut_atEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ → ∀ (j : ℕ) (Q : Dist p F), IsMomentDistribution p ρ j Q →
      ∀ (σ : H0) (V : Subgroup F), IsOpen (V : Set F) → IsCharacterEquivariant p (ρ σ) (cyclotomicCharPadicInt₃ p σ) Q V

def ActionContinuousProPAtEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ → ∀ σ : H0, Continuous (ρ σ) ∧ (σ ∈ NearIdentityGaloisElements p ρ → Pro p (ρ σ))

def FamilyHypothesesAtEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ → ∀ d : F, d ∉ GaloisEigenclassElements p ρ → ∃ σ ∈ NearIdentityGaloisElements p ρ, d ∉ EigenclassElements p (ρ σ)

end

end AbsoluteGrothendieck.SenOperatorFreeProP
