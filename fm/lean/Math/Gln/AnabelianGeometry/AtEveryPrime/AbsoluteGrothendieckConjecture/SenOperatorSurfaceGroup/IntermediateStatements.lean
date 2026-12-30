import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.IntermediateStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.Statement

namespace AbsoluteGrothendieck.SenOperatorClosedSurface
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP Polynomial

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def SurfaceSenOperatorExistsAtEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ → ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) →
      FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p N) ∧ (∃ Th, ThSpec p ρ N Th) ∧
      (∀ Th Th', ThSpec p ρ N Th → ThSpec p ρ N Th' → Th = Th') ∧
      (∃ S : Finset ℤ, ∀ Th, ThSpec p ρ N Th →
        aeval Th (∏ k ∈ S, (X - C (k : ℂ_[p]))) = 0) ∧
      ∀ d : F, (∃ c, CSpecC p N d c) ∧ (∀ c c', CSpecC p N d c → CSpecC p N d c' → c = c') ∧
        ∀ Th c, ThSpec p ρ N Th → CSpecC p N d c → Th * c = c * Th

def SurfaceMomentDistributionExistsAtEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ → ∀ j : ℕ, ∃ Q : Dist p F, IsMomentDistribution p ρ j Q

def SurfaceMomentInvarianceAtEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ → ∀ (j : ℕ) (Q : Dist p F), IsMomentDistribution p ρ j Q →
      ∀ g : F, Inv p Q fun x => g * x * g⁻¹

def SurfaceCharacterTransformIntegralAtEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ → ∀ (j : ℕ) (Q : Dist p F), IsMomentDistribution p ρ j Q →
      ∀ V : Subgroup F, IsOpen (V : Set F) → HasIntegralCharacterTransform p Q V

def SurfaceCyclotomicEquivarianceAtEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ → ∀ (j : ℕ) (Q : Dist p F), IsMomentDistribution p ρ j Q →
      ∀ (σ : H0) (V : Subgroup F), IsOpen (V : Set F) → IsCharacterEquivariant p (ρ σ) (cyclotomicCharPadicInt₃ p σ) Q V

def SurfaceActionContinuousProPAtEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ → ∀ σ : H0, Continuous (ρ σ) ∧ (σ ∈ NearIdentityGaloisElements p ρ → Pro p (ρ σ))

def SurfaceFamilyHypothesesAtEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ → ∀ d : F, d ∉ GaloisEigenclassElements p ρ → ∃ σ ∈ NearIdentityGaloisElements p ρ, d ∉ EigenclassElements p (ρ σ)

def SurfaceDistributionOrderBoundAtEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ →
    ∀ (Ph : Type) [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
      [T2Space Ph] [TotallyDisconnectedSpace Ph] (g : ℕ) (gen : Fin g × Fin 2 → Ph)
      (pr : Ph →* F) (ρt : H0 →* MulAut Ph) (e : Multiplicative ℤ_[p] →* Ph),
      IsSpecialLift p ρ Ph g gen pr ρt e →
    ∀ (Qs : ℕ → Dist p F), (∀ j, IsMomentDistribution p ρ j (Qs j)) → ∀ (γ : ℤ[X]) (V : Subgroup F),
      IsOpen (V : Set F) → HasCosetGrowthOrder p (PolynomialMomentCombination p Qs γ) (X * (X - 1) * γ).natDegree V

end

end AbsoluteGrothendieck.SenOperatorClosedSurface
