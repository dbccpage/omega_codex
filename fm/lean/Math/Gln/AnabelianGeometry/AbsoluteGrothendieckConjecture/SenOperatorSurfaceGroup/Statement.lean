import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthThree.Statement

namespace AbsoluteGrothendieck.SenOperatorClosedSurface
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def GalHypS (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) : Prop :=
  p ≠ 2 ∧ IsOpen (H0 : Set (padicInertiaSubgroup p)) ∧ ProP p F ∧ Surf p (⊤ : Subgroup F) ∧
    isJointlyContinuousAction p H0 F ρ ∧ openSubgroupHomologyHodgeTate p H0 F ρ

def IsSpecialLift {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) (Ph : Type) [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph]
    (g : ℕ) (gen : Fin g × Fin 2 → Ph) (pr : Ph →* F) (ρt : H0 →* MulAut Ph)
    (e : Multiplicative ℤ_[p] →* Ph) : Prop :=
  ProP p Ph ∧ FreeSys p (⊤ : Subgroup Ph) (g * 2) (AbsoluteGrothendieck.SenOperatorDepthTwo.surfaceBasisTop gen) ∧
    Continuous pr ∧ Function.Surjective pr ∧
    SurfSys p (⊤ : Subgroup F) g (fun i => ⟨pr (gen (i, 0)), Subgroup.mem_top _⟩)
      (fun i => ⟨pr (gen (i, 1)), Subgroup.mem_top _⟩) ∧
    (∀ v : Ph, pr v = 1 ↔ v ∈ AbsoluteGrothendieck.DepthThreeHigherOrderDivision.surfaceRelatorClosure gen) ∧
    isJointlyContinuousAction p H0 Ph ρt ∧ (∀ (σ : H0) (v : Ph), pr (ρt σ v) = ρ σ (pr v)) ∧
    Continuous e ∧ e (Multiplicative.ofAdd 1) = AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x gen ∧
    AbsoluteGrothendieck.DepthThreeHigherOrderDivision.isSpecialRelatorLift p H0 gen ρt e

def GaloisSurfaceSenTraceVanishing : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    GalHypS p H0 F ρ →
    ∀ (Ph : Type) [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
      [T2Space Ph] [TotallyDisconnectedSpace Ph] (g : ℕ) (gen : Fin g × Fin 2 → Ph)
      (pr : Ph →* F) (ρt : H0 →* MulAut Ph) (e : Multiplicative ℤ_[p] →* Ph),
      IsSpecialLift p ρ Ph g gen pr ρt e →
    ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → ∀ (γ : ℤ[X]) (d : F)
      (Th c : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)), ThSpec p ρ N Th → CSpecC p N d c →
      (∀ n ∈ N, d * n ∉ GaloisEigenclassElements p ρ) →
      FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p N) ∧
        LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) (Th * (Th - 1) * aeval Th γ * c) = 0

def GaloisSurfaceSenConjOperatorsExist : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    GalHypS p H0 F ρ →
    ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → ∀ d : F,
      ∃ Th c : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N), ThSpec p ρ N Th ∧ CSpecC p N d c

def GaloisSurfaceWeightTraceVanishing : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    GalHypS p H0 F ρ →
    ∀ (Ph : Type) [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
      [T2Space Ph] [TotallyDisconnectedSpace Ph] (g : ℕ) (gen : Fin g × Fin 2 → Ph)
      (pr : Ph →* F) (ρt : H0 →* MulAut Ph) (e : Multiplicative ℤ_[p] →* Ph),
      IsSpecialLift p ρ Ph g gen pr ρt e →
    ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → ∀ (k : ℤ) (d : F)
      (Th c pk : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)), k ≠ 0 → k ≠ 1 → ThSpec p ρ N Th → CSpecC p N d c →
      (∀ φ, Th φ = (k : ℂ_[p]) • φ → pk φ = φ) →
      (∀ (k' : ℂ_[p]) φ, k' ≠ (k : ℂ_[p]) → Th φ = k' • φ → pk φ = 0) →
      (∀ n ∈ N, d * n ∉ GaloisEigenclassElements p ρ) →
      LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) (pk * c) = 0

end
end AbsoluteGrothendieck.SenOperatorClosedSurface
