import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.Statement

namespace AbsoluteGrothendieck.SenOperatorFreeProP
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]

def ContinuousPadicComplexHoms (N : Subgroup F) : Submodule ℂ_[p] (N → ℂ_[p]) where
  carrier := {φ | isContinuousHomToCp p N φ}
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨hf.add hg, fun x y => ?_⟩
    simp only [Pi.add_apply, hf', hg']
    ring
  zero_mem' := ⟨continuous_const, fun x y => by simp⟩
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    refine ⟨continuous_const.mul hf, fun x y => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hf']
    ring

def GaloisEigenclassElements (ρ : H0 →* MulAut F) : Set F :=
  {d | ∀ V : Subgroup F, IsOpen (V : Set F) → d ∈ V → ∃ H : Subgroup (padicInertiaSubgroup p),
    IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ actionPreservesSubgroup p ρ H V ∧ ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H →
      ∃ u : ℤ_[p], ∀ lam, IsHom p V lam → lam (ρ σ d) = u * lam d}

def ThSpec (ρ : H0 →* MulAut F) (N : Subgroup F) (Th : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)) : Prop :=
  ∀ (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (φ : ContinuousPadicComplexHoms p N), IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 →
    actionPreservesSubgroup p ρ H N → isCyclotomicEigenHom p ρ N H k (φ : N → ℂ_[p]) → Th φ = (k : ℂ_[p]) • φ

def CSpecC (N : Subgroup F) (d : F) (c : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)) : Prop :=
  ∀ (φ : ContinuousPadicComplexHoms p N) (x y : N), (y : F) = d * x * d⁻¹ → (c φ : N → ℂ_[p]) x = (φ : N → ℂ_[p]) y

def GalHyp (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) : Prop :=
  p ≠ 2 ∧ IsOpen (H0 : Set (padicInertiaSubgroup p)) ∧ ProP p F ∧ IsFreeProP p (⊤ : Subgroup F) ∧
    isJointlyContinuousAction p H0 F ρ ∧ openSubgroupHomologyHodgeTate p H0 F ρ
end

def GaloisTheoryStatement : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    GalHyp p H0 F ρ →
    ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → ∀ (j : ℕ) (d : F)
      (Th c : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)), 1 ≤ j → ThSpec p ρ N Th → CSpecC p N d c →
      (∀ n ∈ N, d * n ∉ GaloisEigenclassElements p ρ) →
      FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p N) ∧ LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) (Th ^ j * c) = 0

def GaloisSenConjOperatorsExist : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    GalHyp p H0 F ρ →
    ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → ∀ d : F,
      ∃ Th c : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N), ThSpec p ρ N Th ∧ CSpecC p N d c

def GaloisWeightSpaceTraceVanishing : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    GalHyp p H0 F ρ →
    ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → ∀ (k : ℤ) (d : F)
      (Th c e : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)), k ≠ 0 → ThSpec p ρ N Th → CSpecC p N d c →
      (∀ φ, Th φ = (k : ℂ_[p]) • φ → e φ = φ) →
      (∀ (k' : ℂ_[p]) φ, k' ≠ (k : ℂ_[p]) → Th φ = k' • φ → e φ = 0) →
      (∀ n ∈ N, d * n ∉ GaloisEigenclassElements p ρ) →
      LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) (e * c) = 0

end
end AbsoluteGrothendieck.SenOperatorFreeProP
