import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.Statement

namespace AbsoluteGrothendieck.SenOperatorFreeProP
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]

open Classical in
def SenOp (ρ : H0 →* MulAut F) (N : Subgroup F) : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N) :=
  if h : ∃ Th, ThSpec p ρ N Th then h.choose else 0

open Classical in
def ConjOp (N : Subgroup F) (d : F) : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N) :=
  if h : ∃ c, CSpecC p N d c then h.choose else 0

def cosetMoment (ρ : H0 →* MulAut F) (j : ℕ) (N : Subgroup F) (d : F) : ℂ_[p] :=
  (N.index : ℂ_[p])⁻¹ * LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) (SenOp p ρ N ^ j * ConjOp p N d)

def IsMomentDistribution (ρ : H0 →* MulAut F) (j : ℕ) (Q : Dist p F) : Prop :=
  ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → ∀ (d : F) (f : LocallyConstant F ℂ_[p]),
    IsInd p f {x | d⁻¹ * x ∈ N} → Q f = cosetMoment p ρ j N d

abbrev cyclotomicCharPadicInt₃ (σ : H0) : ℤ_[p] := ((inertiaCyclotomicChar p (σ : padicInertiaSubgroup p) : ℤ_[p]ˣ) : ℤ_[p])

def NearIdentityGaloisElements (ρ : H0 →* MulAut F) : Set H0 :=
  {σ | cyclotomicCharPadicInt₃ p σ ∈ U2 p ∧ ∀ x : F, x⁻¹ * ρ σ x ∈ LevelKernelClosure p 1 (⊤ : Subgroup F)}
end

def TH_Cut : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    GalHyp p H0 F ρ → ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) →
      FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p N) ∧ (∃ Th, ThSpec p ρ N Th) ∧
      (∀ Th Th', ThSpec p ρ N Th → ThSpec p ρ N Th' → Th = Th') ∧
      (∃ S : Finset ℤ, ∀ Th, ThSpec p ρ N Th →
        aeval Th (∏ k ∈ S, (X - C (k : ℂ_[p]))) = 0) ∧
      ∀ d : F, (∃ c, CSpecC p N d c) ∧ (∀ c c', CSpecC p N d c → CSpecC p N d c' → c = c') ∧
        ∀ Th c, ThSpec p ρ N Th → CSpecC p N d c → Th * c = c * Th

def MomentDistributionExists : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    GalHyp p H0 F ρ → ∀ j : ℕ, ∃ Q : Dist p F, IsMomentDistribution p ρ j Q

def InvarianceStep : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    GalHyp p H0 F ρ → ∀ (j : ℕ) (Q : Dist p F), IsMomentDistribution p ρ j Q →
      ∀ g : F, Inv p Q fun x => g * x * g⁻¹

def CharacterTransformIntegral : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    GalHyp p H0 F ρ → ∀ (j : ℕ) (Q : Dist p F), IsMomentDistribution p ρ j Q →
      ∀ V : Subgroup F, IsOpen (V : Set F) → HasIntegralCharacterTransform p Q V

def B_Cut : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    GalHyp p H0 F ρ → ∀ (j : ℕ) (Q : Dist p F), 1 ≤ j → IsMomentDistribution p ρ j Q →
      ∀ V : Subgroup F, IsOpen (V : Set F) → HasCosetGrowthOrder p Q j V

def E_Cut : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    GalHyp p H0 F ρ → ∀ (j : ℕ) (Q : Dist p F), IsMomentDistribution p ρ j Q →
      ∀ (σ : H0) (V : Subgroup F), IsOpen (V : Set F) → IsCharacterEquivariant p (ρ σ) (cyclotomicCharPadicInt₃ p σ) Q V

def ActionContinuousProP : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    GalHyp p H0 F ρ → ∀ σ : H0, Continuous (ρ σ) ∧ (σ ∈ NearIdentityGaloisElements p ρ → Pro p (ρ σ))

def FamilyHypotheses : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    GalHyp p H0 F ρ → ∀ d : F, d ∉ GaloisEigenclassElements p ρ → ∃ σ ∈ NearIdentityGaloisElements p ρ, d ∉ EigenclassElements p (ρ σ)

end
end AbsoluteGrothendieck.SenOperatorFreeProP
