import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.SplitCase
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Assembly.FreeBasisStatements

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps.Top
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def H2ConditionOpenSubgroupAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ → SurfSys p ⊤ g a b → OnlyWeightsZeroOne p ρ →
    (W1 p ρ ↔ H2O p ρ a b 1)

def InertiaStableLineFixedAtEveryPrime : Prop := 2 ≤ p → ∀ (G : Subgroup (padicInertiaSubgroup p)) (η : padicInertiaSubgroup p → ℤ_[p]) (c : ℂ_[p]),
    IsOpen (G : Set (padicInertiaSubgroup p)) → c ≠ 0 → (∀ σ ∈ G, σ • c = padicIntToComplexPadic p (η σ) * c) →
    ∃ G' : Subgroup (padicInertiaSubgroup p), IsOpen (G' : Set (padicInertiaSubgroup p)) ∧ G' ≤ G ∧ ∀ σ ∈ G', η σ = 1

def VertexKernelSecondStepAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ → SurfSys p ⊤ g a b → ¬ One p ρ

def Wt_Cut_atEveryPrime : Prop := InertiaStableLineFixedAtEveryPrime p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ → SurfSys p ⊤ g a b → OnlyWeightsZeroOne p ρ →
    ∃ w : ℤ, H2O p ρ a b w ∧ (∀ w' : ℤ, H2O p ρ a b w' → w' = w) ∧ (w = 0 ∨ w = 1 ∨ w = 2) ∧ (w = 1 → W1 p ρ) ∧
      ∀ (V : Subgroup F) (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (φ : V → ℂ_[p]), IsOpen (V : Set F) →
        IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 → φ ≠ 0 → isCyclotomicEigenHom p ρ V H k φ → w = k ∨ w = k + 1

def Nrm_Cut_atEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (R : ℕ) (b0 : Fin R → (⊤ : Subgroup F)), IsFreeProPContinuousActionAtEveryPrime p H0 F ρ b0 →
    (∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ j : ℕ, ∀ f ∈ SenOperatorOnFunctions.Pol p V j, f ∈ SenOperatorOnFunctions.Fn p (SenOperatorOnFunctions.ac p ρ)) ∧
    ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), SenOperatorOnFunctions.IsSen p (SenOperatorOnFunctions.ac p ρ) T → ∀ j : ℕ, ∃ c : ℝ, ∀ k : ℕ,
      ∃ N : Subgroup F, N.Normal ∧ IsOpen (N : Set F) ∧
        (∀ v : F, v ∈ N ↔ ∀ l : F → ℤ_[p], IsHom p ⊤ l → (p : ℤ_[p]) ^ k ∣ l v) ∧
        ∀ h ∈ SenOperatorOnFunctions.Pol p N j, ∀ C : ℝ, (∀ y : F, ‖h y‖ ≤ C) → ∀ y : F, ‖T h y‖ ≤ (p : ℝ) ^ ((k : ℝ) + c) * C

def Two_Cut_atEveryPrime : Prop := Lift_Cut p → Nrm_Cut_atEveryPrime p → VertexKernelSecondStepAtEveryPrime p

end

end AbsoluteGrothendieck.CharacterOnH2FromWeights
