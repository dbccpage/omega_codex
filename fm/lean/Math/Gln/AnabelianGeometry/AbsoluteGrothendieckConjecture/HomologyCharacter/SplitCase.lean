import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SectionStatements

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps.Top
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
def W1 (ρ : H0 →* MulAut F) : Prop :=
  ∃ (V : Subgroup F) (H : Subgroup (padicInertiaSubgroup p)) (φ : V → ℂ_[p]), IsOpen (V : Set F) ∧
    IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ φ ≠ 0 ∧ isCyclotomicEigenHom p ρ V H 1 φ
def H2O (ρ : H0 →* MulAut F) {g : ℕ} (a b : Fin g → (⊤ : Subgroup F)) (w : ℤ) : Prop :=
  ∃ H1 : Subgroup (padicInertiaSubgroup p), IsOpen (H1 : Set (padicInertiaSubgroup p)) ∧ H1 ≤ H0 ∧ ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H1 →
    ActsOnSecondHomologyBy p a b (ρ σ) ((inertiaCyclotomicChar p (σ : padicInertiaSubgroup p) ^ w : ℤ_[p]ˣ) : ℤ_[p])
def One (ρ : H0 →* MulAut F) : Prop :=
  ∀ (V : Subgroup F) (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (φ : V → ℂ_[p]), IsOpen (V : Set F) →
    IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 → φ ≠ 0 → isCyclotomicEigenHom p ρ V H k φ → k = 1
end

def H2ConditionOpenSubgroup : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), GalHypS p H0 F ρ → SurfSys p ⊤ g a b → OnlyWeightsZeroOne p ρ →
    (W1 p ρ ↔ H2O p ρ a b 1)
def H2ActionTrivialOrChi : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), GalHypS p H0 F ρ → SurfSys p ⊤ g a b → OnlyWeightsZeroOne p ρ →
    Xor' (H2O p ρ a b 0) (H2O p ρ a b 1)
def InertiaStableLineFixed : Prop := p ≠ 2 → ∀ (G : Subgroup (padicInertiaSubgroup p)) (η : padicInertiaSubgroup p → ℤ_[p]) (c : ℂ_[p]),
    IsOpen (G : Set (padicInertiaSubgroup p)) → c ≠ 0 → (∀ σ ∈ G, σ • c = padicIntToComplexPadic p (η σ) * c) →
    ∃ G' : Subgroup (padicInertiaSubgroup p), IsOpen (G' : Set (padicInertiaSubgroup p)) ∧ G' ≤ G ∧ ∀ σ ∈ G', η σ = 1
def VertexKernelSecondStep : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), GalHypS p H0 F ρ → SurfSys p ⊤ g a b → ¬ One p ρ

def Wt_Cut : Prop := InertiaStableLineFixed p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), GalHypS p H0 F ρ → SurfSys p ⊤ g a b → OnlyWeightsZeroOne p ρ →
    ∃ w : ℤ, H2O p ρ a b w ∧ (∀ w' : ℤ, H2O p ρ a b w' → w' = w) ∧ (w = 0 ∨ w = 1 ∨ w = 2) ∧ (w = 1 → W1 p ρ) ∧
      ∀ (V : Subgroup F) (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (φ : V → ℂ_[p]), IsOpen (V : Set F) →
        IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 → φ ≠ 0 → isCyclotomicEigenHom p ρ V H k φ → w = k ∨ w = k + 1
def Lift_Cut : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), IsOpen (H0 : Set (padicInertiaSubgroup p)) → ProP p F →
    SurfSys p ⊤ g a b → isJointlyContinuousAction p H0 F ρ →
    ∃ (Ph : Type) (_ : Group Ph) (_ : TopologicalSpace Ph) (_ : IsTopologicalGroup Ph)
      (_ : CompactSpace Ph) (_ : T2Space Ph) (_ : TotallyDisconnectedSpace Ph)
      (gen : Fin g × Fin 2 → Ph) (pr : Ph →* F) (ρt : H0 →* MulAut Ph),
      ProP p Ph ∧ FreeSys p (⊤ : Subgroup Ph) (g * 2) (surfaceBasisTop gen) ∧ Continuous pr ∧ Function.Surjective pr ∧
      (∀ v : Ph, pr v = 1 ↔ v ∈ DepthThreeHigherOrderDivision.surfaceRelatorClosure gen) ∧ (∀ i : Fin g, pr (gen (i, 0)) = a i) ∧
      (∀ i : Fin g, pr (gen (i, 1)) = b i) ∧ isJointlyContinuousAction p H0 Ph ρt ∧ ∀ (σ : H0) (v : Ph), pr (ρt σ v) = ρ σ (pr v)
def Nrm_Cut : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (R : ℕ) (b0 : Fin R → (⊤ : Subgroup F)), IsFreeProPContinuousAction p H0 F ρ b0 →
    (∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ j : ℕ, ∀ f ∈ SenOperatorOnFunctions.Pol p V j, f ∈ SenOperatorOnFunctions.Fn p (SenOperatorOnFunctions.ac p ρ)) ∧
    ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), SenOperatorOnFunctions.IsSen p (SenOperatorOnFunctions.ac p ρ) T → ∀ j : ℕ, ∃ c : ℝ, ∀ k : ℕ,
      ∃ N : Subgroup F, N.Normal ∧ IsOpen (N : Set F) ∧
        (∀ v : F, v ∈ N ↔ ∀ l : F → ℤ_[p], IsHom p ⊤ l → (p : ℤ_[p]) ^ k ∣ l v) ∧
        ∀ h ∈ SenOperatorOnFunctions.Pol p N j, ∀ C : ℝ, (∀ y : F, ‖h y‖ ≤ C) → ∀ y : F, ‖T h y‖ ≤ (p : ℝ) ^ ((k : ℝ) + c) * C
def Two_Cut : Prop := Lift_Cut p → Nrm_Cut p → VertexKernelSecondStep p

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights
