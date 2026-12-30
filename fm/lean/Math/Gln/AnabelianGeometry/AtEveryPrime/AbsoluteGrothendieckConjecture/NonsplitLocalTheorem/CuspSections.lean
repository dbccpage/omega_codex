import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CuspSections
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Statement

namespace AbsoluteGrothendieck.CrossedProductExtension
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.L0 (CtxAtEveryPrime)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

abbrev SplitAAtEveryPrime {X : CtxAtEveryPrime p} (A : L0.ArithAtEveryPrime X) : Prop :=
  Split p (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl : X.F →* CrossedProductTowers.GroupCrossedProductAtEveryPrime A) CrossedProductTowers.GroupCrossedProductAtEveryPrime.rightHom X.x

def CrossedProductCuspSectionAtEveryPrime (m : ℕ) : Prop := ∀ (X : CtxAtEveryPrime p) (A : L0.ArithAtEveryPrime X) (c0 : Fin X.n), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → m ≤ X.n →
    NoStableNoncuspidalClass p X.ρ X.x → SplitAAtEveryPrime p A

def Sub_Cut_atEveryPrime : Prop := CrossedProductCuspSectionAtEveryPrime p 2 → CrossedProductCuspSectionAtEveryPrime p 1

def MarkedExtensionCuspSectionAtEveryPrime : Prop := 2 ≤ p → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π →
    Function.Surjective π → ProP p π.ker → MarkSys p α β x → IsMarkedExtension p π x → KernelHomologyHodgeTateZeroOne p π → ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π x →
    Split p π.ker.subtype π x

def CuspSectionReductionAtEveryPrime : Prop := CrossedProductCuspSectionAtEveryPrime p 1 → MarkedExtensionCuspSectionAtEveryPrime p

def CuspSectionGivesSplitCaseAtEveryPrime : Prop := 2 ≤ p → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π →
    Function.Surjective π → ProP p π.ker → MarkSys p α β x → IsMarkedExtension p π x → KernelHomologyHodgeTateZeroOne p π → ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π x →
    Split p π.ker.subtype π x →
    ∃ (G3 : Subgroup (padicAbsGaloisGroup p)) (s : G3 →* E) (ρ3 : G3 →* MulAut π.ker), IsOpen (G3 : Set (padicAbsGaloisGroup p)) ∧
      Continuous s ∧ (∀ σ : G3, ((π (s σ) : Γ) : padicAbsGaloisGroup p) = σ) ∧
      (∀ (σ : G3) (v : π.ker), ((ρ3 σ v : π.ker) : E) = s σ * v * (s σ)⁻¹) ∧ AbsoluteGrothendieck.L1.IsCurve1 p ρ3 x g

def CurveDescentFromOpenSubgroupAtEveryPrime : Prop := 2 ≤ p → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (G3 : Subgroup (padicAbsGaloisGroup p)) (s : G3 →* E) (ρ3 : G3 →* MulAut π.ker),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π → ProP p π.ker → MarkSys p α β x →
    IsMarkedExtension p π x → IsOpen (G3 : Set (padicAbsGaloisGroup p)) → Continuous s → (∀ σ : G3, ((π (s σ) : Γ) : padicAbsGaloisGroup p) = σ) →
    (∀ (σ : G3) (v : π.ker), ((ρ3 σ v : π.ker) : E) = s σ * v * (s σ)⁻¹) → AbsoluteGrothendieck.L1.IsCurve1 p ρ3 x g →
    IsCurveE p π.ker.subtype π x g

theorem top_of_atEveryPrime (h1 : MarkedExtensionCuspSectionAtEveryPrime p) (h2 : CuspSectionGivesSplitCaseAtEveryPrime p) (h3 : CurveDescentFromOpenSubgroupAtEveryPrime p) : NonsplitLocalTheoremAtLeastOneCuspAtEveryPrime p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x a1 a2 a3 a4 a5 a6 a7 a8
  obtain ⟨G3, s, ρ3, b1, b2, b3, b4, b5⟩ :=
    h2 hp Γ E π g n α β x a1 a2 a3 a4 a5 a6 a7 a8 (h1 hp Γ E π g n α β x a1 a2 a3 a4 a5 a6 a7 a8)
  exact h3 hp Γ E π g n α β x G3 s ρ3 a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5

end

end AbsoluteGrothendieck.CrossedProductExtension
