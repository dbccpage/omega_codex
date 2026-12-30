import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Statement

namespace AbsoluteGrothendieck.CrossedProductExtension
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.L0 (Ctx)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Split {Γ : Subgroup (padicAbsGaloisGroup p)} {F E : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group E]
    [TopologicalSpace E] (ι : F →* E) (pr : E →* Γ) {n : ℕ} (x : Fin n → F) : Prop :=
  ∃ (G3 : Subgroup (padicAbsGaloisGroup p)) (s : G3 →* E) (y : F), IsOpen (G3 : Set (padicAbsGaloisGroup p)) ∧ Continuous s ∧
    (∀ σ : G3, ((pr (s σ) : Γ) : padicAbsGaloisGroup p) = σ) ∧ y ≠ 1 ∧ y ∈ Cusp x ∧
    ∀ σ : G3, ∃ y' ∈ Cyc y, ι y' = s σ * ι y * (s σ)⁻¹

abbrev SplitA {X : Ctx p} (A : L0.Arith X) : Prop :=
  Split p (CrossedProductTowers.GroupCrossedProduct.inl : X.F →* CrossedProductTowers.GroupCrossedProduct A) CrossedProductTowers.GroupCrossedProduct.rightHom X.x

def CrossedProductCuspSection (m : ℕ) : Prop := ∀ (X : Ctx p) (A : L0.Arith X) (c0 : Fin X.n), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → m ≤ X.n →
    NoStableNoncuspidalClass p X.ρ X.x → SplitA p A
def Sub_Cut : Prop := CrossedProductCuspSection p 2 → CrossedProductCuspSection p 1
def MarkedExtensionCuspSection : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π →
    Function.Surjective π → ProP p π.ker → MarkSys p α β x → IsMarkedExtension p π x → KernelHomologyHodgeTateZeroOne p π → ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π x →
    Split p π.ker.subtype π x
def CuspSectionReduction : Prop := CrossedProductCuspSection p 1 → MarkedExtensionCuspSection p
def Hyp_Cut : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π →
    Function.Surjective π → ProP p π.ker → MarkSys p α β x → IsMarkedExtension p π x → KernelHomologyHodgeTateZeroOne p π → ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π x →
    Split p π.ker.subtype π x →
    ∃ (G3 : Subgroup (padicAbsGaloisGroup p)) (s : G3 →* E) (ρ3 : G3 →* MulAut π.ker), IsOpen (G3 : Set (padicAbsGaloisGroup p)) ∧
      Continuous s ∧ (∀ σ : G3, ((π (s σ) : Γ) : padicAbsGaloisGroup p) = σ) ∧
      (∀ (σ : G3) (v : π.ker), ((ρ3 σ v : π.ker) : E) = s σ * v * (s σ)⁻¹) ∧ AbsoluteGrothendieck.L1.IsCurve1 p ρ3 x g
def Dsc_Cut : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (G3 : Subgroup (padicAbsGaloisGroup p)) (s : G3 →* E) (ρ3 : G3 →* MulAut π.ker),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π → ProP p π.ker → MarkSys p α β x →
    IsMarkedExtension p π x → IsOpen (G3 : Set (padicAbsGaloisGroup p)) → Continuous s → (∀ σ : G3, ((π (s σ) : Γ) : padicAbsGaloisGroup p) = σ) →
    (∀ (σ : G3) (v : π.ker), ((ρ3 σ v : π.ker) : E) = s σ * v * (s σ)⁻¹) → AbsoluteGrothendieck.L1.IsCurve1 p ρ3 x g →
    IsCurveE p π.ker.subtype π x g

theorem top_of (h1 : MarkedExtensionCuspSection p) (h2 : Hyp_Cut p) (h3 : Dsc_Cut p) : NonsplitLocalTheoremAtLeastOneCusp p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x a1 a2 a3 a4 a5 a6 a7 a8
  obtain ⟨G3, s, ρ3, b1, b2, b3, b4, b5⟩ :=
    h2 hp Γ E π g n α β x a1 a2 a3 a4 a5 a6 a7 a8 (h1 hp Γ E π g n α β x a1 a2 a3 a4 a5 a6 a7 a8)
  exact h3 hp Γ E π g n α β x G3 s ρ3 a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5

end
end AbsoluteGrothendieck.CrossedProductExtension
