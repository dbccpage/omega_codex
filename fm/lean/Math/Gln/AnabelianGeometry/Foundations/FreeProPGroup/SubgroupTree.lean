import Gln.AnabelianGeometry.Foundations.FreeProPGroup.FreenessFromTree

namespace PadicSections
namespace U

structure FreeTree.Charts (p : ℕ) (F : Type) [Group F] [TopologicalSpace F] where
  C : Type
  c₀ : C
  m : C → ℕ
  H : C → Subgroup F
  κ : ∀ c, Fin (m c) → F → ZMod p
  κ_mul : ∀ c a, ∀ g ∈ H c, ∀ h ∈ H c, κ c a (g * h) = κ c a g + κ c a h
  κ_open : ∀ c, ∃ U : Subgroup F, IsOpen (U : Set F) ∧ U ≤ H c ∧ ∀ a, ∀ g ∈ U, κ c a g = 0
  indep : ∀ c (n : Fin (m c) → ZMod p), (∀ g ∈ H c, ∑ a, n a * κ c a g = 0) → n = 0
  child : ∀ c, Fin (m c) → C
  H_child : ∀ c a g, g ∈ H (child c a) ↔ g ∈ H c ∧ κ c a g = 0
  m_child : ∀ c a, m (child c a) = 1 + p * (m c - 1)
  H_root : H c₀ = ⊤
  m_root : m c₀ = 2

def FreeTree.ChartTreeNode {p : ℕ} {F : Type} [Group F] [TopologicalSpace F] (Ch : FreeTree.Charts p F)
    (ι : FreeGroup Bool →* F) (Ψ : Subgroup (FreeGroup Bool)) : Prop :=
  ∃ c, Ψ = (Ch.H c).comap ι ∧
    ∃ e : FreeGroup (Fin (Ch.m c)) →* FreeGroup Bool, Function.Injective e ∧ e.range = Ψ

def FreeTree.Adapt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (κ : Fin m → FreeGroup (Fin m) →* Multiplicative (ZMod p)),
    (∀ n : Fin m → ZMod p, (∀ v, ∑ a, n a * Multiplicative.toAdd (κ a v) = 0) → n = 0) →
    ∃ e : FreeGroup (Fin m) →* FreeGroup (Fin m), Function.Bijective e ∧
      ∀ a b, Multiplicative.toAdd (κ a (e (FreeGroup.of b))) = 0 ↔ a ≠ b

def FreeTree.SubgroupTreeOfCharts : Prop :=
  LemD.Free → FreeTree.Adapt → ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (Ch : FreeTree.Charts p F) (ι : FreeGroup Bool →* F), Dense (ι.range : Set F) →
    FreeStages.IsTree p ι (FreeTree.ChartTreeNode Ch ι)

theorem FreeTree.presented (hE : FreeStages.TreeDepthOpenSubgroup) (hMF : FreeStages.MagnusFactorsFinitePQuotient)
    (hFa : FreeStages.Factor) (hT : FreeTree.SubgroupTreeOfCharts) (hF : LemD.Free)
    (hA : FreeTree.Adapt) (p : ℕ) [Fact p.Prime] (F : Type)
    [Group F] [TopologicalSpace F] (hP : IsProP p F) (Ch : FreeTree.Charts p F)
    (ι : FreeGroup Bool →* F) (hd : Dense (ι.range : Set F)) :
    IsPresented p F (fun i => ι (FreeGroup.of i)) ∅ := by
  have := hP.grp
  exact FreeOut.presented hE hMF hFa p F hP ι hd _ (hT hF hA p F Ch ι hd)

end U
end PadicSections
