import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReesIzumi.Statement

noncomputable section

namespace PadicSections
namespace G
namespace ModTwoCohomologyClasses

open Classical Module Submodule
open CharactersAndValuations (Z2 ModTwoCharacters IsLocallyConstantTwoCocycle IsLocallyConstantCoboundary₂ cup)

def GysinSequenceIndexTwo : Prop := ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [T2Space H] [TotallyDisconnectedSpace H],
  (∀ a ∈ ModTwoCharacters H, ∀ b ∈ ModTwoCharacters H, IsLocallyConstantTwoCocycle H (cup a b) ∧ IsLocallyConstantCoboundary₂ H (cup a b + cup b a)) ∧
  ∀ a ∈ ModTwoCharacters H, ∀ (K : Subgroup H) (ι : H), (∀ g, g ∈ K ↔ a g = 0) → a ι = 1 →
    ∃ cor : ModTwoCharacters K →ₗ[Z2] ModTwoCharacters H,
      (∀ (c : ModTwoCharacters K) (g g' : K), g'.1 = ι⁻¹ * g.1 * ι → (cor c).1 g.1 = c.1 g + c.1 g') ∧
      (∀ c, cor c = 0 ↔ ∃ b ∈ ModTwoCharacters H, c.1 = fun g : K => b g.1) ∧
      (∀ b : ModTwoCharacters H, IsLocallyConstantCoboundary₂ H (cup b.1 a) ↔ b ∈ LinearMap.range cor) ∧
      ∀ κ : H → H → Z2, IsLocallyConstantTwoCocycle H κ →
        (IsLocallyConstantCoboundary₂ K (fun g h : K => κ g.1 h.1) → ∃ b ∈ ModTwoCharacters H, IsLocallyConstantCoboundary₂ H (κ + cup b a)) ∧
        ∀ b ∈ ModTwoCharacters H, ∀ c : ModTwoCharacters K,
          IsLocallyConstantCoboundary₂ K ((fun g h : K => κ g.1 h.1) + cup (fun g : K => b g.1) c.1) → IsLocallyConstantCoboundary₂ H (cup b (cor c).1)

def OddRestrictionAndTwoTowerVanishing : Prop := ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [T2Space H] [TotallyDisconnectedSpace H],
  (∀ (K : Subgroup H) (κ : H → H → Z2), IsOpen (K : Set H) → Odd K.index → IsLocallyConstantTwoCocycle H κ →
    IsLocallyConstantCoboundary₂ K (fun g h : K => κ g.1 h.1) → IsLocallyConstantCoboundary₂ H κ) ∧
  ∀ κ κ' : H → H → Z2, IsLocallyConstantTwoCocycle H κ → IsLocallyConstantTwoCocycle H κ' → ∃ (n : ℕ) (K : ℕ → Subgroup H),
    (∀ i, IsOpen (K i : Set H)) ∧ Odd (K 0).index ∧
    (∀ i < n, K (i + 1) ≤ K i ∧ (K (i + 1)).relIndex (K i) = 2) ∧
    IsLocallyConstantCoboundary₂ (K n) (fun g h : K n => κ g.1 h.1) ∧ IsLocallyConstantCoboundary₂ (K n) (fun g h : K n => κ' g.1 h.1)

def LocalDualityDegreeTwo (H : Type) [Group H] [TopologicalSpace H] : Prop :=
  (∀ κ κ' : H → H → Z2, IsLocallyConstantTwoCocycle H κ → IsLocallyConstantTwoCocycle H κ' → ¬ IsLocallyConstantCoboundary₂ H κ → ¬ IsLocallyConstantCoboundary₂ H κ' → IsLocallyConstantCoboundary₂ H (κ + κ')) ∧
  ∀ a ∈ ModTwoCharacters H, a ≠ 0 → (∃ b ∈ ModTwoCharacters H, ¬ IsLocallyConstantCoboundary₂ H (cup a b)) ∧
    ∀ (K : Subgroup H) (κ : H → H → Z2), (∀ g, g ∈ K ↔ a g = 0) → IsLocallyConstantTwoCocycle H κ →
      IsLocallyConstantCoboundary₂ K (fun g h : K => κ g.1 h.1)

def Lo : Prop := ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [T2Space H] [TotallyDisconnectedSpace H],
  (∀ n : ℕ, (∀ K : Subgroup H, IsOpen (K : Set H) → finrank Z2 (ModTwoCharacters K) = 2 + n * K.index) → LocalDualityDegreeTwo H) ∧
  (Nat.card H = 1 ∨ Nat.card H = 2 → LocalDualityDegreeTwo H ∧ finrank Z2 (ModTwoCharacters H) + 1 = Nat.card H)

def U0 : Prop := ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [T2Space H] [TotallyDisconnectedSpace H],
  ∀ I : Subgroup H, I.Normal → IsClosed (I : Set H) →
    (∀ K : Subgroup H, IsOpen (K : Set H) → I ≤ K →
      finrank Z2 (span Z2 {α | α ∈ ModTwoCharacters K ∧ ∀ g : K, g.1 ∈ I → α g = 0}) = 1) →
    ∀ κ : H → H → Z2, IsLocallyConstantTwoCocycle H κ →
      (∀ g g' h h' : H, g⁻¹ * g' ∈ I → h⁻¹ * h' ∈ I → κ g h = κ g' h') → IsLocallyConstantCoboundary₂ H κ

def LoOf : Prop := GysinSequenceIndexTwo → OddRestrictionAndTwoTowerVanishing → Lo

def GysinSequenceImplication : Prop := GysinSequenceIndexTwo → OddRestrictionAndTwoTowerVanishing → U0

end ModTwoCohomologyClasses
end G
end PadicSections
