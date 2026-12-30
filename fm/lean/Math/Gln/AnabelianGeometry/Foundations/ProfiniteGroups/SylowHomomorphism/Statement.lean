import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.ProRElements

namespace PadicSections
namespace G

variable {G' G : Type} [Group G'] [TopologicalSpace G'] [Group G] [TopologicalSpace G]

def HasSylowEquivariantHom (D : ProfiniteCorrespondenceDatum G' G) : Prop :=
  ∀ (N₃ : Subgroup G) [N₃.Normal], IsOpen (N₃ : Set G) → ∀ V : Subgroup G', IsOpenNormalSubgroup V →
    ∃ (r : ℕ) (_ : r.Prime) (P W : Subgroup G') (A : Type) (_ : AddCommGroup A)
      (_ : Module (ZMod r) A) (_ : Finite A) (ρ : G ⧸ N₃ →* (A ≃ₗ[ZMod r] A))
      (q : N₃ →* Multiplicative A) (ka : P →* Multiplicative A),
      Nat.card (G ⧸ N₃) < r ∧ P ≤ V ∧ IsOpenNormalSubgroup W ∧ W ≤ P ∧
      (∃ k : ℕ, W.relIndex P = r ^ k) ∧ ¬ r ∣ P.index ∧
      (∀ g g' x x', g⁻¹ * g' ∈ P → (g, x) ∈ D.CC → (g', x') ∈ D.CC → SameCyclicClassMod N₃ x x') ∧
      (∀ (g : G) (n : N₃) (h : g * (n : G) * g⁻¹ ∈ N₃),
        Multiplicative.toAdd (q ⟨_, h⟩) = ρ (QuotientGroup.mk g) (Multiplicative.toAdd (q n))) ∧
      (∀ y : P, (y : G') ∈ W → ka y = 1) ∧
      (∀ (y : P) (x : G), ((y : G'), x) ∈ D.CC → ∃ hx : x ∈ N₃, ∃ ga : G ⧸ N₃,
        Multiplicative.toAdd (ka y) = ρ ga (Multiplicative.toAdd (q ⟨x, hx⟩))) ∧
      ∃ y₀ : P, LinearIndependent (ZMod r) fun ga : G ⧸ N₃ => ρ ga (Multiplicative.toAdd (ka y₀))

def SylowEquivariantHomOfInputs : Prop :=
  ∀ (G' G : Type) [Group G'] [TopologicalSpace G'] [Group G] [TopologicalSpace G]
    (D : ProfiniteCorrespondenceDatum G' G) (PR : Set ℕ), IsGoodCorrespondenceDatum D → PR.Infinite → (∀ r ∈ PR, r.Prime) →
      HasVirtualCharForPrimes D PR → HasProRCharWitness D → HasSylowEquivariantHom D

def NormalizerHomOfSylowHom : Prop :=
  ∀ (G' G : Type) [Group G'] [TopologicalSpace G'] [Group G] [TopologicalSpace G]
    (D : ProfiniteCorrespondenceDatum G' G), IsGoodCorrespondenceDatum D → HasSylowEquivariantHom D → HasNormalizerHom D

theorem hasNormalizerHom_of (hK : SylowEquivariantHomOfInputs) (hA : NormalizerHomOfSylowHom) : NormalizerHomOfInputs :=
  fun G' G _ _ _ _ D PR h01 hPR hpr h0 h3 => hA G' G D h01 (hK G' G D PR h01 hPR hpr h0 h3)

end G
end PadicSections
