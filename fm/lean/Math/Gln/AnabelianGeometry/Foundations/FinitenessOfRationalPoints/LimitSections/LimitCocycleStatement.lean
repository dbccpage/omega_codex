import Gln.AnabelianGeometry.Foundations.FilteredGroupCocycles.Defs

universe v' w'

namespace PadicSections
namespace B

def IsConjugatedByCocycle {F : Type v'} [Group F] {Γ : Type w'} [Group Γ] (α α' : Γ →* MulAut F)
    (c₀ : Γ → F) : Prop :=
  ∀ g f, α' g f = c₀ g * α g f * (c₀ g)⁻¹

def rel {F : Type v'} [Group F] {Γ : Type w'} (c c₀ : Γ → F) (g : Γ) : F := c g * (c₀ g)⁻¹

theorem isCocycle_rel {F : Type v'} [Group F] {Γ : Type w'} [Group Γ]
    (α α' : Γ →* MulAut F) (c c₀ : Γ → F) (hc : IsCocycle α c) (h₀ : IsCocycle α c₀)
    (hα : IsConjugatedByCocycle α α' c₀) : IsCocycle α' (rel c c₀) := by
  intro g h
  simp only [rel]
  rw [hc g h, h₀ g h, map_mul, map_inv, hα g (c h), hα g (c₀ h)]
  group

theorem contact_rel_of_twists {F : Type v'} [Group F] {Γ : Type w'} [Group Γ]
    (α α' : Γ →* MulAut F) (c c₀ : Γ → F) (hα : IsConjugatedByCocycle α α' c₀) (g : Γ) (x a b : F)
    (ha : c g = a⁻¹ * x * α g a) (hb : c₀ g = b⁻¹ * x * α g b) :
    Contact α' (rel c c₀) g := by
  refine ⟨b⁻¹ * a, ?_⟩
  simp only [rel, dev]
  rw [hα g (b⁻¹ * a), ha, hb, map_mul, map_inv]
  group

def CocycleDiagonalLimit : Prop :=
  ∀ (F : Type v') [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    (S : ℕ → Subgroup F), Antitone S → (∀ m, (S m).Normal) → (∀ m, IsOpen (S m : Set F)) →
    (⨅ m, S m) = ⊥ →
    ∀ (Γ : Type w') [Group Γ] (α : Γ →* MulAut F), (∀ g m, ∀ f ∈ S m, α g f ∈ S m) →
    ∀ c : ℕ → Γ → F, (∀ i, IsCocycle α (c i)) →
    (∀ m, {t : Γ → F ⧸ S m | ∃ i, t = fun g => (c i g : F ⧸ S m)}.Finite) →
    ∃ c₀ : Γ → F, IsCocycle α c₀ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ m, ∃ i₀, ∀ i, i₀ ≤ i → ∀ g, rel (c (φ i)) c₀ g ∈ S m

def TwistClassClosed : Prop :=
  ∀ (F : Type v') [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] (S : ℕ → Subgroup F), (∀ m, (S m).Normal) →
    (∀ U ∈ nhds (1 : F), ∃ m, (S m : Set F) ⊆ U) →
    ∀ (Γ : Type w') [Group Γ] (α : Γ →* MulAut F), (∀ g, Continuous (α g)) →
    ∀ (c : ℕ → Γ → F) (c₀ : Γ → F) (g : Γ) (x : F), (∀ i, ∃ a, c i g = a⁻¹ * x * α g a) →
    (∀ m, ∃ i₀, ∀ i, i₀ ≤ i → rel (c i) c₀ g ∈ S m) → ∃ b, c₀ g = b⁻¹ * x * α g b

end B
end PadicSections
