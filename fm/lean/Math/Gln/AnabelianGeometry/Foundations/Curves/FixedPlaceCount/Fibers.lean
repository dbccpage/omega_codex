import Mathlib

namespace PadicSections
namespace G
namespace FiberStabilizerCount

set_option linter.unusedSectionVars false

variable {Γ X Y : Type} [Group Γ] [Fintype Γ] [MulAction Γ X]

theorem fiber_eq (π : X → Y) (hπ : ∀ (g : Γ) x, π (g • x) = π x) (Yv : Set Y)
    (htr : ∀ x x', π x ∈ Yv → π x = π x' → ∃ g : Γ, g • x = x') (x : X) (hx : π x ∈ Yv) :
    {z | π z = π x} = Set.range (fun g : Γ => g • x) := by
  ext z; constructor
  · intro hz
    obtain ⟨g, hg⟩ := htr x z hx hz.symm
    exact ⟨g, hg⟩
  · rintro ⟨g, rfl⟩; exact hπ g x

theorem finite_preimage_of_transitive_on_fibers (π : X → Y) (hπ : ∀ (g : Γ) x, π (g • x) = π x) (Yv : Set Y) (hYv : Yv.Finite)
    (htr : ∀ x x', π x ∈ Yv → π x = π x' → ∃ g : Γ, g • x = x') :
    {x | π x ∈ Yv}.Finite := by
  classical
  have h : {x | π x ∈ Yv} ⊆ ⋃ y ∈ Yv, {z | π z = y} := by
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨π x, hx, rfl⟩
  refine (hYv.biUnion fun y hy => ?_).subset h
  by_cases hne : ∃ x, π x = y
  · obtain ⟨x, rfl⟩ := hne
    rw [fiber_eq π hπ Yv htr x hy]
    exact Set.finite_range _
  · push Not at hne
    have : {z | π z = y} = ∅ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; exact hne z
    rw [this]; exact Set.finite_empty

theorem ex_pre (Φ : X → X) (hΦ : Function.Injective Φ) (π : X → Y)
    (hπ : ∀ (g : Γ) x, π (g • x) = π x) (Yv : Set Y)
    (htr : ∀ x x', π x ∈ Yv → π x = π x' → ∃ g : Γ, g • x = x')
    (hΦπ : ∀ z, π z ∈ Yv → π (Φ z) = π z) (x : X) (hx : π x ∈ Yv) :
    ∃ g : Γ, Φ (g • x) = x := by
  classical
  set O := Set.range (fun g : Γ => g • x) with hO
  have hOf : O.Finite := Set.finite_range _
  have hmaps : Set.MapsTo Φ O O := by
    rintro z ⟨g, rfl⟩
    have h1 : π (g • x) ∈ Yv := by rw [hπ]; exact hx
    have h2 : π (Φ (g • x)) = π x := by rw [hΦπ _ h1, hπ]
    show Φ (g • x) ∈ O
    rw [hO, ← fiber_eq π hπ Yv htr x hx]; exact h2
  have hbij := (hOf.injOn_iff_bijOn_of_mapsTo hmaps).1 hΦ.injOn
  obtain ⟨z, ⟨g, rfl⟩, hz⟩ := hbij.surjOn ⟨1, one_smul Γ x⟩
  exact ⟨g, hz⟩

end FiberStabilizerCount
end G
end PadicSections
