import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.BackAndForth.GradedEquivalence

namespace PadicSections
namespace G
namespace LargeExtensionBound

open GradedDefinability

variable {O : Type}

def BigOn (Iso : (ℕ → O) → (ℕ → O) → Prop) (sz : O → ℕ) (Ext : O → O → Prop) (n : ℕ) : Prop :=
  ∀ (o : ℕ → O), (∀ i, sz (o i) = n) → ∀ (X Y : ℕ → Set O),
    (∀ i, X i ⊆ {x | Ext (o i) x} ∧ Y i ⊆ {x | Ext (o i) x} ∧
      ((i + 1 : ℕ) : ℕ∞) ≤ (X i).encard ∧ ((i + 1 : ℕ) : ℕ∞) ≤ (Y i).encard) →
    ∃ x y : ℕ → O, (∀ i, x i ∈ X i ∧ y i ∈ Y i) ∧ Iso x y

theorem bound_of_big (U : Ultrafilter ℕ) (Iso : (ℕ → O) → (ℕ → O) → Prop) (sz : O → ℕ)
    (Ext : O → O → Prop) (n : ℕ) (hExt : ∀ o x, Ext o x → sz x = sz o + 1) (C : Set O)
    (hC : DefinableOnSize U Iso sz (n + 1) C) (norms_le_uniformBound : BigOn Iso sz Ext n) :
    ∃ B : ℕ, ∀ o, sz o = n →
      {x | Ext o x ∧ x ∈ C}.encard ≤ B ∨ {x | Ext o x ∧ x ∉ C}.encard ≤ B := by
  by_contra hc
  push Not at hc
  choose o hon ho using hc
  have hle : ∀ (i : ℕ) (E : Set O), (i : ℕ∞) < E.encard → ((i + 1 : ℕ) : ℕ∞) ≤ E.encard :=
    fun i E h => by
      have := Order.add_one_le_of_lt h
      simpa using this
  obtain ⟨x, y, hxy, hiso⟩ := norms_le_uniformBound o hon (fun i => {x | Ext (o i) x ∧ x ∈ C})
    (fun i => {x | Ext (o i) x ∧ x ∉ C})
    (fun i => ⟨fun _ h => h.1, fun _ h => h.1, hle i _ (ho i).1, hle i _ (ho i).2⟩)
  have hxs : ∀ i, sz (x i) = n + 1 := fun i => by rw [hExt _ _ (hxy i).1.1, hon i]
  have hys : ∀ i, sz (y i) = n + 1 := fun i => by rw [hExt _ _ (hxy i).2.1, hon i]
  have hx : ∀ᶠ i in (U : Filter ℕ), x i ∈ C := Filter.Eventually.of_forall fun i => (hxy i).1.2
  obtain ⟨i, hi⟩ := ((hC x y hxs hys hiso).1 hx).exists
  exact (hxy i).2.2 hi

end LargeExtensionBound
end G
end PadicSections
