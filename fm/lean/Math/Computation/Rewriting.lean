/-!
# Word rewriting over admitted marks: shared definitions

Shared base of the computation slices (TFQM@fdf9bbd6 `lean4/GenesisComputation.lean`
`Step`, `Reach`, `inRules`, restated core-only). Layer: operational specification.
Admission: a declared rule relation `R` (or a finite rule list) over a declared mark type.
-/

namespace OmegaCodex.Computation.Rewriting

universe u
variable {α : Type u}

/-- One rewriting step: replace an occurrence of a left side `l` by its right side `r`. -/
def Step (R : List α → List α → Prop) (w w' : List α) : Prop :=
  ∃ u v l r, R l r ∧ w = u ++ l ++ v ∧ w' = u ++ r ++ v

/-- Reflexive-transitive closure of `Step`, grown at the end. -/
inductive Reach (R : List α → List α → Prop) : List α → List α → Prop where
  | refl (w : List α) : Reach R w w
  | tail {a b c : List α} : Reach R a b → Step R b c → Reach R a c

/-- Rules given as a finite list of pairs. -/
def inRules (RL : List (List α × List α)) (l r : List α) : Prop := (l, r) ∈ RL

/-- A word from which no step applies. -/
def Irreducible (R : List α → List α → Prop) (w : List α) : Prop := ∀ w', ¬ Step R w w'

theorem Reach.single {R : List α → List α → Prop} {a b : List α} (h : Step R a b) :
    Reach R a b := Reach.tail (Reach.refl a) h

theorem Reach.trans {R : List α → List α → Prop} {a b c : List α}
    (h1 : Reach R a b) (h2 : Reach R b c) : Reach R a c := by
  induction h2 with
  | refl => exact h1
  | tail _ hs ih => exact Reach.tail ih hs

theorem Reach.head {R : List α → List α → Prop} {a b c : List α}
    (hs : Step R a b) (h : Reach R b c) : Reach R a c :=
  Reach.trans (Reach.single hs) h

/-- Rules apply inside any context. -/
theorem Step.context {R : List α → List α → Prop} {w w' : List α} (h : Step R w w')
    (x y : List α) : Step R (x ++ w ++ y) (x ++ w' ++ y) := by
  obtain ⟨u, v, l, r, hR, rfl, rfl⟩ := h
  exact ⟨x ++ u, v ++ y, l, r, hR, by simp, by simp⟩

theorem Reach.context {R : List α → List α → Prop} {w w' : List α} (h : Reach R w w')
    (x y : List α) : Reach R (x ++ w ++ y) (x ++ w' ++ y) := by
  induction h with
  | refl => exact Reach.refl _
  | tail _ hs ih => exact Reach.tail ih (hs.context x y)

end OmegaCodex.Computation.Rewriting
