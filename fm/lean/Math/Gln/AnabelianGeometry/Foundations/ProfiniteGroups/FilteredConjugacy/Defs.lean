import Mathlib

namespace PadicSections
namespace G

structure PshFilt (A : Type) [Group A] [TopologicalSpace A] where
  K : ℕ → Subgroup A
  anti : ∀ i j, i ≤ j → K j ≤ K i
  closed : ∀ j, IsClosed (K j : Set A)
  sep : ∀ a : A, (∀ j, a ∈ K j) → a = 1

def pshProd {A : Type} [Group A] (u : ℕ → A) : ℕ → A
  | 0 => 1
  | n + 1 => u n * pshProd u n

def PshConv {A : Type} [Group A] [TopologicalSpace A] (F : PshFilt A) : Prop :=
  ∀ u : ℕ → A, (∀ j, u j ∈ F.K (j + 1)) →
    ∃ k ∈ F.K 1, Filter.Tendsto (pshProd u) Filter.atTop (nhds k)

def pshConj {A P : Type} [Group A] (ka : A) (r : P → A) : P → A := fun x => ka * r x * ka⁻¹

def PshStable {A P : Type} [Group A] [TopologicalSpace A] (F : PshFilt A) (R : Set (P → A)) :
    Prop :=
  ∀ r ∈ R, ∀ ka ∈ F.K 1, pshConj ka r ∈ R

def PshStep {A P : Type} [Group A] [TopologicalSpace A] (F : PshFilt A) (R : Set (P → A))
    (r' : P → A) : Prop :=
  ∀ j, 1 ≤ j → ∀ r ∈ R, (∀ x, r' x * (r x)⁻¹ ∈ F.K j) →
    ∃ ka ∈ F.K j, ∀ x, r' x * (pshConj ka r x)⁻¹ ∈ F.K (j + 1)

def FiltrationConjugatorLimit : Prop :=
  ∀ (A P : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A] (F : PshFilt A),
    PshConv F → ∀ (R : Set (P → A)) (r r' : P → A), r ∈ R → PshStable F R → PshStep F R r' →
      (∀ x, r' x * (r x)⁻¹ ∈ F.K 1) → ∃ ka ∈ F.K 1, ∀ x, pshConj ka r x = r' x

end G
end PadicSections
