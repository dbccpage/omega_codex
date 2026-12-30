import Mathlib

namespace PadicSections
namespace G
namespace BackAndForthStatement

def pre {X : Type} (z : ℕ → X) (n : ℕ) : List X := List.ofFn fun i : Fin n => z i

open Classical

def Stmt : Prop :=
  ∀ (X X' : Type) [Infinite X] [Infinite X'] (cl : Finset X → Set X) (cl' : Finset X' → Set X')
    (_ : ∀ s, (cl s).Countable) (_ : ∀ s, (cl' s).Countable) (R : List X → List X' → Prop)
    (_ : R [] [])
    (_ : ∀ z z', R z z' → z.Nodup → z'.Nodup → ∀ x, x ∉ z → ∃ x', x' ∉ z' ∧ R (z ++ [x]) (z' ++ [x']))
    (_ : ∀ z z', R z z' → z.Nodup → z'.Nodup → ∀ x', x' ∉ z' → ∃ x, x ∉ z ∧ R (z ++ [x]) (z' ++ [x'])),
    ∃ (z : ℕ → X) (z' : ℕ → X'), Function.Injective z ∧ Function.Injective z' ∧
      (∀ n, R (pre z n) (pre z' n)) ∧
      (∀ n, cl ((Finset.range n).image z) ⊆ Set.range z) ∧
      (∀ n, cl' ((Finset.range n).image z') ⊆ Set.range z')

end BackAndForthStatement
end G
end PadicSections
