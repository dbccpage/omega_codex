import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Pi.Lemmas

namespace ArthurParameters.Change
variable {A A' X : Type} [Group A] [Group A'] [MulAction A' X]

structure Matching (j : A →* A') (θ : A' →* A') (τ : X → X) (L' : Subgroup A') (D : Set A) (D' : Set A') where
  Class : Type
  h : Class → A
  δ : Class → A'
  (ω ω' : Class → X)
  fixed (c) : τ (ω c) = ω c
  loop (c) : j (h c) • ω c = ω c
  loop' (c) : δ c • τ (ω' c) = ω' c
  cover (x y) : τ y = y → j x • y = y → x ∈ D → ∃ c g, g * h c * g⁻¹ = x ∧ j g • ω c = y
  cover' (x y) : x • τ y = y → x ∈ D' → ∃ c g, g * δ c * (θ g)⁻¹ = x ∧ g • ω' c = y
  distinct (c d g) : g * h c * g⁻¹ = h d → j g • ω c = ω d → c = d
  distinct' (c d g) : g * δ c * (θ g)⁻¹ = δ d → g • ω' c = ω' d → c = d
  stabilizer (c g') : g' * δ c * (θ g')⁻¹ = δ c ∧ g' • ω' c = ω' c ↔ ∃ g, j g = g' ∧ g * h c * g⁻¹ = h c ∧ j g • ω c = ω c
  support (c g') : g' * δ c * (θ g')⁻¹ ∈ D' ↔ ∃ g, g' * (j g)⁻¹ ∈ L' ∧ g * h c * g⁻¹ ∈ D

end ArthurParameters.Change
