import LocalityLean.Approx.Truncated

/-!
Specialization of LocalityLean's conditional-expectation residual to an edge
complement. LocalityLean is Apache-2.0; see
`fm/lean/External/LocalityLean-main/LICENSE` and `NOTICE`. This file does not
copy that library's proofs.

Not a default root of `Po000Bridge`. The vendored library has no Lake pin in
this package, and this module was not compiled in the change that added it.
It sits beside the compiled Std module `LocalityBridge.lean`. The add/add
merge keeps both developments.
AuthorityEffect: None.
-/

namespace Po000.LocalityBridge

open LocalityLean Qudit.QuditInteraction

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {q : Λ → ℕ} [∀ u, NeZero (q u)]
variable {ι : Type*} [Fintype ι] (Φ : QuditInteraction ι fun u => ZMod (q u))

/-- For an observable supported on `X` and disjoint from the edge `e`,
the residual against the conditional expectation onto `eᶜ` is the LocalityLean
walk series into `e`. -/
theorem edge_conditional_residual
    {X : Set Λ} {e : Set Λ} (hX : X ⊆ eᶜ)
    {a : QuditAlgebra fun u => ZMod (q u)} (ha : a ∈ localAlgebra X)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖Φ.toGenerators.evolve t a - condExp eᶜ (Φ.toGenerators.evolve t a)‖ ≤
      2 * ‖a‖ * ∑' k, Φ.toGenerators.walkTerm X e t k :=
  Φ.norm_sub_condExp_evolve_le hX ha ht

end Po000.LocalityBridge
