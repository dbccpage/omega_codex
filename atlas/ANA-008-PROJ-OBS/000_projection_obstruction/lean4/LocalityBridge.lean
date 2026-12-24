import Std

/-!
PO-000 specialization of the conditional-expectation residual.

`LocalityLean.Qudit.QuditInteraction.norm_sub_condExp_evolve_le` is not
imported. That theorem lives in a module whose imports include Mathlib
and LinearAQFT, and this package's Lake target does not build
LocalityLean. The walk-series inequality is an explicit hypothesis and
is used.

`Λ` is the site set `V`. For `X ∩ e = ∅`, the observable support sits in
`X' = V \ e`, and the supplied walk bound is the PO-000 weight
`2 ‖O‖ * (walk series)`.

`LindbladFamily.toGeneratorsDirect` is cited, not replayed. Its
contraction assumption stays a hypothesis.
-/

namespace PO000.LocalityBridge

abbrev Region (Λ : Type) := Λ → Prop

def Subset {Λ : Type} (X Y : Region Λ) : Prop := ∀ u, X u → Y u

def Inter {Λ : Type} (X Y : Region Λ) : Region Λ := fun u => X u ∧ Y u

def IsEmpty {Λ : Type} (X : Region Λ) : Prop := ∀ u, ¬ X u

/-- `V \ e` when `Λ` is `V`. -/
def Compl {Λ : Type} (e : Region Λ) : Region Λ := fun u => ¬ e u

theorem subset_compl_of_inter_empty {Λ : Type} (X e : Region Λ)
    (hDisj : IsEmpty (Inter X e)) : Subset X (Compl e) := by
  intro u hu he
  exact hDisj u ⟨hu, he⟩

/-- Certified locality weight `2 ‖O‖_∞ * (walk series)`. -/
def certifiedWeight (observableNorm walkSeries : Rat) : Rat :=
  2 * observableNorm * walkSeries

/-- Off-edge weight.

`hWalk` is `norm_sub_condExp_evolve_le` at `X' = V \ e`: once
`X ⊆ X'`, the conditional-expectation residual is at most
`2 ‖a‖ * Σ_k walkTerm`. Disjointness `X ∩ e = ∅` supplies `X ⊆ X'`. -/
theorem po000_off_edge_weight {Λ : Type} (X e : Region Λ)
    (hDisj : IsEmpty (Inter X e))
    (residual observableNorm walkSeries : Rat)
    (hWalk : Subset X (Compl e) →
      residual ≤ 2 * observableNorm * walkSeries) :
    residual ≤ certifiedWeight observableNorm walkSeries := by
  rw [certifiedWeight]
  exact hWalk (subset_compl_of_inter_empty X e hDisj)

/-- Open-system form.

The cited premise is `LindbladFamily.toGeneratorsDirect`: strengths
`‖H_i‖ + Σ_j ‖K_ij‖²` are available only together with the contraction
hypothesis on every generator subfamily. That hypothesis is `contraction`
and is not derived here. -/
theorem open_off_edge_weight {Λ : Type} (X e : Region Λ)
    (hDisj : IsEmpty (Inter X e))
    (contraction : Prop) (hContract : contraction)
    (residual observableNorm walkSeries : Rat)
    (hWalk : contraction → Subset X (Compl e) →
      residual ≤ 2 * observableNorm * walkSeries) :
    residual ≤ certifiedWeight observableNorm walkSeries := by
  rw [certifiedWeight]
  exact hWalk hContract (subset_compl_of_inter_empty X e hDisj)

#print axioms subset_compl_of_inter_empty
#print axioms po000_off_edge_weight
#print axioms open_off_edge_weight

end PO000.LocalityBridge
