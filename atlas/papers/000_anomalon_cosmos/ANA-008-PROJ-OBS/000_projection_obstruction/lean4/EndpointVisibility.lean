/-!
Algebraic step of §5.10.4.

If each endpoint map annihilates `N` under `β`, the pairing of `A` with `N`
equals the pairing of the joint residual `(A - Ew A) - Eu (A - Ew A)`.
Idempotence is not used. This file does not construct partial traces or
Lieb–Robinson weights, and it does not import LocalityLean.
AuthorityEffect: None.
-/

namespace EndpointVisibility

theorem pairing_sub_image
    {V : Type} (sub : V → V → V)
    (E : V → V) (β : V → V → Int)
    (β_sub : ∀ X Y N, β (sub X Y) N = β X N - β Y N)
    (kill : ∀ X N, β (E X) N = 0)
    (A N : V) : β (sub A (E A)) N = β A N := by
  rw [β_sub, kill, Int.sub_zero]

theorem pairing_both_endpoints
    {V : Type} (sub : V → V → V)
    (Eu Ew : V → V) (β : V → V → Int)
    (β_sub : ∀ X Y N, β (sub X Y) N = β X N - β Y N)
    (kill_u : ∀ X N, β (Eu X) N = 0)
    (kill_w : ∀ X N, β (Ew X) N = 0)
    (A N : V) :
    β (sub (sub A (Ew A)) (Eu (sub A (Ew A)))) N = β A N := by
  rw [pairing_sub_image sub Eu β β_sub kill_u]
  exact pairing_sub_image sub Ew β β_sub kill_w A N

def strengthened (normO bEdge bU bW : Nat) : Nat :=
  min normO (min bEdge (min bU bW))

theorem strengthened_le (normO bEdge bU bW : Nat) :
    strengthened normO bEdge bU bW ≤ normO
      ∧ strengthened normO bEdge bU bW ≤ bEdge
      ∧ strengthened normO bEdge bU bW ≤ bU
      ∧ strengthened normO bEdge bU bW ≤ bW := by
  refine ⟨Nat.min_le_left _ _, ?_, ?_, ?_⟩
  · exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  · exact Nat.le_trans (Nat.min_le_right _ _)
      (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _))
  · exact Nat.le_trans (Nat.min_le_right _ _)
      (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _))

def far (du dw : Nat) : Nat := max du dw

theorem far_ge_near (du dw : Nat) : min du dw ≤ far du dw :=
  Nat.le_trans (Nat.min_le_left du dw) (Nat.le_max_left du dw)

end EndpointVisibility
