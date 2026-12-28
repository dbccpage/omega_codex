import Std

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

/-!
Endpoint-resolved visibility for the PO-000 normal residual.

The trace identity is the algebraic step of the endpoint decomposition:
a bilinear pairing that kills both endpoint images, for commuting
projections, kills neither order of `(I - E_u)(I - E_w)`. The scalar
carrier is `Rat`. No `Real`, no Hahn-Banach, and no continuum
conditional expectation is introduced.

The far-distance comparison is conditional. `decay` is a named function,
not `Real.exp`, and the exponential envelope is a hypothesis.
-/

namespace PO000.EndpointVisibility

/-- Additive in each slot. The observable slot is the one expanded by
`I - E`. -/
structure BilinearTrace (α : Type) where
  add : α → α → α
  neg : α → α
  tr : α → α → Rat
  tr_add_left : ∀ x y n, tr (add x y) n = tr x n + tr y n
  tr_neg_left : ∀ x n, tr (neg x) n = -(tr x n)
  tr_add_right : ∀ x n m, tr x (add n m) = tr x n + tr x m
  tr_neg_right : ∀ x n, tr x (neg n) = -(tr x n)

/-- A linear endomorphism of the carrier. Conditional expectations are
used only through this interface. -/
structure Endomorphism {α : Type} (T : BilinearTrace α) where
  map : α → α
  map_add : ∀ x y, map (T.add x y) = T.add (map x) (map y)
  map_neg : ∀ x, map (T.neg x) = T.neg (map x)

def residualMap {α : Type} (T : BilinearTrace α) (E : Endomorphism T) (A : α) : α :=
  T.add A (T.neg (E.map A))

theorem sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

theorem tr_residual {α : Type} (T : BilinearTrace α) (E : Endomorphism T) (A N : α) :
    T.tr (residualMap T E A) N = T.tr A N - T.tr (E.map A) N := by
  unfold residualMap
  rw [T.tr_add_left, T.tr_neg_left, Rat.sub_eq_add_neg]

/-- One endpoint: `Tr(A, N) = Tr((I - E) A, N)` once `E` is a projection
whose image pairs to zero with `N`. -/
theorem trace_remove_endpoint {α : Type} (T : BilinearTrace α) (E : Endomorphism T)
    (A N : α) (ann : ∀ X, T.tr (E.map X) N = 0)
    (idem : ∀ X, E.map (E.map X) = E.map X) :
    T.tr A N = T.tr (residualMap T E A) N := by
  have hkill : T.tr (E.map A) N = 0 := by
    rw [← idem A]
    exact ann (E.map A)
  rw [tr_residual, hkill, sub_zero]

/-- `E_u ∘ E_w` is a projection when both factors are commuting projections. -/
theorem joint_projection_idem {α : Type} (T : BilinearTrace α)
    (Eu Ew : Endomorphism T)
    (idem_u : ∀ X, Eu.map (Eu.map X) = Eu.map X)
    (idem_w : ∀ X, Ew.map (Ew.map X) = Ew.map X)
    (comm : ∀ X, Eu.map (Ew.map X) = Ew.map (Eu.map X)) (A : α) :
    Eu.map (Ew.map (Eu.map (Ew.map A))) = Eu.map (Ew.map A) := by
  have hcomm : Ew.map (Eu.map (Ew.map A)) = Eu.map (Ew.map (Ew.map A)) :=
    (comm (Ew.map A)).symm
  rw [hcomm, idem_u (Ew.map (Ew.map A)), idem_w A]

/-- `Tr(A, N_e) = Tr((I - E_u)(I - E_w) A, N_e)`.

`ann_u` and `ann_w` are the identities `Tr(E_u(X), N_e) = 0` and
`Tr(E_w(X), N_e) = 0` in the observable, which is what `Tr_u n_e = 0`
and `Tr_w n_e = 0` give. Idempotence puts each image back on itself
before the pairing is used, and commutativity routes the cross term
`E_u(E_w A)` through `E_w`. -/
theorem endpoint_trace_eq {α : Type} (T : BilinearTrace α)
    (Eu Ew : Endomorphism T) (A N : α)
    (ann_u : ∀ X, T.tr (Eu.map X) N = 0)
    (ann_w : ∀ X, T.tr (Ew.map X) N = 0)
    (idem_u : ∀ X, Eu.map (Eu.map X) = Eu.map X)
    (idem_w : ∀ X, Ew.map (Ew.map X) = Ew.map X)
    (comm : ∀ X, Eu.map (Ew.map X) = Ew.map (Eu.map X)) :
    T.tr A N = T.tr (residualMap T Eu (residualMap T Ew A)) N := by
  have hkill_w : T.tr (Ew.map A) N = 0 := by
    rw [← idem_w A]
    exact ann_w (Ew.map A)
  have hkill_u : T.tr (Eu.map A) N = 0 := by
    rw [← idem_u A]
    exact ann_u (Eu.map A)
  have hB : T.tr (residualMap T Ew A) N = T.tr A N := by
    rw [tr_residual, hkill_w, sub_zero]
  have hlin : Eu.map (residualMap T Ew A) =
      T.add (Eu.map A) (T.neg (Eu.map (Ew.map A))) := by
    unfold residualMap
    rw [Eu.map_add, Eu.map_neg]
  have hcross : T.tr (Eu.map (residualMap T Ew A)) N = 0 := by
    rw [hlin, T.tr_add_left, T.tr_neg_left, hkill_u, comm A]
    rw [ann_w (Eu.map A), Rat.neg_zero, Rat.add_zero]
  calc
    T.tr A N = T.tr (residualMap T Ew A) N := hB.symm
    _ = T.tr (residualMap T Ew A) N - 0 := (sub_zero _).symm
    _ = T.tr (residualMap T Ew A) N -
        T.tr (Eu.map (residualMap T Ew A)) N := by rw [hcross]
    _ = T.tr (residualMap T Eu (residualMap T Ew A)) N :=
      (tr_residual T Eu _ N).symm

/-! Strengthened weight `min(‖O‖_∞, b_e, b_u, b_w)` on `Rat`. -/

def strengthenedWeight (cap bEdge bU bW : Rat) : Rat :=
  min cap (min bEdge (min bU bW))

theorem min_le_left (a b : Rat) : min a b ≤ a := by
  dsimp [min]
  split
  · next => exact Rat.le_refl
  · next h =>
    have htot : a ≤ b ∨ b ≤ a := Rat.le_total
    exact htot.resolve_left h

theorem min_le_right (a b : Rat) : min a b ≤ b := by
  dsimp [min]
  split
  · next h => exact h
  · next => exact Rat.le_refl

theorem strengthenedWeight_le_cap (cap bEdge bU bW : Rat) :
    strengthenedWeight cap bEdge bU bW ≤ cap :=
  min_le_left cap (min bEdge (min bU bW))

theorem strengthenedWeight_le_edge (cap bEdge bU bW : Rat) :
    strengthenedWeight cap bEdge bU bW ≤ bEdge :=
  Rat.le_trans (min_le_right cap (min bEdge (min bU bW)))
    (min_le_left bEdge (min bU bW))

theorem strengthenedWeight_le_u (cap bEdge bU bW : Rat) :
    strengthenedWeight cap bEdge bU bW ≤ bU :=
  Rat.le_trans (min_le_right cap (min bEdge (min bU bW)))
    (Rat.le_trans (min_le_right bEdge (min bU bW)) (min_le_left bU bW))

theorem strengthenedWeight_le_w (cap bEdge bU bW : Rat) :
    strengthenedWeight cap bEdge bU bW ≤ bW :=
  Rat.le_trans (min_le_right cap (min bEdge (min bU bW)))
    (Rat.le_trans (min_le_right bEdge (min bU bW)) (min_le_right bU bW))

theorem add_le_of_le_right (c a b : Rat) (h : a ≤ b) : c + a ≤ c + b :=
  (Rat.add_le_add_left).2 h

/-- Replacing `w_e` by the strengthened weight does not increase a
nonnegative multiple. The comparison `w★ ≤ w_e` is the hypothesis; it
holds when `w_e` is the cap or any one of the three residual bounds. -/
theorem replace_weight_does_not_increase
    (base ν w cap bEdge bU bW : Rat) (hν : 0 ≤ ν)
    (hw : strengthenedWeight cap bEdge bU bW ≤ w) :
    base + strengthenedWeight cap bEdge bU bW * ν ≤ base + w * ν := by
  exact add_le_of_le_right base _ _ (Rat.mul_le_mul_of_nonneg_right hw hν)

theorem replace_admissible_weight
    (base ν w cap bEdge bU bW : Rat) (hν : 0 ≤ ν)
    (hw : w = cap ∨ w = bEdge ∨ w = bU ∨ w = bW) :
    base + strengthenedWeight cap bEdge bU bW * ν ≤ base + w * ν := by
  apply replace_weight_does_not_increase base ν w cap bEdge bU bW hν
  rcases hw with hw | hw | hw | hw
  · rw [hw]; exact strengthenedWeight_le_cap cap bEdge bU bW
  · rw [hw]; exact strengthenedWeight_le_edge cap bEdge bU bW
  · rw [hw]; exact strengthenedWeight_le_u cap bEdge bU bW
  · rw [hw]; exact strengthenedWeight_le_w cap bEdge bU bW

/-! Far distance. `decay` is not `Real.exp`. -/

def farDistance (dU dW : Rat) : Rat := max dU dW

theorem le_max_left (a b : Rat) : a ≤ max a b := by
  dsimp [max]
  split
  · next h => exact h
  · next => exact Rat.le_refl

theorem le_max_right (a b : Rat) : b ≤ max a b := by
  dsimp [max]
  split
  · next => exact Rat.le_refl
  · next h =>
    have htot : a ≤ b ∨ b ≤ a := Rat.le_total
    exact htot.resolve_left h

theorem sub_le_sub_of_le (c a b : Rat) (h : a ≤ b) : c - b ≤ c - a := by
  have h1 : (c - b) + a ≤ (c - b) + b := (Rat.add_le_add_left).2 h
  rw [Rat.sub_add_cancel] at h1
  exact (Rat.le_sub_iff).2 h1

theorem farExponent_le (v τ μ dNear dFar : Rat) (hμ : 0 ≤ μ) (hd : dNear ≤ dFar) :
    v * τ - μ * dFar ≤ v * τ - μ * dNear :=
  sub_le_sub_of_le (v * τ) (μ * dNear) (μ * dFar)
    (Rat.mul_le_mul_of_nonneg_left hd hμ)

/-- Under a monotone decay and `μ ≥ 0`, the far-endpoint envelope is at
most the near-endpoint envelope. Monotonicity is the exponential
hypothesis; this does not prove that a residual obeys either envelope. -/
theorem farEnvelope_tighter (decay : Rat → Rat)
    (hMono : ∀ x y : Rat, x ≤ y → decay x ≤ decay y)
    (C cap v τ μ dNear dFar : Rat) (hμ : 0 ≤ μ) (hd : dNear ≤ dFar)
    (hScale : 0 ≤ C * cap) :
    C * cap * decay (v * τ - μ * dFar) ≤ C * cap * decay (v * τ - μ * dNear) := by
  exact Rat.mul_le_mul_of_nonneg_left
    (hMono _ _ (farExponent_le v τ μ dNear dFar hμ hd)) hScale

theorem strengthenedWeight_le_of_branch (cap bEdge bU bW M : Rat)
    (h : cap ≤ M ∨ bEdge ≤ M ∨ bU ≤ M ∨ bW ≤ M) :
    strengthenedWeight cap bEdge bU bW ≤ M := by
  rcases h with h | h | h | h
  · exact Rat.le_trans (strengthenedWeight_le_cap cap bEdge bU bW) h
  · exact Rat.le_trans (strengthenedWeight_le_edge cap bEdge bU bW) h
  · exact Rat.le_trans (strengthenedWeight_le_u cap bEdge bU bW) h
  · exact Rat.le_trans (strengthenedWeight_le_w cap bEdge bU bW) h

/-- Conditional far-distance suppression.

`hFar` is the uniform exponential estimate at `d_far`, named and not
proved. Monotonicity of `decay` is likewise a hypothesis, not
`Real.exp`. The far envelope is then the tighter of the two endpoint
envelopes, and the strengthened weight inherits `hFar`. -/
theorem far_distance_suppression (decay : Rat → Rat)
    (hMono : ∀ x y : Rat, x ≤ y → decay x ≤ decay y)
    (C cap v τ μ dU dW bEdge bU bW : Rat)
    (hμ : 0 ≤ μ) (hC : 0 ≤ C) (hCap : 0 ≤ cap)
    (hFar : cap ≤ C * cap * decay (v * τ - μ * farDistance dU dW)
      ∨ bEdge ≤ C * cap * decay (v * τ - μ * farDistance dU dW)
      ∨ bU ≤ C * cap * decay (v * τ - μ * farDistance dU dW)
      ∨ bW ≤ C * cap * decay (v * τ - μ * farDistance dU dW)) :
    strengthenedWeight cap bEdge bU bW ≤
        C * cap * decay (v * τ - μ * farDistance dU dW) ∧
      C * cap * decay (v * τ - μ * farDistance dU dW) ≤
        C * cap * decay (v * τ - μ * dU) ∧
      C * cap * decay (v * τ - μ * farDistance dU dW) ≤
        C * cap * decay (v * τ - μ * dW) := by
  have hScale : 0 ≤ C * cap := Rat.mul_nonneg hC hCap
  refine ⟨strengthenedWeight_le_of_branch cap bEdge bU bW _ hFar, ?_, ?_⟩
  · exact farEnvelope_tighter decay hMono C cap v τ μ dU (farDistance dU dW)
      hμ (le_max_left dU dW) hScale
  · exact farEnvelope_tighter decay hMono C cap v τ μ dW (farDistance dU dW)
      hμ (le_max_right dU dW) hScale

#print axioms trace_remove_endpoint
#print axioms joint_projection_idem
#print axioms endpoint_trace_eq
#print axioms replace_weight_does_not_increase
#print axioms replace_admissible_weight
#print axioms far_distance_suppression

end PO000.EndpointVisibility
