/-
  ContainerlessSignPushforward.lean

  Formal Core Lean 4.33.0 verification for the containerless-frontier bridge
  connecting DER-44992 CommAddMonoid pushforwards (`Nat` Z_abs vs `Int` Z),
  OpenAI 275-01 / 275-02 continuum Coulomb hardness (odd-cycle non-bipartite
  contact obstruction and projection-vs-complement Schur-complement bound).

  Zero Mathlib imports. Zero `sorry`. Zero `native_decide`.
  AuthorityEffect: None.
-/

namespace ContainerlessSignPushforward

-- ============================================================================
-- 1. DER-44992 Nat (Z_abs) vs Int (Z) Boundary Pushforward Split
-- ============================================================================

def natFiberSum (xs : List Nat) : Nat :=
  xs.foldr (· + ·) 0

def intFiberSum (xs : List Int) : Int :=
  xs.foldr (· + ·) 0

/-- Over ZeroSumFree Nat (Z_abs), a fiber pushforward vanishes iff every weight is zero. -/
theorem nat_pushforward_zero_iff_all_zero (xs : List Nat) :
    natFiberSum xs = 0 ↔ ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => simp [natFiberSum]
  | cons a rest ih =>
    simp only [natFiberSum, List.foldr_cons] at ih ⊢
    constructor
    · intro hsum x hx
      have ha0 : a = 0 := by omega
      have hrest0 : rest.foldr (· + ·) 0 = 0 := by omega
      rw [List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact ha0
      · exact ih.mp hrest0 x hmem
    · intro hall
      have ha0 : a = 0 := hall a (List.mem_cons.mpr (Or.inl rfl))
      have hrest0 : rest.foldr (· + ·) 0 = 0 :=
        ih.mpr (fun x hx => hall x (List.mem_cons.mpr (Or.inr hx)))
      omega

/-- Over signed Int (Z), nonzero fiber weights can cancel identically while Z_abs > 0. -/
theorem int_pushforward_cancels_nonzero :
    intFiberSum [1, -1] = 0 ∧
    natFiberSum [1, 1] = 2 ∧
    (∀ x ∈ ([1, -1] : List Int), x ≠ 0) := by
  refine ⟨rfl, rfl, ?_⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> decide

-- ============================================================================
-- 2. OpenAI 275-01 Non-Bipartite Contact Graph vs Bipartite Even Control
-- ============================================================================

def nextMod9 (i : Fin 9) : Fin 9 := ⟨(i.val + 1) % 9, by omega⟩
def nextMod8 (i : Fin 8) : Fin 8 := ⟨(i.val + 1) % 8, by omega⟩

/-- One positive Heisenberg bond (3 contact steps) + three negative bonds (2 each) around a
    square plaquette gives a 9-cycle that cannot be 2-colored (escapes bipartite sign protection). -/
theorem odd_cycle_9_not_two_colorable :
    ¬ ∃ c : Fin 9 → Bool, ∀ i : Fin 9, c i ≠ c (nextMod9 i) := by
  rintro ⟨c, hc⟩
  have h01 : c 0 ≠ c 1 := hc 0
  have h12 : c 1 ≠ c 2 := hc 1
  have h23 : c 2 ≠ c 3 := hc 2
  have h34 : c 3 ≠ c 4 := hc 3
  have h45 : c 4 ≠ c 5 := hc 4
  have h56 : c 5 ≠ c 6 := hc 5
  have h67 : c 6 ≠ c 7 := hc 6
  have h78 : c 7 ≠ c 8 := hc 7
  have h80 : c 8 ≠ c 0 := hc 8
  cases h0 : c 0 <;> cases h1 : c 1 <;> cases h2 : c 2 <;>
  cases h3 : c 3 <;> cases h4 : c 4 <;> cases h5 : c 5 <;>
  cases h6 : c 6 <;> cases h7 : c 7 <;> cases h8 : c 8 <;>
    simp_all [nextMod9]

/-- Positive control: four negative bonds (2 contact steps each) form a bipartite 8-cycle. -/
theorem even_cycle_8_two_colorable :
    ∃ c : Fin 8 → Bool, ∀ i : Fin 8, c i ≠ c (nextMod8 i) := by
  refine ⟨fun i => i.val % 2 == 0, ?_⟩
  decide

-- ============================================================================
-- 3. Continuum Projection Upper Bound vs Schur-Complement Lower Bound
-- ============================================================================

/-- Projected Rayleigh quotient on P (the first coordinate) is 1, yet full-space
    H = [[1, 2], [2, 1]] has u^T H u = -2 < 2 = 1 * ||u||^2 at u = (1, -1). The complement equals 1, so its gap above level 1 is zero. -/
theorem projected_lower_bound_fails_without_complement_gap :
    let h_proj := (1 : Int) * 1 * 1
    let u_energy := (1 : Int) * (1 * 1 + 2 * 1 * (-1) + 2 * (-1) * 1 + 1 * (-1) * (-1))
    let u_norm_sq := (1 : Int) * 1 + (-1 : Int) * (-1)
    h_proj = 1 ∧ u_energy = -2 ∧ u_norm_sq = 2 ∧ u_energy < 1 * u_norm_sq := by
  decide

private theorem mul_self_nonneg_int (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with hx | hx
  · exact Int.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := Int.neg_nonneg_of_nonpos hx
    have hsq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← hsq]
    exact Int.mul_nonneg hneg hneg

private theorem schur_square_identity (a c beta p q : Int) :
    c * (a * p * p + 2 * beta * p * q + c * q * q) =
      (c * a - beta * beta) * (p * p) + (beta * p + c * q) * (beta * p + c * q) := by
  have hl1 : c * (a * p * p) = (c * a) * (p * p) := by
    rw [← Int.mul_assoc c (a * p) p, ← Int.mul_assoc c a p, Int.mul_assoc (c * a) p p]
  have hl2 : c * (2 * beta * p * q) = 2 * (beta * p) * (c * q) := by
    have h1 : 2 * beta * p * q = (2 * (beta * p)) * q := by
      rw [Int.mul_assoc 2 beta p]
    rw [h1, ← Int.mul_assoc c (2 * (beta * p)) q, Int.mul_comm c (2 * (beta * p)),
        Int.mul_assoc (2 * (beta * p)) c q]
  have hl3 : c * (c * q * q) = (c * q) * (c * q) := by
    rw [← Int.mul_assoc c (c * q) q, Int.mul_comm c (c * q), Int.mul_assoc (c * q) c q]
  have hr1 : (c * a - beta * beta) * (p * p) = (c * a) * (p * p) - (beta * p) * (beta * p) := by
    rw [Int.sub_mul]
    have hb : (beta * beta) * (p * p) = (beta * p) * (beta * p) := by
      rw [Int.mul_assoc beta beta (p * p), ← Int.mul_assoc beta p p,
          Int.mul_comm (beta * p) p, ← Int.mul_assoc beta p (beta * p)]
    rw [hb]
  have hr2 : (beta * p + c * q) * (beta * p + c * q) =
      (beta * p) * (beta * p) + 2 * (beta * p) * (c * q) + (c * q) * (c * q) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hs : (c * q) * (beta * p) = (beta * p) * (c * q) := Int.mul_comm _ _
    have h2 : (beta * p) * (c * q) + (beta * p) * (c * q) = 2 * (beta * p) * (c * q) := by
      rw [Int.mul_assoc 2 (beta * p) (c * q)]
      omega
    rw [hs]
    omega
  rw [Int.mul_add, Int.mul_add, hl1, hl2, hl3, hr1, hr2]
  omega

/-- Algebraic core of OpenAI 275-01 Lemma 5.4 / 275-02 Prop 5 (square completion):
    for c > 0 this bounds the energy by (a - beta^2/c)*p^2 on the first coordinate. -/
theorem schur_square_completion_lower_bound (a c beta p q : Int) (_hc : 0 < c) :
    (c * a - beta * beta) * (p * p) ≤ c * (a * p * p + 2 * beta * p * q + c * q * q) := by
  rw [schur_square_identity]
  have hsq := mul_self_nonneg_int (beta * p + c * q)
  omega

end ContainerlessSignPushforward
