/-!
# Exact integer amplitudes and signed path transport

Keys C10-016 and `convergence_001.md` N03 (the diamond against Theorem A.2's holonomy criterion).
Core Lean only.  These are statements about integer vectors and quadratic forms; the sum-of-squares
read-out is a definition chosen here, and no physical or quantum postulate is claimed.
`Classical.choice` appears in the axiom lists only through the `grind` and arithmetic tactics.
-/

namespace Recovered.Quantum

/-! ## Same read-out, separated by a continuation -/

/-- The unnormalised Hadamard map. -/
def H (ψ : Int × Int) : Int × Int := (ψ.1 + ψ.2, ψ.1 - ψ.2)

/-- Squared entries. -/
def born (ψ : Int × Int) : Int × Int := (ψ.1 * ψ.1, ψ.2 * ψ.2)

theorem plus_minus_separated :
    born (1, 1) = born (1, -1) ∧ born (H (1, 1)) = (4, 0) ∧ born (H (1, -1)) = (0, 4) := by
  decide

/-- A relative sign is invisible to the direct read-out, and visible after `H` exactly when both
entries are nonzero. -/
theorem sign_visible_iff (a b : Int) :
    born (a, b) = born (a, -b) ∧ (born (H (a, b)) = born (H (a, -b)) ↔ a = 0 ∨ b = 0) := by
  refine ⟨by simp [born, Int.neg_mul_neg], ?_⟩
  have key : (a + b) * (a + b) = (a + -b) * (a + -b) ↔ a * b = 0 := by grind
  have key' : (a - b) * (a - b) = (a - -b) * (a - -b) ↔ a * b = 0 := by grind
  simp only [born, H, Prod.mk.injEq]
  rw [key, key', and_self, Int.mul_eq_zero]

/-- The continuation of a classical mixture: weight the outputs of the basis states by the
read-out weights `w`. -/
def mixture (w : Int × Int) : Int × Int :=
  (w.1 * (born (H (1, 0))).1 + w.2 * (born (H (0, 1))).1,
   w.1 * (born (H (1, 0))).2 + w.2 * (born (H (0, 1))).2)

/-- The mixture sees only the weights; the amplitude vector carries an extra cross term. -/
theorem cross_term (ψ : Int × Int) :
    born (H ψ) =
      ((mixture (born ψ)).1 + 2 * (ψ.1 * ψ.2), (mixture (born ψ)).2 - 2 * (ψ.1 * ψ.2)) := by
  obtain ⟨a, b⟩ := ψ
  simp only [born, H, mixture, Prod.mk.injEq]
  constructor <;> grind

/-- Hence the read-out after `H` is not a function of the read-out before it. -/
theorem no_update_on_readout : ¬ ∃ F : Int × Int → Int × Int, ∀ ψ, born (H ψ) = F (born ψ) := by
  intro ⟨F, h⟩
  have e : born (H (1, 1)) = born (H (1, -1)) := by
    rw [h, h, plus_minus_separated.1]
  revert e; decide

/-! ## Signed diamond: trivial return loops, no coherent boundary coupling -/

/-- Boundary values `u v`, internal values `a b`; paths `u-a-v` and `u-b-v`, the edge `b-v`
carrying the sign `s`. -/
def energy (s a b u v : Int) : Int :=
  (a - u) * (a - u) + (v - a) * (v - a) + (b - u) * (b - u) + (v - s * b) * (v - s * b)

/-- Completed square, for either sign. -/
theorem energy_square (s a b u v : Int) (hs : s * s = 1) :
    2 * energy s a b u v =
      (2 * a - u - v) * (2 * a - u - v) + (2 * b - u - s * v) * (2 * b - u - s * v) +
        ((v - u) * (v - u) + (v - s * u) * (v - s * u)) := by
  unfold energy; grind

theorem square_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- With `s = -1` the eliminated energy is `u² + v²`: there is no coupling between `u` and `v`.
It is a lower bound everywhere and is attained (on even boundary values, to stay in `Int`). -/
theorem twisted_diamond_eliminated :
    (∀ a b u v, u * u + v * v ≤ energy (-1) a b u v) ∧
      ∀ p q, energy (-1) (p + q) (p - q) (2 * p) (2 * q) =
        (2 * p) * (2 * p) + (2 * q) * (2 * q) := by
  refine ⟨fun a b u v => ?_, fun p q => by unfold energy; grind⟩
  have e := energy_square (-1) a b u v (by decide)
  have h1 := square_nonneg (2 * a - u - v)
  have h2 := square_nonneg (2 * b - u - -1 * v)
  have h3 : (v - u) * (v - u) + (v - -1 * u) * (v - -1 * u) = 2 * (u * u + v * v) := by grind
  omega

/-- With `s = 1` the same graph eliminates to the coherent coupling `(u - v)²`. -/
theorem untwisted_diamond_eliminated :
    (∀ a b u v, (v - u) * (v - u) ≤ energy 1 a b u v) ∧
      ∀ p q, energy 1 (p + q) (p + q) (2 * p) (2 * q) = (2 * q - 2 * p) * (2 * q - 2 * p) := by
  refine ⟨fun a b u v => ?_, fun p q => by unfold energy; grind⟩
  have e := energy_square 1 a b u v (by decide)
  have h1 := square_nonneg (2 * a - u - v)
  have h2 := square_nonneg (2 * b - u - 1 * v)
  have h3 : (v - 1 * u) = v - u := by omega
  rw [h3] at e
  omega

/-! ### Repair for signs: compare all paths with common endpoints -/

def total : List (Nat × Bool) → Int
  | [] => 0
  | (w, _) :: r => w + total r

def signed : List (Nat × Bool) → Int
  | [] => 0
  | (w, s) :: r => (if s then (w : Int) else -(w : Int)) + signed r

theorem signed_bounds (l : List (Nat × Bool)) : -total l ≤ signed l ∧ signed l ≤ total l := by
  induction l with
  | nil => simp [signed, total]
  | cons p r ih =>
    obtain ⟨w, s⟩ := p
    simp only [signed, total]
    cases s <;> simp <;> omega

/-- For positive path weights and signs as transports, the weighted average has full modulus
iff all paths carry the same sign. -/
theorem full_modulus_iff (l : List (Nat × Bool)) (pos : ∀ p ∈ l, 0 < p.1) :
    (signed l = total l ↔ ∀ p ∈ l, p.2 = true) ∧
      (signed l = -total l ↔ ∀ p ∈ l, p.2 = false) := by
  induction l with
  | nil => simp [signed, total]
  | cons p r ih =>
    obtain ⟨w, s⟩ := p
    have hw : 0 < w := pos (w, s) (by simp)
    have ih := ih (fun q hq => pos q (by simp [hq]))
    have b := signed_bounds r
    simp only [signed, total, List.forall_mem_cons]
    rw [← ih.1, ← ih.2]
    cases s <;> simp <;> omega

/-- Positivity of the weights is needed. -/
theorem zero_weight_counterexample :
    signed [(1, true), (0, false)] = total [(1, true), (0, false)] ∧
      ¬ ∀ p ∈ [((1 : Nat), true), (0, false)], p.2 = true := by decide

end Recovered.Quantum

#print axioms Recovered.Quantum.plus_minus_separated
#print axioms Recovered.Quantum.sign_visible_iff
#print axioms Recovered.Quantum.cross_term
#print axioms Recovered.Quantum.no_update_on_readout
#print axioms Recovered.Quantum.energy_square
#print axioms Recovered.Quantum.square_nonneg
#print axioms Recovered.Quantum.twisted_diamond_eliminated
#print axioms Recovered.Quantum.untwisted_diamond_eliminated
#print axioms Recovered.Quantum.signed_bounds
#print axioms Recovered.Quantum.full_modulus_iff
#print axioms Recovered.Quantum.zero_weight_counterexample
