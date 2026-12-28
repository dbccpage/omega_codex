/-!
# Linear projection core (Slice A, PO-000 addendum)

Init-only Lean 4 (no Mathlib, no `sorry`, no declared axioms, no `grind`:
all equational proofs are explicit rewrites, so `#print axioms` at the end
reports only standard Lean core axioms actually used).
Compile: `lean LinearProjectionCore.lean` with Lean 4.33.0.

Contents
1. Abstract `*`-ring block algebra for an idempotent self-adjoint `P`,
   `Q = 1 - P`, and self-adjoint `H`: adjoint block, commutator identity,
   invariance/commutation equivalence, block decomposition, and the exact
   second-order defect coefficient identity
   `P H² P = (P H P)² + (P H Q)(Q H P)`.
   Analytic facts (exponential, operator/trace/HS norms, bounds,
   sharpness limits, repeated-projection and tensor norm formulae) are
   NOT formalized here; they are proved (written) in the manuscript
   section and checked exactly, at coefficient/example level, in
   `code/linear_projection_core.py`.  This module proves only the algebra
   (plus concrete integer block/Gram/HS-sum witnesses in §4).  In
   particular `‖PHQHP‖ = ℓ²` (operator) and `tr(PHQHP) = ℓ_HS²` are
   analytic/concrete-norm facts, not Lean theorems here.
2. Descent through a quotient map `q`: sets (via an explicit section, so no
   choice principle is smuggled in), linear maps over `ℚ` (kernel criterion),
   algebra maps, graded maps, partial dynamics (domain saturation is an
   independent condition), total dynamics (quotient dynamics is strictly
   weaker than respecting fibres), kernel-invariance descent, and the joint
   (pair) report.
3. Concrete `2×2` integer (hence rational) counterexamples: without
   self-adjointness of `H`, `Q H P = 0` does not imply `P H Q = 0`; likewise
   for an oblique (non-self-adjoint) idempotent `P`; and the `H = X`,
   `P = diag(1,0)` block computation.
-/

/-! ## 1. Abstract `*`-ring block algebra -/

structure ProjStarRing where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  mul : carrier → carrier → carrier
  neg : carrier → carrier
  star : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_one : ∀ a, mul a one = a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  star_add : ∀ a b, star (add a b) = add (star a) (star b)
  star_mul : ∀ a b, star (mul a b) = mul (star b) (star a)
  star_star : ∀ a, star (star a) = a
  star_one : star one = one
  star_zero : star zero = zero
  star_neg : ∀ a, star (neg a) = neg (star a)

namespace ProjStarRing
variable (R : ProjStarRing)

def sub (a b : R.carrier) : R.carrier := R.add a (R.neg b)
/-- Complementary projection `Q = 1 - P`. -/
def Q (P : R.carrier) : R.carrier := R.sub R.one P

theorem zero_add (a : R.carrier) : R.add R.zero a = a := by
  rw [R.add_comm, R.add_zero]

theorem neg_add (a : R.carrier) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

theorem add_left_cancel {a b c : R.carrier} (h : R.add a b = R.add a c) : b = c := by
  have h2 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.neg_add, R.zero_add, R.zero_add] at h2
  exact h2

theorem mul_zero (a : R.carrier) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero)
      = R.add (R.mul a R.zero) R.zero := by
    rw [← R.left_distrib, R.add_zero, R.add_zero]
  exact R.add_left_cancel h

theorem zero_mul (a : R.carrier) : R.mul R.zero a = R.zero := by
  have h : R.add (R.mul R.zero a) (R.mul R.zero a)
      = R.add (R.mul R.zero a) R.zero := by
    rw [← R.right_distrib, R.add_zero, R.add_zero]
  exact R.add_left_cancel h

theorem sub_eq_zero {a b : R.carrier} (h : R.sub a b = R.zero) : a = b := by
  unfold sub at h
  calc a = R.add (R.add a (R.neg b)) b := by
        rw [R.add_assoc, R.neg_add, R.add_zero]
    _ = R.add R.zero b := by rw [h]
    _ = b := R.zero_add b

theorem neg_add_distrib (a b : R.carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  apply R.add_left_cancel (a := R.add a b)
  rw [R.add_neg, R.add_assoc a b (R.add (R.neg a) (R.neg b)),
    ← R.add_assoc b (R.neg a) (R.neg b), R.add_comm b (R.neg a),
    R.add_assoc (R.neg a) b (R.neg b), R.add_neg, R.add_zero, R.add_neg]

/-- Additive rearrangement used in the commutator identity. -/
theorem add_cancel_mid (a b c : R.carrier) :
    R.add (R.add a b) (R.add (R.neg a) (R.neg c)) = R.add b (R.neg c) := by
  rw [R.add_comm a b, R.add_assoc b a (R.add (R.neg a) (R.neg c)),
    ← R.add_assoc a (R.neg a) (R.neg c), R.add_neg, R.zero_add]

theorem neg_mul (a b : R.carrier) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  apply R.add_left_cancel (a := R.mul a b)
  rw [← R.right_distrib, R.add_neg, R.zero_mul, R.add_neg]

theorem mul_neg (a b : R.carrier) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply R.add_left_cancel (a := R.mul a b)
  rw [← R.left_distrib, R.add_neg, R.mul_zero, R.add_neg]

variable {P H : R.carrier}

/-- `P + Q = 1`. -/
theorem p_add_q : R.add P (R.Q P) = R.one := by
  unfold Q sub
  rw [← R.add_assoc, R.add_comm P R.one, R.add_assoc, R.add_neg, R.add_zero]

/-- `P Q = 0` for idempotent `P`. -/
theorem p_mul_q (hP : R.mul P P = P) : R.mul P (R.Q P) = R.zero := by
  unfold Q sub
  rw [R.left_distrib, R.mul_one, R.mul_neg, hP, R.add_neg]

/-- `Q P = 0` for idempotent `P`. -/
theorem q_mul_p (hP : R.mul P P = P) : R.mul (R.Q P) P = R.zero := by
  unfold Q sub
  rw [R.right_distrib, R.one_mul, R.neg_mul, hP, R.add_neg]

/-- `Q` is idempotent when `P` is. -/
theorem q_idempotent (hP : R.mul P P = P) : R.mul (R.Q P) (R.Q P) = R.Q P := by
  calc R.mul (R.Q P) (R.Q P) = R.add R.zero (R.mul (R.Q P) (R.Q P)) :=
        (R.zero_add _).symm
    _ = R.add (R.mul P (R.Q P)) (R.mul (R.Q P) (R.Q P)) := by rw [R.p_mul_q hP]
    _ = R.mul (R.add P (R.Q P)) (R.Q P) := (R.right_distrib P (R.Q P) (R.Q P)).symm
    _ = R.Q P := by rw [R.p_add_q, R.one_mul]

/-- `Q` is self-adjoint when `P` is. -/
theorem q_star (hP : R.star P = P) : R.star (R.Q P) = R.Q P := by
  unfold Q sub
  rw [R.star_add, R.star_neg, R.star_one, hP]

/-- Adjoint block: `(P H Q)* = Q H P` for self-adjoint `P, H`. -/
theorem star_phq (hP : R.star P = P) (hH : R.star H = H) :
    R.star (R.mul (R.mul P H) (R.Q P)) = R.mul (R.mul (R.Q P) H) P := by
  calc R.star (R.mul (R.mul P H) (R.Q P))
      = R.mul (R.star (R.Q P)) (R.star (R.mul P H)) := R.star_mul _ _
    _ = R.mul (R.Q P) (R.mul (R.star H) (R.star P)) := by
        rw [R.q_star hP, R.star_mul]
    _ = R.mul (R.Q P) (R.mul H P) := by rw [hH, hP]
    _ = R.mul (R.mul (R.Q P) H) P := (R.mul_assoc _ _ _).symm

/-- Vanishing leakage is one condition, not two, under self-adjointness:
`P H Q = 0 ↔ Q H P = 0`. -/
theorem phq_zero_iff_qhp_zero (hP : R.star P = P) (hH : R.star H = H) :
    R.mul (R.mul P H) (R.Q P) = R.zero ↔ R.mul (R.mul (R.Q P) H) P = R.zero := by
  constructor
  · intro h
    have h2 := R.star_phq hP hH
    rw [h, R.star_zero] at h2
    exact h2.symm
  · intro h
    have h2 := R.star_phq hP hH
    rw [h] at h2
    have h3 := congrArg R.star h2
    rw [R.star_star, R.star_zero] at h3
    exact h3

/-- Commutator identity: `[P,H] = P H Q - Q H P` (pure algebra; no
self-adjointness or idempotence needed beyond the definition of `Q`). -/
theorem commutator_eq :
    R.sub (R.mul P H) (R.mul H P)
      = R.sub (R.mul (R.mul P H) (R.Q P)) (R.mul (R.mul (R.Q P) H) P) := by
  have hPH : R.mul P H
      = R.add (R.mul (R.mul P H) P) (R.mul (R.mul P H) (R.Q P)) := by
    calc R.mul P H = R.mul (R.mul P H) (R.add P (R.Q P)) := by
          rw [R.p_add_q, R.mul_one]
      _ = R.add (R.mul (R.mul P H) P) (R.mul (R.mul P H) (R.Q P)) :=
          R.left_distrib _ _ _
  have hHP : R.mul H P
      = R.add (R.mul (R.mul P H) P) (R.mul (R.mul (R.Q P) H) P) := by
    calc R.mul H P = R.mul (R.add P (R.Q P)) (R.mul H P) := by
          rw [R.p_add_q, R.one_mul]
      _ = R.add (R.mul P (R.mul H P)) (R.mul (R.Q P) (R.mul H P)) :=
          R.right_distrib _ _ _
      _ = R.add (R.mul (R.mul P H) P) (R.mul (R.mul (R.Q P) H) P) := by
          rw [← R.mul_assoc P H P, ← R.mul_assoc (R.Q P) H P]
  unfold sub
  conv =>
    lhs
    rw [hPH, hHP, R.neg_add_distrib, R.add_cancel_mid]

/-- Invariance iff commutation (self-adjoint case):
`P H = H P ↔ P H Q = 0`.  Combined with `phq_zero_iff_qhp_zero`, both
`ran P` and `ran Q` invariance and commutation are the same condition. -/
theorem commute_iff_phq_zero (hPidem : R.mul P P = P)
    (hP : R.star P = P) (hH : R.star H = H) :
    R.mul P H = R.mul H P ↔ R.mul (R.mul P H) (R.Q P) = R.zero := by
  constructor
  · intro h
    calc R.mul (R.mul P H) (R.Q P) = R.mul (R.mul H P) (R.Q P) := by rw [h]
      _ = R.mul H (R.mul P (R.Q P)) := R.mul_assoc _ _ _
      _ = R.zero := by rw [R.p_mul_q hPidem, R.mul_zero]
  · intro h
    have hqhp : R.mul (R.mul (R.Q P) H) P = R.zero :=
      (R.phq_zero_iff_qhp_zero hP hH).mp h
    have hc := R.commutator_eq (P := P) (H := H)
    rw [h, hqhp] at hc
    unfold sub at hc
    have hneg : R.neg R.zero = R.zero := by
      have h2 := R.add_neg R.zero
      rw [R.zero_add] at h2
      exact h2
    rw [hneg, R.add_zero] at hc
    exact R.sub_eq_zero hc

/-- Block decomposition `H = P H P + P H Q + Q H P + Q H Q`. -/
theorem block_decomp :
    H = R.add (R.add (R.add (R.mul (R.mul P H) P) (R.mul (R.mul P H) (R.Q P)))
      (R.mul (R.mul (R.Q P) H) P)) (R.mul (R.mul (R.Q P) H) (R.Q P)) := by
  calc H = R.add (R.mul P H) (R.mul (R.Q P) H) := by
        rw [← R.right_distrib, R.p_add_q, R.one_mul]
    _ = R.add (R.add (R.mul (R.mul P H) P) (R.mul (R.mul P H) (R.Q P)))
          (R.add (R.mul (R.mul (R.Q P) H) P) (R.mul (R.mul (R.Q P) H) (R.Q P))) := by
        congr 1
        · rw [← R.left_distrib, R.p_add_q, R.mul_one]
        · rw [← R.left_distrib, R.p_add_q, R.mul_one]
    _ = R.add (R.add (R.add (R.mul (R.mul P H) P) (R.mul (R.mul P H) (R.Q P)))
          (R.mul (R.mul (R.Q P) H) P)) (R.mul (R.mul (R.Q P) H) (R.Q P)) := by
        rw [← R.add_assoc]

/-- Exact second-order defect coefficient identity:
`P H² P = (P H P)² + (P H Q)(Q H P)`.  Hence the `t²` coefficient of
`P e^{-itH} P - e^{-it P H P} P` is `-(1/2)(P H Q)(Q H P)` once the
exponential series is supplied (manuscript, Theorem LPC-2; the series
step is analytic, not in this module). -/
theorem ph_sq_p (hPidem : R.mul P P = P) :
    R.mul (R.mul P (R.mul H H)) P
      = R.add (R.mul (R.mul (R.mul P H) P) (R.mul (R.mul P H) P))
          (R.mul (R.mul (R.mul P H) (R.Q P)) (R.mul (R.mul (R.Q P) H) P)) := by
  have term1 : R.mul (R.mul (R.mul P H) P) (R.mul H P)
      = R.mul (R.mul (R.mul P H) P) (R.mul (R.mul P H) P) := by
    calc R.mul (R.mul (R.mul P H) P) (R.mul H P)
        = R.mul (R.mul P H) (R.mul P (R.mul H P)) := R.mul_assoc _ _ _
      _ = R.mul (R.mul P H) (R.mul (R.mul P H) P) := by rw [← R.mul_assoc P H P]
      _ = R.mul (R.mul (R.mul P H) (R.mul P H)) P := (R.mul_assoc _ _ _).symm
      _ = R.mul (R.mul (R.mul (R.mul P H) P) (R.mul P H)) P := by
          rw [R.mul_assoc (R.mul P H) P (R.mul P H), ← R.mul_assoc P P H, hPidem]
      _ = R.mul (R.mul (R.mul P H) P) (R.mul (R.mul P H) P) := R.mul_assoc _ _ _
  have term2 : R.mul (R.mul (R.mul P H) (R.Q P)) (R.mul H P)
      = R.mul (R.mul (R.mul P H) (R.Q P)) (R.mul (R.mul (R.Q P) H) P) := by
    calc R.mul (R.mul (R.mul P H) (R.Q P)) (R.mul H P)
        = R.mul (R.mul (R.mul (R.mul P H) (R.Q P)) H) P := (R.mul_assoc _ _ _).symm
      _ = R.mul (R.mul (R.mul P H) (R.mul (R.Q P) H)) P := by
          rw [R.mul_assoc (R.mul P H) (R.Q P) H]
      _ = R.mul (R.mul (R.mul (R.mul P H) (R.Q P)) (R.mul (R.Q P) H)) P := by
          rw [R.mul_assoc (R.mul P H) (R.Q P) (R.mul (R.Q P) H),
            ← R.mul_assoc (R.Q P) (R.Q P) H, R.q_idempotent hPidem]
      _ = R.mul (R.mul (R.mul P H) (R.Q P)) (R.mul (R.mul (R.Q P) H) P) :=
          R.mul_assoc _ _ _
  calc R.mul (R.mul P (R.mul H H)) P = R.mul (R.mul P H) (R.mul H P) := by
        rw [← R.mul_assoc P H H, ← R.mul_assoc (R.mul P H) H P]
    _ = R.mul (R.mul P H) (R.mul (R.add P (R.Q P)) (R.mul H P)) := by
        rw [R.p_add_q, R.one_mul]
    _ = R.add (R.mul (R.mul (R.mul P H) P) (R.mul H P))
          (R.mul (R.mul (R.mul P H) (R.Q P)) (R.mul H P)) := by
        rw [R.right_distrib, R.left_distrib, R.mul_assoc (R.mul P H) P (R.mul H P),
          R.mul_assoc (R.mul P H) (R.Q P) (R.mul H P)]
    _ = R.add (R.mul (R.mul (R.mul P H) P) (R.mul (R.mul P H) P))
          (R.mul (R.mul (R.mul P H) (R.Q P)) (R.mul (R.mul (R.Q P) H) P)) := by
        rw [term1, term2]

/-- The leakage Gram form: `(P H Q)(Q H P) = (Q H P)* (Q H P)`, i.e.
`B B*` for `B = P H Q`, `B* = Q H P`.  In a concrete `C*`-algebra this
is positive semidefinite with OPERATOR norm `‖Q H P‖² = ℓ²` (largest
squared singular value) and TRACE `‖Q H P‖²_HS = ℓ_HS²` (sum of squared
singular values) — distinct quantities unless leakage rank `≤ 1`.
Positivity and both norm identities are analytic, not proved here;
Lean proves only this star-form identity. -/
theorem phqhp_star_form (hP : R.star P = P) (hH : R.star H = H) :
    R.mul (R.mul (R.mul P H) (R.Q P)) (R.mul (R.mul (R.Q P) H) P)
      = R.mul (R.star (R.mul (R.mul (R.Q P) H) P)) (R.mul (R.mul (R.Q P) H) P) := by
  rw [← R.star_phq hP hH, R.star_star]

end ProjStarRing
/-! ## 2. Descent through a quotient map -/

namespace Descent

/-- Set-level descent with an explicit section `s` of `q`
(`q (s y) = y`).  Existence of the descended map is equivalent to `f`
respecting the fibres of `q`; no choice principle is used because the
section is data.  Without a section, the same statement holds with the
quotient type in place of `Y` (manuscript §LPC.6). -/
theorem descends_iff {X Y Z : Type} (q : X → Y) (s : Y → X)
    (hs : ∀ y, q (s y) = y) (f : X → Z) :
    (∃ g : Y → Z, ∀ x, f x = g (q x)) ↔
    (∀ x x', q x = q x' → f x = f x') := by
  constructor
  · rintro ⟨g, hg⟩ x x' h
    rw [hg x, hg x', h]
  · intro hres
    exact ⟨fun y => f (s y), fun x => hres x (s (q x)) (by rw [hs])⟩

/-- Uniqueness of a descended map when `q` is surjective. -/
theorem descends_unique {X Y Z : Type} (q : X → Y)
    (hq : ∀ y, ∃ x, q x = y) {f : X → Z} {g₁ g₂ : Y → Z}
    (h₁ : ∀ x, f x = g₁ (q x)) (h₂ : ∀ x, f x = g₂ (q x)) : g₁ = g₂ := by
  funext y
  obtain ⟨x, hx⟩ := hq y
  rw [← hx, ← h₁ x, ← h₂ x]

/-- Total dynamics descent (quotient dynamics): `T` descends to `β` with
`q ∘ T = β ∘ q` iff `q ∘ T` respects the fibres of `q`.  This is strictly
weaker than `T` respecting fibres (see `dynamics_weaker` below). -/
theorem dynamics_descends_iff {X Y : Type} (q : X → Y) (s : Y → X)
    (hs : ∀ y, q (s y) = y) (T : X → X) :
    (∃ β : Y → Y, ∀ x, q (T x) = β (q x)) ↔
    (∀ x x', q x = q x' → q (T x) = q (T x')) :=
  descends_iff q s hs (fun x => q (T x))

/-- Quotient dynamics does not require fibre-respecting dynamics:
`q : Bool × Bool → Bool` is first projection, `T` flips the second
coordinate.  `T` does not respect fibres, yet `q ∘ T = q` descends. -/
theorem dynamics_weaker :
    (∀ x : Bool × Bool, (fun p : Bool × Bool => p.1) ((fun p : Bool × Bool => (p.1, !p.2)) x)
      = (fun p : Bool × Bool => p.1) x)
    ∧ ¬ (∀ x x' : Bool × Bool, x.1 = x'.1 →
        (x.1, !x.2) = (x'.1, !x'.2)) := by
  constructor
  · intro x
    rfl
  · intro h
    have h2 := h (false, false) (false, true) rfl
    simp at h2

/-- Partial dynamics descent.  `α : X → Option X`, `q : X → Y` with section
`s`.  A descended partial dynamics `β` with `(α x).map q = β (q x)` exists
iff both (i) the domain of `α` is saturated over fibres of `q` and
(ii) `q ∘ α` respects fibres where defined.  The two conditions are
independent (counterexamples in the Python checker / manuscript). -/
theorem partial_descends_iff {X Y : Type} (q : X → Y) (s : Y → X)
    (hs : ∀ y, q (s y) = y) (α : X → Option X) :
    (∃ β : Y → Option Y, ∀ x, (α x).map q = β (q x)) ↔
    ((∀ x x', q x = q x' → (α x = none ↔ α x' = none)) ∧
     (∀ x x' a a', q x = q x' → α x = some a → α x' = some a' → q a = q a')) := by
  constructor
  · rintro ⟨β, hβ⟩
    constructor
    · intro x x' h
      have hx := hβ x
      have hx' := hβ x'
      rw [h] at hx
      constructor
      · intro hnone
        rw [hnone] at hx
        cases hα' : α x' with
        | none => rfl
        | some a' => rw [hα'] at hx'; simp only [Option.map_some] at hx'; rw [← hx] at hx'; cases hx'
      · intro hnone
        rw [hnone] at hx'
        cases hα : α x with
        | none => rfl
        | some a => rw [hα] at hx; simp only [Option.map_some] at hx; rw [← hx'] at hx; cases hx
    · intro x x' a a' h hα hα'
      have hx := hβ x
      have hx' := hβ x'
      rw [hα] at hx
      rw [hα'] at hx'
      simp only [Option.map_some] at hx hx'
      rw [h] at hx
      rw [← hx] at hx'
      exact (Option.some.inj hx').symm
  · rintro ⟨hdom, hval⟩
    refine ⟨fun y => (α (s y)).map q, fun x => ?_⟩
    have hqs : q (s (q x)) = q x := hs (q x)
    show (α x).map q = (α (s (q x))).map q
    cases hα : α x with
    | none =>
      have hnone : α (s (q x)) = none := (hdom x (s (q x)) hqs.symm).mp hα
      rw [hnone]
    | some a =>
      cases hαs : α (s (q x)) with
      | none =>
        have hnone : α x = none := (hdom (s (q x)) x hqs).mp hαs
        rw [hα] at hnone
        cases hnone
      | some a' =>
        have hqq : q a = q a' := hval x (s (q x)) a a' hqs.symm hα hαs
        simp only [Option.map_some, hqq]

/-- Graded descent: if `q` preserves degree, `f` is homogeneous of degree
`d`, `f` respects fibres of `q`, and every homogeneous `y` has a homogeneous
preimage of the same degree, then the descended map (via a section) is
homogeneous of degree `d`.  The homogeneous-preimage hypothesis is essential:
a degree-mixing `q` admits counterexamples (manuscript §LPC.6). -/
theorem graded_descends {X Y Z : Type} (q : X → Y) (s : Y → X)
    (hs : ∀ y, q (s y) = y) (f : X → Z)
    (degX : X → Nat) (degY : Y → Nat) (degZ : Z → Nat) (d : Nat)
    (hf : ∀ x, degZ (f x) = degX x + d)
    (hres : ∀ x x', q x = q x' → f x = f x')
    (hpre : ∀ y, ∃ x, q x = y ∧ degX x = degY y) :
    ∃ g : Y → Z, (∀ x, f x = g (q x)) ∧ (∀ y, degZ (g y) = degY y + d) := by
  obtain ⟨g, hg⟩ := (descends_iff q s hs f).mpr hres
  refine ⟨g, hg, fun y => ?_⟩
  obtain ⟨x, hx, hdeg⟩ := hpre y
  calc degZ (g y) = degZ (f x) := by rw [← hx, ← hg x]
    _ = degX x + d := hf x
    _ = degY y + d := by rw [hdeg]

/-- Joint report: `f` descends through the pair `(q₁, q₂)` iff it respects
the intersection of the two fibre relations.  This is the set-level form of
the Aleph IR joint law (`Joint π need`); descending through one factor alone
is strictly stronger (next theorem). -/
theorem joint_descends_iff {X Y₁ Y₂ Z : Type} (q₁ : X → Y₁) (q₂ : X → Y₂)
    (s : Y₁ × Y₂ → X) (hs : ∀ y, (q₁ (s y), q₂ (s y)) = y) (f : X → Z) :
    (∃ g : Y₁ × Y₂ → Z, ∀ x, f x = g (q₁ x, q₂ x)) ↔
    (∀ x x', q₁ x = q₁ x' → q₂ x = q₂ x' → f x = f x') := by
  have h := descends_iff (fun x => (q₁ x, q₂ x)) s hs f
  constructor
  · intro hex x x' h₁ h₂
    exact h.mp hex x x' (by rw [h₁, h₂])
  · intro hres
    apply h.mpr
    intro x x' hxx
    exact hres x x' (congrArg Prod.fst hxx) (congrArg Prod.snd hxx)

/-- Descending through the joint report is strictly weaker than descending
through one factor: `snd` descends through `(fst, snd)` but not `fst`. -/
theorem joint_strictly_weaker :
    (∃ g : Bool × Bool → Bool, ∀ x : Bool × Bool, x.2 = g (x.1, x.2))
    ∧ ¬ (∃ g : Bool → Bool, ∀ x : Bool × Bool, x.2 = g x.1) := by
  constructor
  · exact ⟨fun p => p.2, fun x => rfl⟩
  · rintro ⟨g, hg⟩
    have h1 := hg (false, false)
    have h2 := hg (false, true)
    simp at h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2

end Descent

/-! ## 3. Linear and algebra descent over `ℚ` -/

structure QModule where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : Rat → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero

namespace QModule
variable (M : QModule)

theorem zero_add (a : M.carrier) : M.add M.zero a = a := by
  rw [M.add_comm, M.add_zero]

theorem neg_add (a : M.carrier) : M.add (M.neg a) a = M.zero := by
  rw [M.add_comm, M.add_neg]

theorem add_left_cancel {a b c : M.carrier} (h : M.add a b = M.add a c) : b = c := by
  have h2 := congrArg (M.add (M.neg a)) h
  rw [← M.add_assoc, ← M.add_assoc, M.neg_add, M.zero_add, M.zero_add] at h2
  exact h2

end QModule

structure LinMap (M N : QModule) where
  toFun : M.carrier → N.carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ (r : Rat) x, toFun (M.smul r x) = N.smul r (toFun x)

namespace LinMap
variable {M N U : QModule}

theorem map_zero (f : LinMap M N) : f.toFun M.zero = N.zero := by
  have h1 := f.map_add M.zero M.zero
  have h2 := M.add_zero M.zero
  rw [h2] at h1
  apply N.add_left_cancel (a := f.toFun M.zero)
  rw [← h1, N.add_zero]

theorem map_neg (f : LinMap M N) (x : M.carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply N.add_left_cancel (a := f.toFun x)
  have h1 := f.map_add x (M.neg x)
  have h2 := M.add_neg x
  rw [h2, f.map_zero] at h1
  rw [← h1, N.add_neg]

/-- Kernel criterion implies fibre-respecting. -/
theorem respects_of_kernel (q : LinMap M N) (f : LinMap M U)
    (hker : ∀ x, q.toFun x = N.zero → f.toFun x = U.zero) :
    ∀ x x', q.toFun x = q.toFun x' → f.toFun x = f.toFun x' := by
  intro x x' h
  have hq : q.toFun (M.add x (M.neg x')) = N.zero := by
    rw [q.map_add, q.map_neg, h, N.add_neg]
  have hf := hker _ hq
  rw [f.map_add, f.map_neg] at hf
  calc f.toFun x = U.add (U.add (f.toFun x) (U.neg (f.toFun x'))) (f.toFun x') := by
        rw [U.add_assoc, U.neg_add, U.add_zero]
    _ = U.add U.zero (f.toFun x') := by rw [hf]
    _ = f.toFun x' := U.zero_add _

/-- Linear descent: if `ker q ⊆ ker f` and `q` has a (set-level) section,
then `f` descends to a linear map.  The section need not be linear; the
kernel condition forces the descended map to be linear. -/
theorem linear_descends (q : LinMap M N) (s : N.carrier → M.carrier)
    (hs : ∀ y, q.toFun (s y) = y) (f : LinMap M U)
    (hker : ∀ x, q.toFun x = N.zero → f.toFun x = U.zero) :
    ∃ g : LinMap N U, ∀ x, f.toFun x = g.toFun (q.toFun x) := by
  have hres := respects_of_kernel q f hker
  refine ⟨⟨fun y => f.toFun (s y), ?_, ?_⟩, fun x => hres x (s (q.toFun x)) (by rw [hs])⟩
  · intro y₁ y₂
    rw [← f.map_add]
    apply hres
    rw [hs, q.map_add, hs, hs]
  · intro r y
    rw [← f.map_smul]
    apply hres
    rw [hs, q.map_smul, hs]

/-- Kernel-invariance descent for an operator: `T` descends to the quotient
(`q ∘ T = S ∘ q`, `S` linear) iff `T` preserves `ker q`.  Note the contrast
with `linear_descends`: there the condition is `ker q ⊆ ker f`; here it is
`T (ker q) ⊆ ker q`.  For `q = P` (as a map onto its range) this is
`P H Q = 0`; for restriction to `ran P` it is `Q H P = 0`; self-adjointness
identifies the two (Section 1). -/
theorem operator_descends_iff (q : LinMap M N) (s : N.carrier → M.carrier)
    (hs : ∀ y, q.toFun (s y) = y) (T : LinMap M M) :
    (∃ S : LinMap N N, ∀ x, q.toFun (T.toFun x) = S.toFun (q.toFun x)) ↔
    (∀ x, q.toFun x = N.zero → q.toFun (T.toFun x) = N.zero) := by
  constructor
  · rintro ⟨S, hS⟩ x hx
    rw [hS x, hx, S.map_zero]
  · intro hker
    let hcomp : LinMap M N :=
      ⟨fun x => q.toFun (T.toFun x),
       fun x y => by rw [T.map_add, q.map_add],
       fun r x => by rw [T.map_smul, q.map_smul]⟩
    exact linear_descends q s hs hcomp (fun x hx => hker x hx)

end LinMap

structure QAlgebra where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : Rat → carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero

namespace QAlgebra
def toModule (A : QAlgebra) : QModule where
  carrier := A.carrier
  zero := A.zero
  add := A.add
  neg := A.neg
  smul := A.smul
  add_assoc := A.add_assoc
  add_comm := A.add_comm
  add_zero := A.add_zero
  add_neg := A.add_neg
end QAlgebra

structure AlgMap (A B : QAlgebra) where
  toFun : A.carrier → B.carrier
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_smul : ∀ (r : Rat) x, toFun (A.smul r x) = B.smul r (toFun x)
  map_mul : ∀ x y, toFun (A.mul x y) = B.mul (toFun x) (toFun y)
  map_one : toFun A.one = B.one

/-- Algebra descent: a kernel-respecting algebra map descends to an algebra
map.  Both hypotheses on `f` matter: if `f` is merely linear, the descended
map need not be multiplicative (take `q = id`; Python checker, control C7). -/
theorem algebra_descends {A B C : QAlgebra} (q : AlgMap A B)
    (s : B.carrier → A.carrier) (hs : ∀ y, q.toFun (s y) = y)
    (f : AlgMap A C)
    (hker : ∀ x, q.toFun x = B.zero → f.toFun x = C.zero) :
    ∃ g : AlgMap B C, ∀ x, f.toFun x = g.toFun (q.toFun x) := by
  have hres : ∀ x x', q.toFun x = q.toFun x' → f.toFun x = f.toFun x' :=
    LinMap.respects_of_kernel
      (M := A.toModule) (N := B.toModule) (U := C.toModule)
      ⟨q.toFun, q.map_add, q.map_smul⟩ ⟨f.toFun, f.map_add, f.map_smul⟩ hker
  refine ⟨⟨fun y => f.toFun (s y), ?_, ?_, ?_, ?_⟩,
    fun x => hres x (s (q.toFun x)) (by rw [hs])⟩
  · intro y₁ y₂
    rw [← f.map_add]
    apply hres
    rw [hs, q.map_add, hs, hs]
  · intro r y
    rw [← f.map_smul]
    apply hres
    rw [hs, q.map_smul, hs]
  · intro y₁ y₂
    rw [← f.map_mul]
    apply hres
    rw [hs, q.map_mul, hs, hs]
  · rw [← f.map_one]
    apply hres
    rw [hs, q.map_one]

/-! ## 4. Concrete `2×2` integer counterexamples and the sharp example -/

structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq

namespace Mat2
def mul (X Y : Mat2) : Mat2 where
  a := X.a * Y.a + X.b * Y.c
  b := X.a * Y.b + X.b * Y.d
  c := X.c * Y.a + X.d * Y.c
  d := X.c * Y.b + X.d * Y.d
def sub (X Y : Mat2) : Mat2 where
  a := X.a - Y.a
  b := X.b - Y.b
  c := X.c - Y.c
  d := X.d - Y.d
def zero : Mat2 := ⟨0, 0, 0, 0⟩
def one : Mat2 := ⟨1, 0, 0, 1⟩
/-- `P = diag(1,0)`. -/
def P : Mat2 := ⟨1, 0, 0, 0⟩
def Q : Mat2 := sub one P

/-- Sharp example blocks, `H = X`: `P H P = 0`, `P H Q = E₁₂`,
`Q H P = E₂₁`, Gram `(P H Q)(Q H P) = P`.  The analytic consequences
`D(t) = (cos t - 1) P`, `‖D(t)‖ = 1 - cos t` in operator, trace, and HS
norm (rank-one `P`, so all three coincide here — not in general), and
sharpness of the constant `1/2` are manuscript Example LPC-3 /
Proposition LPC-4, checked by exact series in Python, NOT proved here. -/
theorem sharp_example :
    mul (mul P ⟨0, 1, 1, 0⟩) P = zero
    ∧ mul (mul P ⟨0, 1, 1, 0⟩) Q = ⟨0, 1, 0, 0⟩
    ∧ mul (mul Q ⟨0, 1, 1, 0⟩) P = ⟨0, 0, 1, 0⟩
    ∧ mul (mul (mul P ⟨0, 1, 1, 0⟩) Q) (mul (mul Q ⟨0, 1, 1, 0⟩) P) = P := by
  decide

/-- Sum of squared entries (`‖·‖²_HS` for integer matrices). -/
def hs2 (X : Mat2) : Int := X.a * X.a + X.b * X.b + X.c * X.c + X.d * X.d
def trace (X : Mat2) : Int := X.a + X.d

/-- Sharp example Gram/HS witness: `tr((PHQ)(QHP)) = ‖QHP‖²_HS = 1 = ℓ²`
(rank one, so operator and HS leakage coincide in this example only). -/
theorem sharp_example_gram_hs :
    trace (mul (mul (mul P ⟨0, 1, 1, 0⟩) Q) (mul (mul Q ⟨0, 1, 1, 0⟩) P)) = 1
    ∧ hs2 (mul (mul Q ⟨0, 1, 1, 0⟩) P) = 1
    ∧ hs2 (mul (mul P ⟨0, 1, 1, 0⟩) Q) = 1 := by
  decide

/-- Without self-adjointness of `H`, invariance of `ran P` does not imply
invariance of `ran Q` or commutation: `H = E₁₂` has `Q H P = 0` but
`P H Q = E₁₂ ≠ 0` and `[P,H] = E₁₂ ≠ 0`. -/
theorem non_selfadjoint_counterexample :
    mul (mul Q ⟨0, 1, 0, 0⟩) P = zero
    ∧ mul (mul P ⟨0, 1, 0, 0⟩) Q ≠ zero
    ∧ sub (mul P ⟨0, 1, 0, 0⟩) (mul ⟨0, 1, 0, 0⟩ P) ≠ zero := by
  decide

/-- Without self-adjointness of `P` (oblique idempotent
`P = [[1,1],[0,0]]`), `Q H P = 0` does not imply `P H Q = 0` even for the
same `H = E₁₂`.  Here `ran P = span e₁` is `H`-invariant but the algebraic
complement `ran Q` is not. -/
theorem oblique_counterexample :
    mul (⟨1, 1, 0, 0⟩ : Mat2) ⟨1, 1, 0, 0⟩ = ⟨1, 1, 0, 0⟩
    ∧ mul (mul (sub one ⟨1, 1, 0, 0⟩) ⟨0, 1, 0, 0⟩) ⟨1, 1, 0, 0⟩ = zero
    ∧ mul (mul ⟨1, 1, 0, 0⟩ ⟨0, 1, 0, 0⟩) (sub one ⟨1, 1, 0, 0⟩) ≠ zero := by
  decide

end Mat2

#print axioms ProjStarRing.commute_iff_phq_zero
#print axioms ProjStarRing.ph_sq_p
#print axioms Descent.partial_descends_iff
#print axioms LinMap.linear_descends
#print axioms LinMap.operator_descends_iff
#print axioms algebra_descends
#print axioms Mat2.sharp_example_gram_hs
