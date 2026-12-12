/-
Observer QM — finite core lemmas (Rungs 0–6).
Self-contained Lean 4.35.0, Init only. No Mathlib imports, no custom
postulates, no `sorry`, no `Classical.choice`.

holds_on (Terms): exact finite statements below only.
Domain: `Nat` pairs for (a); `Int` pairs for (b); `Nat -> Nat` observers
on `{0,1,2}` for (c); explicit `Int` entries for (d); explicit 4-cycle
coboundary, squared CHSH ladder, and 16-scaled PR-box integer balance for (e).
Does NOT establish: any continuous Hilbert space, Born rule, Gleason
continuity, or continuum dynamics claim. Those are separate Terms.
-/

/-- (a) l1 norm on a pair, as a sum of coordinates. -/
def l1Pair (a b : Nat) : Nat :=
  a + b

/-- (a) Squared l2 norm on a pair. -/
def l2sqPair (a b : Nat) : Nat :=
  a * a + b * b

/-- (a) l1 is degree-1 homogeneous: scaling by 2 doubles it. -/
theorem l1_replica_scale (a b : Nat) :
    l1Pair (2 * a) (2 * b) = 2 * l1Pair a b := by
  simp [l1Pair]
  omega

/-- (a) l1 is disjointly additive over a concatenated pair. -/
theorem l1_replica_additive (a b c d : Nat) :
    l1Pair a b + l1Pair c d = a + b + c + d := by
  simp [l1Pair]
  omega

/-- (a) Squared l2 fails degree-1 scaling on (3,4):
    `l2sq (6,8) = 100`, while `2 * l2sq (3,4) = 50`. -/
theorem l2sq_scale_counterexample :
    l2sqPair (2 * 3) (2 * 4) ≠ 2 * l2sqPair 3 4 := by
  decide

/-- (b) Coordinatewise squared readout. -/
def readout (v : Int × Int) : Int × Int :=
  (v.1 ^ 2, v.2 ^ 2)

/-- (b) Integer Hadamard mixing. -/
def hadamard (v : Int × Int) : Int × Int :=
  (v.1 + v.2, v.1 - v.2)

/-- (b) The reports of (1,1) and (1,-1) collide. -/
theorem qm122_reports_collide :
    readout (1, 1) = readout (1, -1) := by
  decide

/-- (b) After mixing, the reports differ maximally. -/
theorem qm122_mixed_differ :
    readout (hadamard (1, 1)) = (4, 0) ∧
      readout (hadamard (1, -1)) = (0, 4) := by
  refine ⟨?_, ?_⟩ <;> decide

/-- (b) QM_122 non-descent: no post-processing `F` satisfies
    `readout (hadamard v) = F (readout v)` for every `v`. -/
theorem qm122_no_postprocessing :
    ¬ ∃ F : Int × Int → Int × Int,
      ∀ v, readout (hadamard v) = F (readout v) := by
  rintro ⟨F, hF⟩
  have h1 := hF (1, 1)
  have h2 := hF (1, -1)
  simp [readout, hadamard] at h1 h2
  have hcontra : ((4, 0) : Int × Int) = ((0, 4) : Int × Int) :=
    h1.trans h2.symm
  simp at hcontra

/-- (c) Observer A on {0,1,2}: fiber {1,2}. -/
def obsA (n : Nat) : Nat :=
  if n = 0 then 0 else 1

/-- (c) Observer B on {0,1,2}: fiber {0,1}. -/
def obsB (n : Nat) : Nat :=
  if n = 2 then 1 else 0

/-- (c) |S| = 3 zero-common-invariant pair: any `f` constant on
    every A-fiber and every B-fiber is constant on {0,1,2}. -/
theorem s3_no_common_invariant (f : Nat → Nat)
    (hA : ∀ x y, obsA x = obsA y → f x = f y)
    (hB : ∀ x y, obsB x = obsB y → f x = f y) :
    f 0 = f 1 ∧ f 1 = f 2 := by
  refine ⟨?_, ?_⟩
  · apply hB 0 1
    rfl
  · apply hA 1 2
    rfl

/-- (d) Finite commutator trace, 2x2, explicit entries.
    `trace (X * P) = trace (P * X)`, so the commutator trace is 0. -/
theorem finite_commutator_trace
    (x1 x2 x3 x4 p1 p2 p3 p4 : Int) :
    (x1 * p1 + x2 * p3) + (x3 * p2 + x4 * p4)
      = (p1 * x1 + p3 * x2) + (p2 * x3 + p4 * x4) := by
  have e1 : x1 * p1 = p1 * x1 := Int.mul_comm _ _
  have e2 : x2 * p3 = p3 * x2 := Int.mul_comm _ _
  have e3 : x3 * p2 = p2 * x3 := Int.mul_comm _ _
  have e4 : x4 * p4 = p4 * x4 := Int.mul_comm _ _
  omega

/-- (e) Explicit C_4 coboundary `d_0` on directed cycle 0->1->2->3->0. -/
def c4Coboundary (h0 h1 h2 h3 : Int) : Int × Int × Int × Int :=
  (h1 - h0, h2 - h1, h3 - h2, h0 - h3)

/-- (e) W05 C_4 coboundary identity: `(1,1,0,0) - (0,0,1,1) = d_0(0,1,2,1)`
    with divergence-free dual witness `(1,1,1,1)` pairing to `2`. -/
theorem c4_coboundary_same_class :
    c4Coboundary 0 1 2 1 = (1, 1, -1, -1) ∧
      (1 : Int) + 1 + 0 + 0 = 2 ∧
        (0 : Int) + 0 + 1 + 1 = 2 := by
  decide

/-- (e) W08 exact integer-squared CHSH ladder:
    `2^2 < (14/5)^2 < (2*sqrt 2)^2 < 4^2` cleared of denominators (`100 < 196 < 200 < 400`). -/
theorem chsh_ladder_squared_exact :
    (4 : Nat) * 25 < 14 * 14 ∧ 14 * 14 < 8 * 25 ∧ 8 * 25 < 16 * 25 := by
  decide

/-- (e) W09 16-scaled integer PR-box balance: weights `(+8, +8, +8, -8)`
    sum to `W = 16` with negative mass `N = 8` (`W = 2 * N`) and TV `32`. -/
theorem pr_box_scaled_16_tight :
    (8 : Int) + 8 + 8 + (-8) = 16 ∧
      (16 : Nat) = 2 * 8 ∧
        (8 : Nat) + 8 + 8 + 8 = 32 := by
  decide
