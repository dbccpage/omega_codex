/-!
# Completion-relative obstruction: a 2-adic thread with no integer lift, and the stagewise moving-witness equivalence

Source: LGGR (github.com/dbccpage/local_green_global_red_lggr) at revision
`0b026fac77076df047bcc77f2dfd6533d9e91f11`, file
`papers/040_lggr_iv_finite_presentations_completion_relative/lean4/core.lean`
(`x`, `finite_stage_identity`, `thread_compatibility`, `no_integral_global_solution`,
`FinDesc`, `finite_stage_collision_iff`, `finite_notFinDesc_iff_collisions`) and the claim
ledger of the same folder (claim P1). This module is a Lean 4.33 core-only
reconstruction written from the statements, not a copy.

Layer: structural obstruction. Every finite stage of the congruence `3 z + 1 = 0 mod 2^n`
has an integer solution and the stage solutions are compatible, yet no single integer
solves all stages. The second half is the same shape for finite descent: a defect fails
to descend through every stage exactly when every stage has a colliding pair. The module
is not a statement about the 2-adic limit, not an operational specification and not a
performed witnessing.

Content. `thread_identity` states `3 * x n + 1 = (-2)^n` for the thread
`x n = -(sum_{k<n} (-2)^k)` (`x_eq_neg_sum` ties the recursion to the sum).
`stage_solvable` states `2^n | 3 * x n + 1`; `stage_compatible` states
`2^n | x (n+1) - x n`. `no_integral_solution` states that for every integer `z` there is
an `n` with `2^n` not dividing `3 z + 1`; the argument is that `3 z + 1` is nonzero and
`2^n > n`. `local_solvable_global_unsolvable` combines the three. For finite descent,
`stage_factors_iff` states, for a complete list `xs` of states, that a defect `D` factors
through a stage map exactly when no pair in `xs` collides at that stage; the decoder
(`decode`) is built by search over `xs` with a default output `y0`.
`moving_witness_below` states, for finitely many stages `i < m`, that `D` descends
through no stage below `m` exactly when every stage below `m` has a collision;
`moving_witness_all` is the legacy form over every `i : Nat`.

Comparison with Omega. `RefinementFactorization.separated_fiber_refutes_factorization`
is the one-stage form of the collision direction; it is cited, not imported.

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* Int carrier: the thread and the congruences live on `Int`; the 2-adic limit `-1/3`
  and any completion are prose and are not constructed here.
* Complete enumeration `xs`: a hypothesis `complete : forall x, x in xs`.
* Default output `y0`: an element of the target type, used off the image of a stage.
* `DecidableEq` on the target type `Y`, used to read "no collision" as agreement.
* Nat-coded stages: a stage is a map `X -> Nat`.
* Stage bound: finitely many stages are the indices `i < m` for a given `m : Nat`.

Restated. Legacy `FinDesc` ranges over all `i : Nat`; that form is `moving_witness_all`
and the bounded form `moving_witness_below` is added. The legacy statements carry the
same completeness, default and decidability admissions. The legacy `thread_compatibility`
is stated here as `2^n | x (n+1) - x n`.

Left out: the 2-adic limit `-1/3` itself (completion is prose); claim P1, that local-stage
or completion solvability does not settle solvability on the original carrier, as a
general principle (documentation, not Lean work here); the sign-sequence lemmas of the
legacy file. Legacy results not carried: `not_FinDesc_iff` (unfolding of the definition,
absorbed into `moving_witness_all`), `stage_collision_witness` (carried here as
`collision_blocks_factor`), `reflection_descent_criterion` (an `rfl` restatement of its
definition), `finite_chain_limit_nonempty` and `overlap_dual_residual` (other topics:
pulled-back threads and overlap duals; not part of this slice).

Negative fixtures. `shifted_equation_has_solution`: the congruence `2^n | 3 z + 3` has the
integer solution `z = -1` for every `n`, so `no_integral_solution` is about the equation
`3 z + 1`. The finite-descent fixtures live on the carrier `Fin 4` with the complete list
`finStates` (`fin_states_complete`, decided and used): `small_descent_stage_zero` (the stage
`s` has no collision in the list and `D s = s % 2` factors through it),
`small_descent_stage_one` (the stage `s / 2` collides), `all_stages_collide_not_descent`
(every stage `s / 2`, so no finite descent, via `moving_witness_all`).
`incomplete_list_needs_complete`: with `xs = [0]` there is no collision inside `xs` but `D`
does not factor, so the completeness hypothesis is needed.

No minimum or bound is claimed.
-/

namespace WitnessedDifference.CompletionRelativeObstruction

/-- The thread: `x 0 = 0`, `x (n+1) = x n - (-2)^n`. -/
def x : Nat → Int
  | 0 => 0
  | n + 1 => x n - (-2 : Int) ^ n

/-- Partial geometric sum of `(-2)^k` over `k < n`, as a left fold. -/
def geoSum (n : Nat) : Int :=
  (List.range n).foldl (fun a k => a + (-2 : Int) ^ k) 0

theorem x_eq_neg_sum (n : Nat) : x n = -geoSum n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold geoSum at *
    rw [List.range_succ, List.foldl_append]
    simp only [x, ih, List.foldl_cons, List.foldl_nil]
    omega

theorem thread_identity (n : Nat) : 3 * x n + 1 = (-2 : Int) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [x]
    rw [Int.pow_succ]
    omega

theorem two_pow_dvd_neg_two_pow (n : Nat) : (2 : Int) ^ n ∣ (-2 : Int) ^ n := by
  induction n with
  | zero => exact ⟨1, rfl⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨-c, ?_⟩
    rw [Int.pow_succ, Int.pow_succ, hc]
    generalize (2 : Int) ^ n = t
    rw [Int.mul_neg, Int.mul_neg, Int.mul_assoc, Int.mul_comm c 2, Int.mul_assoc]

theorem stage_solvable (n : Nat) : (2 : Int) ^ n ∣ 3 * x n + 1 := by
  rw [thread_identity]
  exact two_pow_dvd_neg_two_pow n

theorem stage_compatible (n : Nat) : (2 : Int) ^ n ∣ x (n + 1) - x n := by
  have h : x (n + 1) - x n = -((-2 : Int) ^ n) := by simp only [x]; omega
  rw [h]
  exact Int.dvd_neg.mpr (two_pow_dvd_neg_two_pow n)

theorem no_integral_solution (z : Int) : ∃ n : Nat, ¬ ((2 : Int) ^ n ∣ 3 * z + 1) := by
  have hne : 3 * z + 1 ≠ 0 := by omega
  refine ⟨(3 * z + 1).natAbs, fun h => ?_⟩
  have h1 := Int.natAbs_dvd_natAbs.mpr h
  have h2 : ((2 : Int) ^ (3 * z + 1).natAbs).natAbs = 2 ^ (3 * z + 1).natAbs := by
    rw [Int.natAbs_pow]; rfl
  rw [h2] at h1
  have hpos : 0 < (3 * z + 1).natAbs := by omega
  have h3 := Nat.le_of_dvd hpos h1
  have h4 := Nat.lt_two_pow_self (n := (3 * z + 1).natAbs)
  omega

theorem local_solvable_global_unsolvable :
    (∀ n : Nat, ∃ w : Int, (2 : Int) ^ n ∣ 3 * w + 1) ∧
    (∀ n : Nat, (2 : Int) ^ n ∣ x (n + 1) - x n) ∧
    (∀ z : Int, ∃ n : Nat, ¬ ((2 : Int) ^ n ∣ 3 * z + 1)) :=
  ⟨fun n => ⟨x n, stage_solvable n⟩, stage_compatible, no_integral_solution⟩

theorem shifted_equation_has_solution :
    ∃ z : Int, ∀ n : Nat, (2 : Int) ^ n ∣ 3 * z + 3 := by
  refine ⟨-1, fun n => ?_⟩
  exact ⟨0, by omega⟩

/-! ### Finite descent and the moving witness -/

/-- Descent through the single stage map `p`: `D` factors through `p`. -/
def Factors {X Y : Type} (p : X → Nat) (D : X → Y) : Prop :=
  ∃ d : Nat → Y, ∀ s : X, D s = d (p s)

/-- Descent through some stage `i < m`. -/
def DescBelow {X Y : Type} (m : Nat) (proj : Nat → X → Nat) (D : X → Y) : Prop :=
  ∃ i : Nat, i < m ∧ Factors (proj i) D

/-- Descent through some stage `i : Nat`. -/
def FinDesc {X Y : Type} (proj : Nat → X → Nat) (D : X → Y) : Prop :=
  ∃ i : Nat, Factors (proj i) D

/-- Decoder built by search over a state list: the output of the first state whose
stage value is `n`, and `y0` when there is none. -/
def decode {X Y : Type} (p : X → Nat) (D : X → Y) (y0 : Y) : List X → Nat → Y
  | [], _ => y0
  | s :: r, n => if p s = n then D s else decode p D y0 r n

/-- First element of a list colliding with `a` at stage `p`. -/
def findIn {X Y : Type} [DecidableEq Y] (p : X → Nat) (D : X → Y) (a : X) :
    List X → Option X
  | [] => none
  | b :: r => if p a = p b ∧ ¬ D a = D b then some b else findIn p D a r

/-- First colliding pair with first component in the first list, second in the second. -/
def firstCol {X Y : Type} [DecidableEq Y] (p : X → Nat) (D : X → Y) (ys : List X) :
    List X → Option (X × X)
  | [] => none
  | a :: r =>
    match findIn p D a ys with
    | some b => some (a, b)
    | none => firstCol p D ys r

theorem findIn_some {X Y : Type} [DecidableEq Y] (p : X → Nat) (D : X → Y) (a b : X) :
    ∀ l : List X, findIn p D a l = some b →
      b ∈ l ∧ p a = p b ∧ D a ≠ D b := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons c r ih =>
    intro h
    unfold findIn at h
    by_cases hc : p a = p c ∧ ¬ D a = D c
    · rw [if_pos hc] at h
      cases h
      exact ⟨List.mem_cons_self, hc.1, hc.2⟩
    · rw [if_neg hc] at h
      have := ih h
      exact ⟨List.mem_cons_of_mem _ this.1, this.2.1, this.2.2⟩

theorem findIn_none {X Y : Type} [DecidableEq Y] (p : X → Nat) (D : X → Y) (a : X) :
    ∀ l : List X, findIn p D a l = none → ∀ b, b ∈ l → p a = p b → D a = D b := by
  intro l
  induction l with
  | nil => intro _ b hb; cases hb
  | cons c r ih =>
    intro h b hb hp
    unfold findIn at h
    by_cases hc : p a = p c ∧ ¬ D a = D c
    · rw [if_pos hc] at h; cases h
    · rw [if_neg hc] at h
      cases List.mem_cons.mp hb with
      | inl e =>
        subst e
        exact Decidable.byContradiction fun hn => hc ⟨hp, hn⟩
      | inr e => exact ih h b e hp

theorem firstCol_some {X Y : Type} [DecidableEq Y] (p : X → Nat) (D : X → Y) (ys : List X)
    (a b : X) : ∀ l : List X, firstCol p D ys l = some (a, b) →
      a ∈ l ∧ b ∈ ys ∧ p a = p b ∧ D a ≠ D b := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons c r ih =>
    intro h
    unfold firstCol at h
    match hf : findIn p D c ys with
    | some e =>
      rw [hf] at h
      cases h
      have := findIn_some p D a b ys hf
      exact ⟨List.mem_cons_self, this⟩
    | none =>
      rw [hf] at h
      have := ih h
      exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩

theorem firstCol_none {X Y : Type} [DecidableEq Y] (p : X → Nat) (D : X → Y) (ys : List X) :
    ∀ l : List X, firstCol p D ys l = none →
      ∀ a, a ∈ l → ∀ b, b ∈ ys → p a = p b → D a = D b := by
  intro l
  induction l with
  | nil => intro _ a ha; cases ha
  | cons c r ih =>
    intro h a ha b hb hp
    unfold firstCol at h
    match hf : findIn p D c ys with
    | some e => rw [hf] at h; cases h
    | none =>
      rw [hf] at h
      cases List.mem_cons.mp ha with
      | inl e => subst e; exact findIn_none p D a ys hf b hb hp
      | inr e => exact ih h a e b hb hp

theorem decode_agrees {X Y : Type} (p : X → Nat) (D : X → Y) (y0 : Y)
    (ok : ∀ a b : X, p a = p b → D a = D b) (s : X) :
    ∀ l : List X, s ∈ l → decode p D y0 l (p s) = D s := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons c r ih =>
    intro h
    unfold decode
    by_cases hc : p c = p s
    · rw [if_pos hc]; exact ok c s hc
    · rw [if_neg hc]
      cases List.mem_cons.mp h with
      | inl e => subst e; exact absurd rfl hc
      | inr e => exact ih e

/-- On a complete list, `D` factors through the stage `p` iff no pair of the list collides
at `p`. -/
theorem stage_factors_iff {X Y : Type} [DecidableEq Y] (xs : List X) (y0 : Y)
    (p : X → Nat) (D : X → Y) (complete : ∀ s : X, s ∈ xs) :
    ¬ Factors p D ↔ ∃ a b : X, a ∈ xs ∧ b ∈ xs ∧ p a = p b ∧ D a ≠ D b := by
  constructor
  · intro hn
    match hf : firstCol p D xs xs with
    | some (a, b) =>
      have := firstCol_some p D xs a b xs hf
      exact ⟨a, b, this.1, this.2.1, this.2.2⟩
    | none =>
      refine absurd ⟨decode p D y0 xs, fun s => ?_⟩ hn
      have ok : ∀ a b : X, p a = p b → D a = D b :=
        fun a b hp => firstCol_none p D xs xs hf a (complete a) b (complete b) hp
      exact (decode_agrees p D y0 ok s xs (complete s)).symm
  · intro ⟨a, b, _, _, hp, hD⟩ ⟨d, hd⟩
    exact hD (by rw [hd a, hd b, hp])

theorem moving_witness_below {X Y : Type} [DecidableEq Y] (xs : List X) (y0 : Y)
    (m : Nat) (proj : Nat → X → Nat) (D : X → Y) (complete : ∀ s : X, s ∈ xs) :
    ¬ DescBelow m proj D ↔
      ∀ i : Nat, i < m → ∃ a b : X, a ∈ xs ∧ b ∈ xs ∧ proj i a = proj i b ∧ D a ≠ D b := by
  constructor
  · intro h i hi
    exact (stage_factors_iff xs y0 (proj i) D complete).mp fun hf => h ⟨i, hi, hf⟩
  · intro h ⟨i, hi, hf⟩
    exact (stage_factors_iff xs y0 (proj i) D complete).mpr (h i hi) hf

theorem moving_witness_all {X Y : Type} [DecidableEq Y] (xs : List X) (y0 : Y)
    (proj : Nat → X → Nat) (D : X → Y) (complete : ∀ s : X, s ∈ xs) :
    ¬ FinDesc proj D ↔
      ∀ i : Nat, ∃ a b : X, a ∈ xs ∧ b ∈ xs ∧ proj i a = proj i b ∧ D a ≠ D b := by
  constructor
  · intro h i
    exact (stage_factors_iff xs y0 (proj i) D complete).mp fun hf => h ⟨i, hf⟩
  · intro h ⟨i, hf⟩
    exact (stage_factors_iff xs y0 (proj i) D complete).mpr (h i) hf

/-! ### Fixtures -/

/-- The four states of `Fin 4` as a list. -/
def finStates : List (Fin 4) := [0, 1, 2, 3]

/-- The list is complete on the carrier `Fin 4`; the fixtures below use it. -/
theorem fin_states_complete : ∀ s : Fin 4, s ∈ finStates := by decide

/-- A collision blocks factorization on any carrier: no completeness, default or
decidability is needed. -/
theorem collision_blocks_factor {X Y : Type} (p : X → Nat) (D : X → Y)
    (h : ∃ a b : X, p a = p b ∧ D a ≠ D b) : ¬ Factors p D := by
  intro ⟨d, hd⟩
  obtain ⟨a, b, hp, hD⟩ := h
  exact hD (by rw [hd a, hd b, hp])

/-- On `Fin 4` with `D s = s % 2`, the stage `s` has no collision in `finStates` and `D`
factors through it (the factorization half is stated directly). -/
theorem small_descent_stage_zero :
    (¬ ∃ a b : Fin 4, a ∈ finStates ∧ b ∈ finStates ∧ a.val = b.val ∧
        a.val % 2 ≠ b.val % 2) ∧
    Factors (fun s : Fin 4 => s.val) (fun s : Fin 4 => s.val % 2) := by
  refine ⟨?_, ⟨fun n => n % 2, fun _ => rfl⟩⟩
  decide

/-- On `Fin 4`, the stage `s / 2` collides. -/
theorem small_descent_stage_one :
    ∃ a b : Fin 4, a ∈ finStates ∧ b ∈ finStates ∧ a.val / 2 = b.val / 2 ∧
      a.val % 2 ≠ b.val % 2 :=
  ⟨0, 1, by decide, by decide, by decide, by decide⟩

/-- With every stage `s / 2` on `Fin 4`, `D s = s % 2` has no finite descent. The
completeness hypothesis of `moving_witness_all` is discharged by `fin_states_complete`. -/
theorem all_stages_collide_not_descent :
    ¬ FinDesc (fun (_ : Nat) (s : Fin 4) => s.val / 2) (fun s : Fin 4 => s.val % 2) :=
  (moving_witness_all finStates 0 (fun (_ : Nat) (s : Fin 4) => s.val / 2)
    (fun s : Fin 4 => s.val % 2) fin_states_complete).mpr fun _ => small_descent_stage_one

theorem incomplete_list_needs_complete :
    (¬ ∃ a b : Nat, a ∈ [0] ∧ b ∈ [0] ∧ (fun _ : Nat => 0) a = (fun _ : Nat => 0) b ∧
        (fun s : Nat => s) a ≠ (fun s : Nat => s) b) ∧
    ¬ Factors (fun _ : Nat => 0) (fun s : Nat => s) := by
  refine ⟨?_, ?_⟩
  · intro ⟨a, b, ha, hb, _, hne⟩
    have ha' : a = 0 := by simpa using ha
    have hb' : b = 0 := by simpa using hb
    exact hne (by rw [ha', hb'])
  · intro ⟨d, hd⟩
    have h0 : (0 : Nat) = d 0 := hd 0
    have h1 : (1 : Nat) = d 0 := hd 1
    have : (0 : Nat) = 1 := by rw [h0, h1]
    cases this

end WitnessedDifference.CompletionRelativeObstruction
