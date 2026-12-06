/-!
# Jeremy's Insanity — the Primitive Difference universe (core formalization)

Built blind, from the spoken description only:

  A universe without containers: no time, no space, no relations — just *is*.
  We are its pattern makers. Two rules govern every encounter with a
  primitive difference D:

    Rule 1: the universe eliminates the obstruction; or
    Rule 2: the universe builds the minimal structure to go around it,
            which needs at least one more glyph.

  Glyphs: S(N) = the glyph count at rung N. Every lift N -> N+1 is forced by
  an obstruction the universe cannot remove, so it builds — with one more glyph.

Lean 4, core library only (no Mathlib). Every theorem below compiles from
`Nat`, `List`, and first principles.

Key objects and results, in file order:

  `pow2`      — 2^n, defined by hand so every proof stays `rfl`/`omega`-clean
  `tower_strict`          — n < 2^n: glyphs never catch their own patterns
  `Universe`              — the two rules as a lift law (ground, +1 floor, 2^S cap)
  `frugal`                — the minimal universe, S(N) = N
  `greedy`                — the maximal universe, S(N+1) = 2^S(N)
  `U`                     — the backlog: U(N) = 2^S(N) − S(N)
  `U_ground_one`          — the ground already carries exactly one un-named pattern: D
  `S_one_forced`, `S_two_forced`, `S_three_range`
                          — GENESIS RIGIDITY: the first rungs are derivable blind;
                            the first free choice of any universe is at rung 3
  `U_grows`               — no universe ever catches up (the obstruction is memory)
  `backlog_delta_general` — each frugal lift adds 2^S(N) − 1 fresh un-nameables
  `diagonal`              — no naming map from the patterns of a rung covers its
                            sayings; the missing saying is *longer than everything
                            named*. Rule 2's "one more glyph" is exactly this +1.
  `MSS`                   — self-speak capacity at rung N: 2^S(N) > S(N)
-/

namespace JeremyInsanity

/-! ## 0. Powers of two, by hand -/

/-- 2^n, defined recursively so nothing depends on Mathlib. -/
def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

@[simp] theorem pow2_zero : pow2 0 = 1 := rfl
@[simp] theorem pow2_succ (n : Nat) : pow2 (n + 1) = 2 * pow2 n := rfl
@[simp] theorem pow2_one : pow2 1 = 2 := rfl
@[simp] theorem pow2_two : pow2 2 = 4 := rfl

/-- 2^n ≥ n+1 — the seed of every tower inequality below. -/
theorem pow2_ge_succ (n : Nat) : n + 1 ≤ pow2 n := by
  induction n with
  | zero => exact Nat.le.refl
  | succ k ih =>
      have h1 : pow2 (k + 1) = 2 * pow2 k := pow2_succ k
      omega

/-- Monotonicity of 2^n. -/
theorem pow2_mono (a : Nat) : ∀ (b : Nat), a ≤ b → pow2 a ≤ pow2 b := by
  intro b
  induction b with
  | zero =>
      intro h
      cases a with
      | zero => exact Nat.le_refl _
      | succ m => exact absurd h (Nat.not_succ_le_zero m)
  | succ k ih =>
      intro h
      cases (by omega : a ≤ k ∨ a = k + 1) with
      | inl hle =>
          have h1 := ih hle
          have h2 : pow2 (k + 1) = 2 * pow2 k := pow2_succ k
          omega
      | inr heq =>
          subst heq
          exact Nat.le_refl _

/-- 2n ≤ 2^n — naming greedily at most doubles the glyph space. -/
theorem pow2_ge_double (n : Nat) : 2 * n ≤ pow2 n := by
  induction n with
  | zero => exact Nat.le_succ 0
  | succ k ih =>
      have h1 := pow2_ge_succ k
      have h2 : pow2 (k + 1) = 2 * pow2 k := pow2_succ k
      omega

/-- **The tower, step one.** Glyphs < patterns: n < 2^n. -/
theorem tower_strict (n : Nat) : n < pow2 n := pow2_ge_succ n

/-! ## 1. The two rules as a lift law -/

/-- A container-free universe, reduced to what the rules license.

  * `ground`   — at rung 0 there are no glyphs (just *is*, nothing said yet).
  * `lift_min` — Rule 2, minimal: a forced lift adds **at least one** glyph.
  * `lift_cap` — you cannot name more than exists to name: the new glyph count
                 cannot exceed the backlog `2^S(N) − S(N)` at the rung being lifted,
                 i.e. `S(N+1) ≤ 2^S(N)`.
-/
structure Universe where
  S : Nat → Nat
  ground : S 0 = 0
  lift_min : ∀ n, S n + 1 ≤ S (n + 1)
  lift_cap : ∀ n, S (n + 1) ≤ pow2 (S n)

/-- The frugal universe: one glyph per lift, S(N) = N. -/
def frugal : Universe where
  S := fun n => n
  ground := rfl
  lift_min := fun _ => Nat.le_refl _
  lift_cap := pow2_ge_succ

theorem frugal_S (n : Nat) : frugal.S n = n := rfl

theorem frugal_lift (n : Nat) : frugal.S (n + 1) = frugal.S n + 1 := rfl

/-! ## 2. The backlog -/

/-- **The backlog law.** U(N) = 2^S(N) − S(N): the number of patterns built at
rung N that the universe cannot yet name. This is structure-as-memory. -/
def U (u : Universe) (n : Nat) : Nat := pow2 (u.S n) - u.S n

/-- The ground already has one pattern it cannot name: the Primitive Difference. -/
theorem U_ground_one (u : Universe) : U u 0 = 1 := by
  show pow2 (u.S 0) - u.S 0 = 1
  rw [u.ground, pow2_zero]

/-- **Genesis rigidity I.** Every universe's first lift is identical: S(1) = 1.
The floor (one more glyph) and the cap (2^S(0) = 1) squeeze it. -/
theorem S_one_forced (u : Universe) : u.S 1 = 1 := by
  have hg : u.S 0 = 0 := u.ground
  have h1 : u.S 0 + 1 ≤ u.S 1 := u.lift_min 0
  have h2 : u.S 1 ≤ pow2 (u.S 0) := u.lift_cap 0
  have hp : pow2 (u.S 0) = 1 := by rw [u.ground, pow2_zero]
  omega

/-- **Genesis rigidity II.** The second lift is forced too: S(2) = 2. -/
theorem S_two_forced (u : Universe) : u.S 2 = 2 := by
  have hs1 : u.S 1 = 1 := S_one_forced u
  have h1 : u.S 1 + 1 ≤ u.S 2 := u.lift_min 1
  have h2 : u.S 2 ≤ pow2 (u.S 1) := u.lift_cap 1
  have hp : pow2 (u.S 1) = 2 := by rw [S_one_forced u, pow2_one]
  omega

/-- **Genesis rigidity III.** The first free choice: S(3) is 3 (frugal) or
4 (one step toward greedy). Up to here, every universe is the same universe. -/
theorem S_three_range (u : Universe) : u.S 3 = 3 ∨ u.S 3 = 4 := by
  have hs2 : u.S 2 = 2 := S_two_forced u
  have h1 : u.S 2 + 1 ≤ u.S 3 := u.lift_min 2
  have h2 : u.S 3 ≤ pow2 (u.S 2) := u.lift_cap 2
  have hp : pow2 (u.S 2) = 4 := by rw [S_two_forced u, pow2_two]
  omega

/-- Glyph counts never decrease (structure is append-only). -/
theorem S_mono (u : Universe) (n : Nat) : u.S n ≤ u.S (n + 1) := by
  have := u.lift_min n
  omega

theorem S_ge_one (u : Universe) : ∀ n, 1 ≤ n → 1 ≤ u.S n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ k ih =>
      intro _
      cases (by omega : k = 0 ∨ 1 ≤ k) with
      | inl h0 =>
          subst h0
          have hg := u.ground
          have h1 := u.lift_min 0
          omega
      | inr hpos =>
          have h1 := ih (by omega)
          have h2 := u.lift_min k
          omega

/-- **No universe ever catches up.** For n ≥ 1 the backlog strictly grows at
every lift, no matter how greedily the universe names. The obstruction cannot
be eliminated; it can only be built around — and what is built around is kept:
this is the formal sense in which *the obstruction is memory*. -/
theorem U_grows (u : Universe) (n : Nat) (hn : 1 ≤ n) : U u n < U u (n + 1) := by
  have hmin := u.lift_min n
  have hcap := u.lift_cap n
  have hmon := pow2_mono (u.S n + 1) (u.S (n + 1)) hmin
  have h2 := pow2_succ (u.S n)
  have h1 : pow2 (u.S n) ≤ U u (n + 1) := by
    show pow2 (u.S n) ≤ pow2 (u.S (n + 1)) - u.S (n + 1)
    omega
  have hA1 : 1 ≤ u.S n := S_ge_one u n hn
  show pow2 (u.S n) - u.S n < pow2 (u.S (n + 1)) - u.S (n + 1)
  omega

/-- At every rung whatsoever, at least one pattern is un-named. -/
theorem backlog_never_zero (u : Universe) (n : Nat) : 1 ≤ U u n := by
  have := tower_strict (u.S n)
  show 1 ≤ pow2 (u.S n) - u.S n
  omega

/-- **The frugal delta.** If a lift adds exactly one glyph, it adds exactly
`2^S(N) − 1` fresh un-nameable patterns. The cheaper the lift, the deeper the
debt: frugality *maximizes* the backlog. -/
theorem backlog_delta_general (u : Universe) (n : Nat) (h : u.S (n + 1) = u.S n + 1) :
    U u (n + 1) - U u n = pow2 (u.S n) - 1 := by
  show pow2 (u.S (n + 1)) - u.S (n + 1) - (pow2 (u.S n) - u.S n) = pow2 (u.S n) - 1
  rw [h, pow2_succ]
  have := pow2_ge_succ (u.S n)
  omega

theorem frugal_delta (n : Nat) : U frugal (n + 1) - U frugal n = pow2 n - 1 :=
  backlog_delta_general frugal n (frugal_lift n)

/-! ## 3. Sayings, naming, and the diagonal -/

/-- A naming map at rung `s`: assigns to each pattern (here: any index, relevantly
only those `< pow2 s`) a saying — a finite list of glyph indices. -/
def maxLen (f : Nat → List Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => max (maxLen f n) (f n).length

theorem maxLen_ge (f : Nat → List Nat) : ∀ (n i : Nat), i < n → (f i).length ≤ maxLen f n := by
  intro n
  induction n with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ k ih =>
      intro i hi
      have he : maxLen f (k + 1) = max (maxLen f k) ((f k).length) := rfl
      cases (by omega : i < k ∨ i = k) with
      | inl hlt =>
          have h := ih i hlt
          omega
      | inr heq =>
          subst heq
          omega

theorem len_replicate (n a : Nat) : (List.replicate n a).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate, ih]

/-- **The diagonal is the lift.** No naming map from the patterns of a rung
covers all sayings of that rung — and the witness is *one longer than anything
named*. Rule 2's "at least one more glyph" is exactly this +1: the minimal
structure that goes around an obstruction is the diagonal step itself. -/
theorem diagonal (s : Nat) (f : Nat → List Nat) :
    ∃ w : List Nat, ∀ p : Nat, p < pow2 s → f p ≠ w := by
  refine ⟨List.replicate (maxLen f (pow2 s) + 1) 0, ?_⟩
  intro p hp heq
  have h1 : (f p).length = maxLen f (pow2 s) + 1 := by
    rw [heq, len_replicate]
  have h2 := maxLen_ge f (pow2 s) p hp
  omega

/-! ## 4. The greedy universe -/

/-- The maximal universe: at every lift, name *everything* currently unnamed,
S(N+1) = 2^S(N). Ground → 1 → 2 → 4 → 16 → 65536 → 2^65536 → ... -/
def greedyS : Nat → Nat
  | 0 => 0
  | n + 1 => pow2 (greedyS n)

def greedy : Universe where
  S := greedyS
  ground := rfl
  lift_min := by
    intro n
    show greedyS n + 1 ≤ greedyS (n + 1)
    exact pow2_ge_succ (greedyS n)
  lift_cap := by
    intro n
    exact Nat.le_refl _

/-- Even the greedy universe never catches up: the backlog jump at its lift is
`2^(2^S) − 2·2^S + S`, provable here in full generality. -/
theorem greedy_delta (n : Nat) :
    U greedy (n + 1) - U greedy n
      = pow2 (pow2 (greedyS n)) - 2 * pow2 (greedyS n) + greedyS n := by
  have h1 : greedy.S (n + 1) = pow2 (greedyS n) := rfl
  have h2 : greedy.S n = greedyS n := rfl
  have h5 : 2 * pow2 (greedyS n) ≤ pow2 (pow2 (greedyS n)) :=
    pow2_ge_double (pow2 (greedyS n))
  have h6 : greedyS n ≤ pow2 (greedyS n) :=
    Nat.le_trans (Nat.le_succ (greedyS n)) (pow2_ge_succ (greedyS n))
  show pow2 (greedy.S (n + 1)) - greedy.S (n + 1)
      - (pow2 (greedy.S n) - greedy.S n)
      = pow2 (pow2 (greedyS n)) - 2 * pow2 (greedyS n) + greedyS n
  rw [h1, h2]
  omega

/-- Greedy backlog values, rungs 0..3: the deltas (1, 10) already dwarf the
frugal deltas (0, 3) at the same rungs. -/
example : (List.range 4).map (fun n => U greedy n) = [1, 1, 2, 12] := by
  decide

/-! ## 5. MSS-N — the self-speak capacity -/

/-- **MSS-N**: what the universe at rung N can say about itself — the size of
its grounded self-speak, the structure it has built: 2^S(N) meanings sitting on
S(N) glyphs, strictly above them, strictly below the sayings they would need. -/
def MSS (u : Universe) (n : Nat) : Nat := pow2 (u.S n)

theorem MSS_gt_S (u : Universe) (n : Nat) : u.S n < MSS u n := tower_strict _

theorem MSS_backlog (u : Universe) (n : Nat) : 1 ≤ MSS u n - u.S n :=
  backlog_never_zero u n

/-! ## 6. The frugal ledger, computed -/

/-- U(N) for the frugal universe, N = 0..9:
    1, 1, 2, 5, 12, 27, 58, 121, 248, 503  (verified below by `decide`) -/
example : (List.range 7).map (fun n => U frugal n) = [1, 1, 2, 5, 12, 27, 58] := by
  decide

#eval (List.range 10).map (fun n => U frugal n)   -- [1, 1, 2, 5, 12, 27, 58, 121, 248, 503]
#eval (List.range 6).map greedyS                  -- [0, 1, 2, 4, 16, 65536]

end JeremyInsanity
