import WitnessedDifference.CausalOrder
import WitnessedDifference.MyrheimMeyer

/-!
# Lorentz boost obstruction, box escape, grid sprinkling moments, and random 2D order (`DER-15030..15033`)

Core-only Lean 4.33.0 module importing `WitnessedDifference.CausalOrder` and
`WitnessedDifference.MyrheimMeyer` (scalar field `WitnessedDifference.FiniteHermitianization.Q`,
zero Mathlib, zero floats, zero `Classical.choice`, zero proof placeholders, zero compiler-trusted decide;
every exported declaration depends at most on `{propext, Quot.sound}`).

## Explicit Coordinate Convention (Carried on Every Theorem)

Throughout this module, `Event := Q × Q` from `WitnessedDifference.CausalOrder` uses
**`(t, x)` coordinates** (`e.1 = t`, `e.2 = x`) with boost action
`boostEvent a b e = boost a b e.1 e.2 = (a * e.1 - b * e.2, a * e.2 - b * e.1)`,
normalization `Normalized a b := a * a - b * b = 1`, and Doppler factor `doppler a b = a + b`.
Null (lightcone) coordinates are `uCoord e = e.1 - e.2` (`u = t - x`) and
`vCoord e = e.1 + e.2` (`v = t + x`), with inverse `nullToEvent u v = ((u + v) / 2, (v - u) / 2)`.
By `CausalOrder.boost_lightcone_scale`, `u` scales by `k = a + b` and `v` scales by `k⁻¹ = a - b`.
In particular, `threeFifthsBoost` (`(a, b) = (5/4, 3/4)`, `doppler = 2`) sends:
- `(1, 0)` (in `(t, x)`, i.e. `(u, v) = (1, 1)`) to `(5/4, -3/4)`, and
- `(1, 1)` (in `(t, x)`, i.e. `(u, v) = (0, 2)`) to `(1/2, 1/2)`.

## Main Results

1. **`DER-15030` (Finite boost-closure negative, explicit `(t, x)` coordinates):**
   For `Normalized a b` with `0 < doppler a b` and `doppler a b ≠ 1`, every finite forward-closed
   list `S : List Event` (`∀ e ∈ S, boostEvent a b e ∈ S`) satisfies `∀ e ∈ S, e = (0, 0)`
   (`finite_boost_closed_subset_origin`). This applies to embedded rational event lists, not
   abstract finite poset automorphisms.

2. **`DER-15031` (Ray-dependent box escape & exact `2^(m+1)` lattice denominator, explicit `(t, x)` coordinates with `(u, v)` correspondence):**
   * Expanding `u`-ray (`uCoord e ≠ 0`, `k = doppler a b > 1`, `R > 0`): `|t_m| + |x_m| > R` for
     every `m ≥ qFloorNat (R / (|uCoord e| * (k - 1))) + 1` (`expanding_u_ray_box_escape`).
   * Contracting null-ray countermodel (`e = (1, 1)` in `(t, x)`, i.e. `(u, v) = (0, 2)`):
     `iterBoost (5/4) (3/4) (1, 1) m = (1 / 2^m, 1 / 2^m)` stays inside `|t| + |x| ≤ 2` for every
     `m`, while the inverse boost `(5/4, -3/4)` escapes along `v = 2` (`contracting_null_ray_countermodel`,
     `inverse_boost_v_ray_box_escape`).
   * Lattice non-preservation and exact reduced denominator `2^(m+1)`:
     `(boostEvent (5/4) (3/4) (a, 0)).1 = (5/4) * a ∉ a Z` for every `a > 0`
     (`lattice_one_step_not_integer_multiple`), and for every `m ≥ 1` on `e = (1, 0)` (in `(t, x)`,
     i.e. `(u, v) = (1, 1)`), `iterBoost (5/4) (3/4) (1, 0) m = ((2^(2m) + 1) / 2^(m+1), (1 - 2^(2m)) / 2^(m+1))`
     with odd numerators, `gcd = 1`, and divisibility `2^(m+1) ∣ d` for every positive integer
     denominator `d` representing either coordinate (`threeFifths_iter_unit_timelike_exact`).

3. **`DER-15032` (Uniform `A × B` grid sprinkling U-statistic moments):**
   Declared chosen term: equal tuple weights `(A * B)^(-N)` on `(Fin A × Fin B)^N` with distinct
   weakly coordinate-ordered site pairs (identical-site ties counted as `0`). From finite tuple
   counts over `allTuples (gridSites A B) N`, for all `A, B, N ≥ 2`:
   * `meanR A B N = pGrid A B = ((A + 1)(B + 1) - 4) / (2 A B)` (`pGrid 2 2 = 5/8`, square bias
     `|pGrid M M - 1/2| ≤ 1/M`),
   * `meanSqR A B N = pGrid A B ^ 2 + varGrid A B N` with
     `gammaGrid A B = (A^2 - 1)(B^2 - 1) / (36 A^2 B^2)`,
   * `varGrid A B N ≤ (2 N + 5) / (18 N (N - 1)) ≤ 1 / (2 N)` (sharp `C = 1/2` at `N = 2`),
   * finite Chebyshev tail `tailFrac A B N eps ≤ min(1, varGrid A B N / eps^2) ≤ 1 / (2 N eps^2)`,
   * exact separation of tuple pushforward (`boost_pushforward_preserves_tuple_hatR` at every `k > 0`)
     from boosted-grid re-sampling with `A = max 1 (floor (k M))`, `B = max 1 (floor (M / k))`
     including the `B = 1` collapse at `k ≥ M` (`pGrid A 1 = 1 - 1/A`, `rectGridOrderFrac A 1 = 1`).

4. **`DER-15033` (Exact finite positive — Random 2D Order on uniform `S_N × S_N`):**
   Equal-weight permutation pairs `(σ, τ) ∈ S_N × S_N` (`(N!)^(-2)` each):
   * Order-preserving boost invariance on rank pairs (`boost_preserves_rank_pairs`,
     `nullRescale_preserves_rank_pairs`),
   * Point-relabelling bijection invariance of comparability count and distribution
     (`relabel_bijection_preserves_relCount_and_dist`),
   * Exact pair comparability `1/2`, expected count `E[C_N] = N(N - 1) / 4`, and expected ordering
     fraction `E[R_N] = 1/2` with zero grid bias (`perm_pair_comparability_half`,
     `random2d_expected_relCount_and_frac`),
   * Exact variance `Var(C_N) = N(N - 1)(2 N + 5) / 72` and `Var(R_N) = (2 N + 5) / (18 N (N - 1))`
     (`random2d_exact_variance`).

   **Explicit Continuum-Reading Separation:** Identifying uniform sprinkling in a continuous
   null-aligned causal diamond with two independent uniform permutations `(σ, τ) ∈ S_N × S_N`
   requires a continuous product measure (zero tie probability) and is therefore registered as a
   stated physical reading on its declared terms, distinct from the finite counting theorems
   established in Lean core below.
-/

namespace WitnessedDifference.LorentzSprinklingObstruction

open WitnessedDifference.FiniteHermitianization
open WitnessedDifference.RationalLorentzBoost
open WitnessedDifference.RationalBoostGroup
open WitnessedDifference.CausalOrder
open WitnessedDifference.MyrheimMeyer

/-- Constructive case split using only `Decidable` in scope (never opens `Classical`). -/
local macro "dec_cases " h:ident " : " e:term : tactic =>
  `(tactic| refine if $h:ident : $e then ?_ else ?_)

private theorem nat_lt_of_mul_lt_mul_right {a b c : Nat} (h : a * c < b * c) : a < b := by
  dec_cases hab : a < b
  · exact hab
  · have hle : b ≤ a := Nat.le_of_not_lt hab
    have hmul : b * c ≤ a * c := Nat.mul_le_mul_right c hle
    exact absurd h (Nat.not_lt_of_ge hmul)

private theorem nodup_range_core (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ k ih =>
    rw [List.range_succ]
    refine List.pairwise_append.mpr ⟨ih, List.pairwise_singleton _ _, ?_⟩
    intro x hx y hy
    have hxlt := List.mem_range.mp hx
    rcases List.mem_cons.mp hy with rfl | hnil
    · omega
    · cases hnil

private theorem filter_eq_nil_of_forall {α : Type} (p : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, ¬ (p x = true)) → l.filter p = []
  | [], _ => rfl
  | a :: as, h => by
    rw [List.filter_cons]
    have ha : p a = false := by
      cases hp : p a
      · rfl
      · exact absurd hp (h a List.mem_cons_self)
    rw [ha]
    exact filter_eq_nil_of_forall p as (fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem filter_eq_self_of_forall {α : Type} (p : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, p x = true) → l.filter p = l
  | [], _ => rfl
  | a :: as, h => by
    rw [List.filter_cons, h a List.mem_cons_self]
    exact congrArg (a :: ·) (filter_eq_self_of_forall p as (fun x hx => h x (List.mem_cons_of_mem a hx)))

/-! ## 0. Core Rational, Floor, Power, and Finite-List Helpers -/

private theorem q_lt_irrefl (a : Q) : ¬ (a < a) := by
  induction a using Quotient.ind with | _ ra =>
  change ¬ (ra.num * ra.den < ra.num * ra.den)
  omega

private theorem q_le_refl (a : Q) : a ≤ a := by
  induction a using Quotient.ind with | _ ra =>
  change ra.num * ra.den ≤ ra.num * ra.den
  omega

private theorem q_le_of_lt {a b : Q} (h : a < b) : a ≤ b := by
  induction a using Quotient.ind with | _ ra =>
  induction b using Quotient.ind with | _ rb =>
  change ra.num * rb.den < rb.num * ra.den at h
  change ra.num * rb.den ≤ rb.num * ra.den
  omega

private theorem q_not_lt_of_le {a b : Q} (h : b ≤ a) : ¬ (a < b) := by
  induction a using Quotient.ind with | _ ra =>
  induction b using Quotient.ind with | _ rb =>
  change rb.num * ra.den ≤ ra.num * rb.den at h
  change ¬ (ra.num * rb.den < rb.num * ra.den)
  omega

private theorem q_le_of_not_lt {a b : Q} (h : ¬ (b < a)) : a ≤ b := by
  induction a using Quotient.ind with | _ ra =>
  induction b using Quotient.ind with | _ rb =>
  change ¬ (rb.num * ra.den < ra.num * rb.den) at h
  change ra.num * rb.den ≤ rb.num * ra.den
  omega

private theorem q_lt_of_not_le {a b : Q} (h : ¬ (b ≤ a)) : a < b := by
  induction a using Quotient.ind with | _ ra =>
  induction b using Quotient.ind with | _ rb =>
  change ¬ (rb.num * ra.den ≤ ra.num * rb.den) at h
  change ra.num * rb.den < rb.num * ra.den
  omega

private theorem q_le_antisymm {a b : Q} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  induction a using Quotient.ind with | _ ra =>
  induction b using Quotient.ind with | _ rb =>
  change ra.num * rb.den ≤ rb.num * ra.den at h1
  change rb.num * ra.den ≤ ra.num * rb.den at h2
  apply Quotient.sound
  change ra.num * rb.den = rb.num * ra.den
  omega

private theorem q_sub_pos_iff (a b : Q) : 0 < b - a ↔ a < b := by
  induction a using Quotient.ind with | _ ra =>
  induction b using Quotient.ind with | _ rb =>
  change (0 * (rb.den * ra.den) < (rb.num * ra.den - ra.num * rb.den) * 1) ↔
    (ra.num * rb.den < rb.num * ra.den)
  have h0 : 0 * (rb.den * ra.den) = 0 := Int.zero_mul _
  constructor <;> (intro h; omega)

private theorem q_le_trans {a b c : Q} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  have h1 : 0 ≤ b - a := (Q.le_iff_sub_nonneg a b).mp hab
  have h2 : 0 ≤ c - b := (Q.le_iff_sub_nonneg b c).mp hbc
  have hs := Q.add_nonneg h1 h2
  have eq : (b - a) + (c - b) = c - a := by rat_ring
  rw [eq] at hs
  exact (Q.le_iff_sub_nonneg a c).mpr hs

private theorem q_lt_trans {a b c : Q} (hab : a < b) (hbc : b < c) : a < c := by
  have h1 : 0 < b - a := (q_sub_pos_iff a b).mpr hab
  have h2 : 0 < c - b := (q_sub_pos_iff b c).mpr hbc
  have hs := RationalBoostGroup.add_pos h1 h2
  have eq : (b - a) + (c - b) = c - a := by rat_ring
  rw [eq] at hs
  exact (q_sub_pos_iff a c).mp hs

private theorem q_add_pos_nonneg {a b : Q} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have hge := Q.add_nonneg (q_le_of_lt ha) hb
  apply Q.pos_of_nonneg_of_ne_zero hge
  intro hz
  have heq : b = -a := by
    have h1 : a + b - a = 0 - a := congrArg (· - a) hz
    have hl : a + b - a = b := by rat_ring
    have hr : (0 : Q) - a = -a := by rat_ring
    rw [hl, hr] at h1
    exact h1
  rw [heq] at hb
  have hneg : 0 < a := ha
  have hle : a ≤ 0 := by
    have := (Q.le_iff_sub_nonneg a 0).mpr (by
      have e : (0 : Q) - a = -a := by rat_ring
      rw [e]; exact hb)
    exact this
  exact q_not_lt_of_le hle hneg

private theorem q_lt_of_lt_of_le {a b c : Q} (hab : a < b) (hbc : b ≤ c) : a < c := by
  have h1 : 0 < b - a := (q_sub_pos_iff a b).mpr hab
  have h2 : 0 ≤ c - b := (Q.le_iff_sub_nonneg b c).mp hbc
  have hs := q_add_pos_nonneg h1 h2
  have eq : (b - a) + (c - b) = c - a := by rat_ring
  rw [eq] at hs
  exact (q_sub_pos_iff a c).mp hs

private theorem q_lt_of_le_of_lt {a b c : Q} (hab : a ≤ b) (hbc : b < c) : a < c := by
  have h1 : 0 ≤ b - a := (Q.le_iff_sub_nonneg a b).mp hab
  have h2 : 0 < c - b := (q_sub_pos_iff b c).mpr hbc
  have hs := q_add_pos_nonneg h2 h1
  have eq : (c - b) + (b - a) = c - a := by rat_ring
  rw [eq] at hs
  exact (q_sub_pos_iff a c).mp hs

private theorem q_add_le_add {a b c d : Q} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  have h1 : 0 ≤ b - a := (Q.le_iff_sub_nonneg a b).mp hab
  have h2 : 0 ≤ d - c := (Q.le_iff_sub_nonneg c d).mp hcd
  have hs := Q.add_nonneg h1 h2
  have eq : (b - a) + (d - c) = (b + d) - (a + c) := by rat_ring
  rw [eq] at hs
  exact (Q.le_iff_sub_nonneg (a + c) (b + d)).mpr hs

private theorem q_mul_le_mul_of_nonneg_left {a b c : Q} (h : b ≤ c) (ha : 0 ≤ a) :
    a * b ≤ a * c := by
  have h1 : 0 ≤ c - b := (Q.le_iff_sub_nonneg b c).mp h
  have hm := Q.mul_nonneg ha h1
  have eq : a * (c - b) = a * c - a * b := by rat_ring
  rw [eq] at hm
  exact (Q.le_iff_sub_nonneg (a * b) (a * c)).mpr hm

private theorem q_mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  rw [Q.mul_comm a c, Q.mul_comm b c]
  exact q_mul_le_mul_of_nonneg_left h hc

private theorem q_mul_lt_mul_of_pos_left {a b c : Q} (h : b < c) (ha : 0 < a) :
    a * b < a * c := by
  have h1 : 0 < c - b := (q_sub_pos_iff b c).mpr h
  have hm := Q.mul_pos ha h1
  have eq : a * (c - b) = a * c - a * b := by rat_ring
  rw [eq] at hm
  exact (q_sub_pos_iff (a * b) (a * c)).mp hm

private theorem q_mul_lt_mul_of_pos_right {a b c : Q} (h : a < b) (hc : 0 < c) :
    a * c < b * c := by
  rw [Q.mul_comm a c, Q.mul_comm b c]
  exact q_mul_lt_mul_of_pos_left h hc

private theorem q_lt_of_mul_lt_mul_left {a b c : Q} (h : a * b < a * c) (ha : 0 < a) : b < c := by
  have hi : 0 < a⁻¹ := Q.inv_pos.mpr ha
  have hm := q_mul_lt_mul_of_pos_left h hi
  have hane : a ≠ 0 := Q.ne_of_gt ha
  rw [← Q.mul_assoc, ← Q.mul_assoc, Q.inv_mul_cancel a hane, Q.one_mul, Q.one_mul] at hm
  exact hm

private theorem q_div_le_iff {a b c : Q} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  have hbne : b ≠ 0 := Q.ne_of_gt hb
  constructor
  · intro h
    have hm := q_mul_le_mul_of_nonneg_right h (q_le_of_lt hb)
    rwa [Q.div_mul_cancel hbne] at hm
  · intro h
    apply Q.le_of_mul_le_mul_right _ hb
    rwa [Q.div_mul_cancel hbne]

private theorem q_le_div_iff {a b c : Q} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  have hcne : c ≠ 0 := Q.ne_of_gt hc
  constructor
  · intro h
    have hm := q_mul_le_mul_of_nonneg_right h (q_le_of_lt hc)
    rwa [Q.div_mul_cancel hcne] at hm
  · intro h
    apply Q.le_of_mul_le_mul_right _ hc
    rwa [Q.div_mul_cancel hcne]

private theorem q_div_lt_iff {a b c : Q} (hb : 0 < b) : a / b < c ↔ a < c * b := by
  have hbne : b ≠ 0 := Q.ne_of_gt hb
  constructor
  · intro h
    have hm := q_mul_lt_mul_of_pos_right h hb
    rwa [Q.div_mul_cancel hbne] at hm
  · intro h
    have hi : 0 < b⁻¹ := Q.inv_pos.mpr hb
    have hm := q_mul_lt_mul_of_pos_right h hi
    rw [Q.mul_assoc, Q.mul_inv_cancel b hbne, Q.mul_one] at hm
    exact hm

private theorem q_div_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Q.div_def]
  exact Q.mul_pos ha (Q.inv_pos.mpr hb)

private theorem q_div_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Q.div_def]
  exact Q.mul_nonneg ha (q_le_of_lt (Q.inv_pos.mpr hb))

private theorem q_sq_nonneg (x : Q) : 0 ≤ x * x := by
  if hx : 0 ≤ x then
    exact Q.mul_nonneg hx hx
  else
    have hlt : x < 0 := q_lt_of_not_le hx
    have hneg : 0 ≤ -x := by
      have h0 : 0 < 0 - x := (q_sub_pos_iff x 0).mpr hlt
      have e : (0 : Q) - x = -x := by rat_ring
      rw [e] at h0
      exact q_le_of_lt h0
    have hm := Q.mul_nonneg hneg hneg
    have eq : (-x) * (-x) = x * x := by rat_ring
    rwa [eq] at hm

private theorem q_neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  have h1 : 0 ≤ b - a := (Q.le_iff_sub_nonneg a b).mp h
  have eq : b - a = (-a) - (-b) := by rat_ring
  rw [eq] at h1
  exact (Q.le_iff_sub_nonneg (-b) (-a)).mpr h1

private theorem q_neg_pos_of_neg {a : Q} (h : a < 0) : 0 < -a := by
  have h1 : 0 < 0 - a := (q_sub_pos_iff a 0).mpr h
  have eq : (0 : Q) - a = -a := by rat_ring
  rwa [eq] at h1

private theorem q_mul_cancel_left {c a b : Q} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  have h1 := congrArg (c⁻¹ * ·) h
  rw [← Q.mul_assoc, ← Q.mul_assoc, Q.inv_mul_cancel c hc, Q.one_mul, Q.one_mul] at h1
  exact h1

private theorem q_mul_cancel_right {c a b : Q} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  rw [Q.mul_comm a c, Q.mul_comm b c] at h
  exact q_mul_cancel_left hc h

private theorem natToQ_zero : natToQ 0 = 0 := rfl
private theorem natToQ_one : natToQ 1 = 1 := rfl
private theorem natToQ_two : natToQ 2 = 2 := rfl

private theorem natToQ_add (a b : Nat) : natToQ (a + b) = natToQ a + natToQ b := by
  unfold natToQ
  apply Quotient.sound
  change ((a + b : Nat) : Int) * (1 * 1) = ((a : Int) * 1 + (b : Int) * 1) * 1
  omega

private theorem natToQ_mul (a b : Nat) : natToQ (a * b) = natToQ a * natToQ b := by
  induction a with
  | zero =>
    rw [Nat.zero_mul, natToQ_zero, Q.zero_mul]
  | succ k ih =>
    rw [Nat.succ_mul, natToQ_add, ih, natToQ_add, natToQ_one]
    rat_ring

private theorem natToQ_sub {a b : Nat} (h : b ≤ a) : natToQ (a - b) = natToQ a - natToQ b := by
  have hadd : a - b + b = a := Nat.sub_add_cancel h
  have hq := congrArg natToQ hadd
  rw [natToQ_add] at hq
  have hsub := congrArg (· - natToQ b) hq
  have hl : natToQ (a - b) + natToQ b - natToQ b = natToQ (a - b) := by
    generalize natToQ (a - b) = x
    generalize natToQ b = y
    rat_ring
  rw [hl] at hsub
  exact hsub

private theorem natToQ_pos {k : Nat} (hk : 0 < k) : (0 : Q) < natToQ k := by
  unfold natToQ
  change (0 : Int) * 1 < (k : Int) * 1
  omega

private theorem natToQ_nonneg (k : Nat) : (0 : Q) ≤ natToQ k := by
  unfold natToQ
  change (0 : Int) * 1 ≤ (k : Int) * 1
  omega

private theorem natToQ_ne_zero {k : Nat} (hk : 0 < k) : natToQ k ≠ 0 :=
  Q.ne_of_gt (natToQ_pos hk)

private theorem natToQ_le {a b : Nat} (h : a ≤ b) : natToQ a ≤ natToQ b := by
  unfold natToQ
  change (a : Int) * 1 ≤ (b : Int) * 1
  omega

private theorem natToQ_lt {a b : Nat} (h : a < b) : natToQ a < natToQ b := by
  unfold natToQ
  change (a : Int) * 1 < (b : Int) * 1
  omega

/-- Constructive rational power `q^m` on `Q`. -/
def qPow (q : Q) : Nat → Q
  | 0 => 1
  | m + 1 => q * qPow q m

theorem qPow_zero (q : Q) : qPow q 0 = 1 := rfl
theorem qPow_succ (q : Q) (m : Nat) : qPow q (m + 1) = q * qPow q m := rfl

theorem qPow_add (q : Q) (m n : Nat) : qPow q (m + n) = qPow q m * qPow q n := by
  induction m with
  | zero =>
    rw [Nat.zero_add, qPow_zero, Q.one_mul]
  | succ m ih =>
    rw [Nat.succ_add, qPow_succ, ih, qPow_succ, Q.mul_assoc]

theorem qPow_mul (a b : Q) (m : Nat) : qPow (a * b) m = qPow a m * qPow b m := by
  induction m with
  | zero => simp only [qPow_zero]; rat_ring
  | succ m ih =>
    rw [qPow_succ, qPow_succ, qPow_succ, ih]
    generalize qPow a m = pa
    generalize qPow b m = pb
    rat_ring

theorem qPow_one (m : Nat) : qPow 1 m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [qPow_succ, ih, Q.one_mul]

theorem qPow_pos {q : Q} (hq : 0 < q) (m : Nat) : 0 < qPow q m := by
  induction m with
  | zero => rw [qPow_zero]; decide +kernel
  | succ m ih => exact Q.mul_pos hq ih

theorem qPow_ne_zero {q : Q} (hq : 0 < q) (m : Nat) : qPow q m ≠ 0 :=
  Q.ne_of_gt (qPow_pos hq m)

theorem qPow_inv {q : Q} (hq : q ≠ 0) (m : Nat) : qPow q⁻¹ m = (qPow q m)⁻¹ := by
  have hmul : qPow q m * qPow q⁻¹ m = 1 := by
    rw [← qPow_mul, Q.mul_inv_cancel q hq, qPow_one]
  have hne : qPow q m ≠ 0 := by
    intro hz
    rw [hz, Q.zero_mul] at hmul
    exact (by decide : (0 : Q) ≠ 1) hmul
  have h := congrArg ((qPow q m)⁻¹ * ·) hmul
  rw [← Q.mul_assoc, Q.inv_mul_cancel _ hne, Q.one_mul, Q.mul_one] at h
  exact h

theorem qPow_two_eq_natToQ (m : Nat) : qPow 2 m = natToQ (2 ^ m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [qPow_succ, ih, Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, natToQ_mul, natToQ_two]

theorem qPow_gt_one {k : Q} (hk : 1 < k) (d : Nat) : 1 < qPow k (d + 1) := by
  induction d with
  | zero =>
    rw [qPow_succ, qPow_zero, Q.mul_one]
    exact hk
  | succ d ih =>
    rw [qPow_succ]
    have hpos : 0 < k := q_lt_trans (by decide +kernel) hk
    have hmul := q_mul_lt_mul_of_pos_left ih hpos
    rw [Q.mul_one] at hmul
    exact q_lt_trans hk hmul

theorem qPow_lt_one {k : Q} (hk0 : 0 < k) (hk1 : k < 1) (d : Nat) : qPow k (d + 1) < 1 := by
  induction d with
  | zero =>
    rw [qPow_succ, qPow_zero, Q.mul_one]
    exact hk1
  | succ d ih =>
    rw [qPow_succ]
    have hmul := q_mul_lt_mul_of_pos_left ih hk0
    rw [Q.mul_one] at hmul
    exact q_lt_trans hmul hk1

theorem qPow_bernoulli {k : Q} (hk : 1 ≤ k) (m : Nat) :
    1 + natToQ m * (k - 1) ≤ qPow k m := by
  induction m with
  | zero =>
    rw [natToQ_zero, Q.zero_mul, Q.add_zero, qPow_zero]
    exact q_le_refl 1
  | succ m ih =>
    rw [qPow_succ]
    have hk0 : 0 ≤ k := q_le_trans (by decide +kernel) hk
    have hstep := q_mul_le_mul_of_nonneg_left ih hk0
    have hdiff : k * (1 + natToQ m * (k - 1)) - (1 + natToQ (m + 1) * (k - 1)) =
        natToQ m * ((k - 1) * (k - 1)) := by
      rw [natToQ_add, natToQ_one]
      generalize natToQ m = M
      rat_ring
    have hnonneg : 0 ≤ k * (1 + natToQ m * (k - 1)) - (1 + natToQ (m + 1) * (k - 1)) := by
      rw [hdiff]
      exact Q.mul_nonneg (natToQ_nonneg m) (q_sq_nonneg (k - 1))
    exact q_le_trans ((Q.le_iff_sub_nonneg _ _).mpr hnonneg) hstep

/-! ### Absolute value, minimum, and constructive floor on `Q` -/

private theorem qAbs_of_nonneg {x : Q} (hx : 0 ≤ x) : qAbs x = x := by
  unfold qAbs; rw [if_pos hx]

private theorem qAbs_of_neg {x : Q} (hx : x < 0) : qAbs x = -x := by
  unfold qAbs
  have hnot : ¬ (0 ≤ x) := fun h => q_not_lt_of_le h hx
  rw [if_neg hnot]

private theorem qAbs_nonneg (x : Q) : 0 ≤ qAbs x := by
  unfold qAbs
  split
  · assumption
  · rename_i h
    exact q_le_of_lt (q_neg_pos_of_neg (q_lt_of_not_le h))

private theorem qAbs_pos_of_ne_zero {x : Q} (hx : x ≠ 0) : 0 < qAbs x := by
  apply Q.pos_of_nonneg_of_ne_zero (qAbs_nonneg x)
  intro hz
  unfold qAbs at hz
  split at hz
  · exact hx hz
  · have h0 : x = 0 := by
      have := congrArg (- ·) hz
      rw [Q.neg_neg, Q.neg_zero] at this
      exact this
    exact hx h0

private theorem qAbs_neg (x : Q) : qAbs (-x) = qAbs x := by
  dec_cases hx : 0 ≤ x
  · dec_cases hx0 : x = 0
    · rw [hx0, Q.neg_zero]
    · have hpos : 0 < x := Q.pos_of_nonneg_of_ne_zero hx hx0
      have hneg : -x < 0 := by
        have h1 : 0 < 0 - (-x) := by
          have e : (0 : Q) - (-x) = x := by rat_ring
          rw [e]; exact hpos
        exact (q_sub_pos_iff (-x) 0).mp h1
      rw [qAbs_of_nonneg hx, qAbs_of_neg hneg, Q.neg_neg]
  · have hlt : x < 0 := q_lt_of_not_le hx
    have hpos : 0 ≤ -x := q_le_of_lt (q_neg_pos_of_neg hlt)
    rw [qAbs_of_neg hlt, qAbs_of_nonneg hpos]

private theorem le_qAbs (x : Q) : x ≤ qAbs x := by
  unfold qAbs
  split
  · exact q_le_refl x
  · rename_i h
    have hlt : x < 0 := q_lt_of_not_le h
    exact q_le_trans (q_le_of_lt hlt) (q_le_of_lt (q_neg_pos_of_neg hlt))

private theorem neg_le_qAbs (x : Q) : -x ≤ qAbs x := by
  rw [← qAbs_neg x]
  exact le_qAbs (-x)

private theorem qAbs_add_le (x y : Q) : qAbs (x + y) ≤ qAbs x + qAbs y := by
  unfold qAbs
  split
  · exact q_add_le_add (le_qAbs x) (le_qAbs y)
  · have e : -(x + y) = -x + -y := Q.neg_add x y
    rw [e]
    exact q_add_le_add (neg_le_qAbs x) (neg_le_qAbs y)

private theorem qAbs_sub_le (x y : Q) : qAbs (x - y) ≤ qAbs x + qAbs y := by
  rw [Q.sub_eq_add_neg, ← qAbs_neg y]
  exact qAbs_add_le x (-y)

private theorem qAbs_mul_of_pos_left {a : Q} (ha : 0 < a) (x : Q) :
    qAbs (a * x) = a * qAbs x := by
  dec_cases hx : 0 ≤ x
  · rw [qAbs_of_nonneg hx, qAbs_of_nonneg (Q.mul_nonneg (q_le_of_lt ha) hx)]
  · have hlt : x < 0 := q_lt_of_not_le hx
    have hmlt : a * x < 0 := by
      have hm := q_mul_lt_mul_of_pos_left hlt ha
      rwa [Q.mul_zero] at hm
    rw [qAbs_of_neg hlt, qAbs_of_neg hmlt, Q.mul_neg]

private theorem qAbs_sq (x : Q) : qAbs x * qAbs x = x * x := by
  unfold qAbs
  split
  · rfl
  · rat_ring

/-- Minimum of two rationals in `Q`. -/
def qMin (a b : Q) : Q := if a ≤ b then a else b

private theorem q_le_qMin_iff {x a b : Q} : x ≤ qMin a b ↔ x ≤ a ∧ x ≤ b := by
  unfold qMin
  split
  · rename_i hab
    constructor
    · intro hxa; exact ⟨hxa, q_le_trans hxa hab⟩
    · intro h; exact h.1
  · rename_i hnot
    have hba : b ≤ a := q_le_of_lt (q_lt_of_not_le hnot)
    constructor
    · intro hxb; exact ⟨q_le_trans hxb hba, hxb⟩
    · intro h; exact h.2

/-- Constructive nonnegative integer floor on `RawRat`. -/
private def rawFloorNat (r : RawRat) : Nat :=
  if 0 ≤ r.num then r.num.toNat / r.den.toNat else 0

private theorem rawFloorNat_resp {a b : RawRat} (h : RawRat.equiv a b) :
    rawFloorNat a = rawFloorNat b := by
  dsimp [RawRat.equiv] at h
  have had : 0 < a.den := a.den_pos
  have hbd : 0 < b.den := b.den_pos
  have hsign : (0 ≤ a.num) ↔ (0 ≤ b.num) := by
    constructor
    · intro ha
      have h1 : 0 ≤ a.num * b.den := Int.mul_nonneg ha (Int.le_of_lt hbd)
      rw [h] at h1
      if hb : 0 ≤ b.num then exact hb
      else
        have hbneg : b.num ≤ -1 := by omega
        have hm : b.num * a.den ≤ (-1) * a.den :=
          Int.mul_le_mul_of_nonneg_right hbneg (Int.le_of_lt had)
        omega
    · intro hb
      have h1 : 0 ≤ b.num * a.den := Int.mul_nonneg hb (Int.le_of_lt had)
      rw [← h] at h1
      if ha : 0 ≤ a.num then exact ha
      else
        have haneg : a.num ≤ -1 := by omega
        have hm : a.num * b.den ≤ (-1) * b.den :=
          Int.mul_le_mul_of_nonneg_right haneg (Int.le_of_lt hbd)
        omega
  unfold rawFloorNat
  dec_cases ha : 0 ≤ a.num
  · have hb : 0 ≤ b.num := hsign.mp ha
    rw [if_pos ha, if_pos hb]
    have ha_eq : (a.num.toNat : Int) = a.num := Int.toNat_of_nonneg ha
    have hb_eq : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg hb
    have hda_eq : (a.den.toNat : Int) = a.den := Int.toNat_of_nonneg (Int.le_of_lt had)
    have hdb_eq : (b.den.toNat : Int) = b.den := Int.toNat_of_nonneg (Int.le_of_lt hbd)
    have hnat : a.num.toNat * b.den.toNat = b.num.toNat * a.den.toNat := by
      have hi : ((a.num.toNat * b.den.toNat : Nat) : Int) =
          ((b.num.toNat * a.den.toNat : Nat) : Int) := by
        simp only [Int.natCast_mul, ha_eq, hb_eq, hda_eq, hdb_eq]
        exact h
      omega
    have hda_pos : 0 < a.den.toNat := by omega
    have hdb_pos : 0 < b.den.toNat := by omega
    let qa := a.num.toNat / a.den.toNat
    let qb := b.num.toNat / b.den.toNat
    have ha_lo : qa * a.den.toNat ≤ a.num.toNat := Nat.div_mul_le_self _ _
    have ha_hi : a.num.toNat < (qa + 1) * a.den.toNat := by
      have hmod := Nat.div_add_mod a.num.toNat a.den.toNat
      have hlt := Nat.mod_lt a.num.toNat hda_pos
      have hmul : a.den.toNat * qa = qa * a.den.toNat := Nat.mul_comm _ _
      have hadd : (qa + 1) * a.den.toNat = qa * a.den.toNat + a.den.toNat := by
        rw [Nat.add_mul, Nat.one_mul]
      change a.den.toNat * qa + a.num.toNat % a.den.toNat = a.num.toNat at hmod
      omega
    have hb_lo : qb * b.den.toNat ≤ b.num.toNat := Nat.div_mul_le_self _ _
    have hb_hi : b.num.toNat < (qb + 1) * b.den.toNat := by
      have hmod := Nat.div_add_mod b.num.toNat b.den.toNat
      have hlt := Nat.mod_lt b.num.toNat hdb_pos
      have hmul : b.den.toNat * qb = qb * b.den.toNat := Nat.mul_comm _ _
      have hadd : (qb + 1) * b.den.toNat = qb * b.den.toNat + b.den.toNat := by
        rw [Nat.add_mul, Nat.one_mul]
      change b.den.toNat * qb + b.num.toNat % b.den.toNat = b.num.toNat at hmod
      omega
    have h1 : qa * (a.den.toNat * b.den.toNat) < (qb + 1) * (a.den.toNat * b.den.toNat) := by
      have hl : qa * (a.den.toNat * b.den.toNat) ≤ a.num.toNat * b.den.toNat := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ ha_lo
      have hr : b.num.toNat * a.den.toNat < (qb + 1) * (a.den.toNat * b.den.toNat) := by
        have e : (qb + 1) * (a.den.toNat * b.den.toNat) = ((qb + 1) * b.den.toNat) * a.den.toNat := by
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        rw [e]; exact Nat.mul_lt_mul_of_pos_right hb_hi hda_pos
      omega
    have h2 : qb * (a.den.toNat * b.den.toNat) < (qa + 1) * (a.den.toNat * b.den.toNat) := by
      have hl : qb * (a.den.toNat * b.den.toNat) ≤ b.num.toNat * a.den.toNat := by
        have e : qb * (a.den.toNat * b.den.toNat) = (qb * b.den.toNat) * a.den.toNat := by
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        rw [e]; exact Nat.mul_le_mul_right _ hb_lo
      have hr : a.num.toNat * b.den.toNat < (qa + 1) * (a.den.toNat * b.den.toNat) := by
        rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right ha_hi hdb_pos
      omega
    have hle1 : qa < qb + 1 := nat_lt_of_mul_lt_mul_right h1
    have hle2 : qb < qa + 1 := nat_lt_of_mul_lt_mul_right h2
    exact Nat.le_antisymm (Nat.le_of_lt_succ hle1) (Nat.le_of_lt_succ hle2)
  · have hb : ¬ (0 ≤ b.num) := fun h' => ha (hsign.mpr h')
    rw [if_neg ha, if_neg hb]

/-- Constructive nonnegative rational floor `⌊q⌋₊` on `Q` (`0` for negative inputs). -/
def qFloorNat : Q → Nat :=
  Quotient.lift rawFloorNat (fun _ _ h => rawFloorNat_resp h)

theorem qFloorNat_le {q : Q} (hq : 0 ≤ q) : natToQ (qFloorNat q) ≤ q := by
  induction q using Quotient.ind with | _ r =>
  change (0 : Int) * r.den ≤ r.num * 1 at hq
  have h0 : (0 : Int) * r.den = 0 := Int.zero_mul _
  have hnum : 0 ≤ r.num := by omega
  change ((rawFloorNat r : Nat) : Int) * r.den ≤ r.num * 1
  unfold rawFloorNat
  rw [if_pos hnum]
  have hmul : (r.num.toNat / r.den.toNat) * r.den.toNat ≤ r.num.toNat :=
    Nat.div_mul_le_self _ _
  have hrn : (r.num.toNat : Int) = r.num := Int.toNat_of_nonneg hnum
  have hrd : (r.den.toNat : Int) = r.den := Int.toNat_of_nonneg (Int.le_of_lt r.den_pos)
  have hi : (((r.num.toNat / r.den.toNat) * r.den.toNat : Nat) : Int) ≤ (r.num.toNat : Int) :=
    Int.ofNat_le.mpr hmul
  rw [Int.natCast_mul, hrn, hrd] at hi
  omega

theorem lt_qFloorNat_succ {q : Q} (hq : 0 ≤ q) : q < natToQ (qFloorNat q + 1) := by
  induction q using Quotient.ind with | _ r =>
  change (0 : Int) * r.den ≤ r.num * 1 at hq
  have h0 : (0 : Int) * r.den = 0 := Int.zero_mul _
  have hnum : 0 ≤ r.num := by omega
  change r.num * 1 < (((rawFloorNat r + 1 : Nat) : Int)) * r.den
  unfold rawFloorNat
  rw [if_pos hnum]
  have hrd_pos : 0 < r.den.toNat := by have := r.den_pos; omega
  have hmod := Nat.div_add_mod r.num.toNat r.den.toNat
  have hlt := Nat.mod_lt r.num.toNat hrd_pos
  have hnat : r.num.toNat < (r.num.toNat / r.den.toNat + 1) * r.den.toNat := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm r.den.toNat (r.num.toNat / r.den.toNat)] at *
    omega
  have hrn : (r.num.toNat : Int) = r.num := Int.toNat_of_nonneg hnum
  have hrd : (r.den.toNat : Int) = r.den := Int.toNat_of_nonneg (Int.le_of_lt r.den_pos)
  have hi : (r.num.toNat : Int) < (((r.num.toNat / r.den.toNat + 1) * r.den.toNat : Nat) : Int) :=
    Int.ofNat_lt.mpr hnat
  rw [Int.natCast_mul, hrn, hrd] at hi
  omega

theorem qFloorNat_le_one {q : Q} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : qFloorNat q ≤ 1 := by
  have hle : natToQ (qFloorNat q) ≤ 1 := q_le_trans (qFloorNat_le hq0) hq1
  change ((qFloorNat q : Nat) : Int) * 1 ≤ (1 : Int) * 1 at hle
  omega

/-! ### Finite `Q` list summation and `Nodup` pigeonhole / bijection helpers -/

/-- Sum of a finite list of rationals in `Q`. -/
def listQSum : List Q → Q
  | [] => 0
  | x :: xs => x + listQSum xs

private theorem listQSum_append (l1 l2 : List Q) :
    listQSum (l1 ++ l2) = listQSum l1 + listQSum l2 := by
  induction l1 with
  | nil => simp only [List.nil_append, listQSum, Q.zero_add]
  | cons a as ih =>
    simp only [List.cons_append, listQSum, ih, Q.add_assoc]

private theorem listQSum_map_add {α : Type} (l : List α) (f g : α → Q) :
    listQSum (l.map fun x => f x + g x) = listQSum (l.map f) + listQSum (l.map g) := by
  induction l with
  | nil => simp only [List.map_nil, listQSum, Q.add_zero]
  | cons a as ih =>
    simp only [List.map_cons, listQSum, ih]
    generalize f a = fa; generalize g a = ga
    generalize listQSum (as.map f) = sf; generalize listQSum (as.map g) = sg
    rat_ring

private theorem listQSum_map_sub {α : Type} (l : List α) (f g : α → Q) :
    listQSum (l.map fun x => f x - g x) = listQSum (l.map f) - listQSum (l.map g) := by
  induction l with
  | nil => simp only [List.map_nil, listQSum]; rat_ring
  | cons a as ih =>
    simp only [List.map_cons, listQSum, ih]
    generalize f a = fa; generalize g a = ga
    generalize listQSum (as.map f) = sf; generalize listQSum (as.map g) = sg
    rat_ring

private theorem listQSum_map_mul_left {α : Type} (c : Q) (l : List α) (f : α → Q) :
    listQSum (l.map fun x => c * f x) = c * listQSum (l.map f) := by
  induction l with
  | nil => simp only [List.map_nil, listQSum, Q.mul_zero]
  | cons a as ih =>
    simp only [List.map_cons, listQSum, ih, Q.mul_add]

private theorem listQSum_map_mul_right {α : Type} (c : Q) (l : List α) (f : α → Q) :
    listQSum (l.map fun x => f x * c) = listQSum (l.map f) * c := by
  induction l with
  | nil => simp only [List.map_nil, listQSum, Q.zero_mul]
  | cons a as ih =>
    simp only [List.map_cons, listQSum, ih, Q.add_mul]

private theorem listQSum_map_const {α : Type} (c : Q) (l : List α) :
    listQSum (l.map fun _ => c) = natToQ l.length * c := by
  induction l with
  | nil => simp only [List.map_nil, listQSum, List.length_nil, natToQ_zero, Q.zero_mul]
  | cons a as ih =>
    simp only [List.map_cons, listQSum, List.length_cons, ih, natToQ_add, natToQ_one]
    generalize natToQ as.length = L
    rat_ring

private theorem listQSum_map_le {α : Type} (l : List α) (f g : α → Q)
    (h : ∀ x ∈ l, f x ≤ g x) :
    listQSum (l.map f) ≤ listQSum (l.map g) := by
  induction l with
  | nil => exact q_le_refl 0
  | cons a as ih =>
    simp only [List.map_cons, listQSum]
    exact q_add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

private theorem listQSum_map_natToQ {α : Type} (l : List α) (f : α → Nat) :
    listQSum (l.map fun x => natToQ (f x)) = natToQ ((l.map f).sum) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, listQSum, List.sum_cons, natToQ_add, ih]

private theorem listNatSum_append (l1 l2 : List Nat) :
    (l1 ++ l2).sum = l1.sum + l2.sum := List.sum_append

private theorem listNatSum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem listNatSum_map_mul_left {α : Type} (c : Nat) (l : List α) (f : α → Nat) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem listNatSum_map_mul_right {α : Type} (c : Nat) (l : List α) (f : α → Nat) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

private theorem listNatSum_map_const {α : Type} (c : Nat) (l : List α) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.add_mul, Nat.one_mul]
    omega

private theorem listNatSum_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Nat) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

private theorem listNatSum_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Nat) :
    (la.map fun a => (lb.map fun b => f a b).sum).sum =
      (lb.map fun b => (la.map fun a => f a b).sum).sum := by
  induction la with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    symm
    have h0 := listNatSum_map_const 0 lb
    simpa [Nat.mul_zero] using h0
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, ← listNatSum_map_add]

private theorem listNatSum_map_congr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x = g x) : (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

private theorem list_filter_length_eq_sum {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = (l.map fun x => if p x then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases p a with
    | false => simp [ih]
    | true => simp [ih]; omega

/-- Split a list at a member element. -/
private theorem list_split_of_mem {α : Type} [DecidableEq α] {x : α} :
    ∀ {l : List α}, x ∈ l → ∃ u v : List α, l = u ++ x :: v
  | [], h => by cases h
  | a :: as, h => by
    if hxa : x = a then
      subst hxa
      exact ⟨[], as, rfl⟩
    else
      have hmem : x ∈ as := by
        rcases List.mem_cons.mp h with rfl | hm
        · exact absurd rfl hxa
        · exact hm
      obtain ⟨u, v, huv⟩ := list_split_of_mem hmem
      exact ⟨a :: u, v, by simp [huv]⟩

/-- Constructive pigeonhole inequality on lists with `Nodup` source (`S` may contain duplicates). -/
private theorem nodup_le_length_of_subset {α : Type} [DecidableEq α] :
    ∀ (L S : List α), L.Nodup → (∀ x ∈ L, x ∈ S) → L.length ≤ S.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, S, hnd, hsub => by
    have hcons := List.nodup_cons.mp hnd
    have hxS : x ∈ S := hsub x (by simp)
    obtain ⟨u, v, rfl⟩ := list_split_of_mem hxS
    have hsub' : ∀ y ∈ xs, y ∈ u ++ v := by
      intro y hy
      have hyne : y ≠ x := fun heq => hcons.1 (heq ▸ hy)
      have hyuv : y ∈ u ++ x :: v := hsub y (by simp [hy])
      rcases List.mem_append.mp hyuv with hu | hxv
      · exact List.mem_append.mpr (Or.inl hu)
      · rcases List.mem_cons.mp hxv with rfl | hv
        · exact absurd rfl hyne
        · exact List.mem_append.mpr (Or.inr hv)
    have ih := nodup_le_length_of_subset xs (u ++ v) hcons.2 hsub'
    simp only [List.length_cons, List.length_append] at ih ⊢
    omega

/-- Two `Nodup` lists with identical membership have equal `Nat` sums for every function `f`. -/
private theorem sum_eq_of_nodup_mem_iff {α : Type} [DecidableEq α] (f : α → Nat) :
    ∀ (L1 L2 : List α), L1.Nodup → L2.Nodup → (∀ x, x ∈ L1 ↔ x ∈ L2) →
      (L1.map f).sum = (L2.map f).sum
  | [], L2, _, _, hiff => by
    cases L2 with
    | nil => rfl
    | cons b bs =>
      have hb : b ∈ ([] : List α) := (hiff b).mpr (by simp)
      cases hb
  | a :: as, L2, hnd1, hnd2, hiff => by
    have hcons1 := List.nodup_cons.mp hnd1
    have ha2 : a ∈ L2 := (hiff a).mp (by simp)
    obtain ⟨u, v, rfl⟩ := list_split_of_mem ha2
    have hnd_uv : (u ++ v).Nodup := by
      have hp := List.pairwise_append.mp hnd2
      have hpc := List.pairwise_cons.mp hp.2.1
      refine List.pairwise_append.mpr ⟨hp.1, hpc.2, ?_⟩
      intro x hx y hy
      exact hp.2.2 x hx y (List.mem_cons_of_mem a hy)
    have ha_not_u : a ∉ u := by
      intro hau
      have hp := List.pairwise_append.mp hnd2
      exact hp.2.2 a hau a (by simp) rfl
    have ha_not_v : a ∉ v := by
      have hp := List.pairwise_append.mp hnd2
      have hpc := List.pairwise_cons.mp hp.2.1
      intro hav
      exact hpc.1 a hav rfl
    have hiff' : ∀ x, x ∈ as ↔ x ∈ u ++ v := by
      intro x
      constructor
      · intro hx
        have hne : x ≠ a := fun heq => hcons1.1 (heq ▸ hx)
        have hmem := (hiff x).mp (List.mem_cons_of_mem a hx)
        rcases List.mem_append.mp hmem with hu | hav
        · exact List.mem_append.mpr (Or.inl hu)
        · rcases List.mem_cons.mp hav with rfl | hv
          · exact absurd rfl hne
          · exact List.mem_append.mpr (Or.inr hv)
      · intro hx
        have hne : x ≠ a := by
          rintro rfl
          rcases List.mem_append.mp hx with hu | hv
          · exact ha_not_u hu
          · exact ha_not_v hv
        have hmem2 : x ∈ u ++ a :: v := by
          rcases List.mem_append.mp hx with hu | hv
          · exact List.mem_append.mpr (Or.inl hu)
          · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem a hv))
        rcases List.mem_cons.mp ((hiff x).mpr hmem2) with rfl | has
        · exact absurd rfl hne
        · exact has
    have ih := sum_eq_of_nodup_mem_iff f as (u ++ v) hcons1.2 hnd_uv hiff'
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append] at ih ⊢
    omega

private theorem list_sum_flatMap {α : Type} (l : List α) (f : α → List Nat) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

private theorem list_map_val_finRange (n : Nat) :
    (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

private theorem nodup_map_of_inj {α β : Type} {f : α → β} {l : List α}
    (hl : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    have hcons := List.nodup_cons.mp hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hcons.2 (fun x hx y hy h => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) h)⟩
    intro hmem
    obtain ⟨b, hb, hfab⟩ := List.mem_map.mp hmem
    have hba := hinj b (List.mem_cons_of_mem a hb) a List.mem_cons_self hfab
    exact hcons.1 (hba ▸ hb)

/-- Bijection invariance of `Nat` sums on a complete `Nodup` enumeration `L`. -/
private theorem sum_map_eq_of_bij {α : Type} [DecidableEq α]
    (L : List α) (hnd : L.Nodup) (hmem : ∀ x : α, x ∈ L)
    (F G : α → α) (hFG : ∀ x, F (G x) = x) (hGF : ∀ x, G (F x) = x) (f : α → Nat) :
    (L.map fun x => f (F x)).sum = (L.map f).sum := by
  have hinj : ∀ x y, F x = F y → x = y := by
    intro x y h
    have := congrArg G h
    rwa [hGF x, hGF y] at this
  have hndF : (L.map F).Nodup := nodup_map_of_inj hnd (fun x _ y _ h => hinj x y h)
  have hiff : ∀ y, y ∈ L.map F ↔ y ∈ L := by
    intro y
    constructor
    · intro _; exact hmem y
    · intro _; exact List.mem_map.mpr ⟨G y, hmem (G y), hFG y⟩
  have hsum := sum_eq_of_nodup_mem_iff f (L.map F) L hndF hnd hiff
  rw [List.map_map] at hsum
  exact hsum

/-! ## 1. `DER-15030` — Finite Boost-Closure Structural Negative (Explicit `(t, x)` Coordinates) -/

/-- Null coordinate `u = t - x` of an event `e = (t, x) : Event` (scales by `k = a + b`). -/
def uCoord (e : Event) : Q := e.1 - e.2

/-- Null coordinate `v = t + x` of an event `e = (t, x) : Event` (scales by `k⁻¹ = a - b`). -/
def vCoord (e : Event) : Q := e.1 + e.2

/-- Inverse coordinate map `(u, v) ↦ (t, x) = ((u + v) / 2, (v - u) / 2)`. -/
def nullToEvent (u v : Q) : Event := ((u + v) / 2, (v - u) / 2)

theorem nullToEvent_uCoord (u v : Q) : uCoord (nullToEvent u v) = u := by
  unfold uCoord nullToEvent
  rw [Q.sub_div, Q.div_eq_iff two_ne_zero]
  rat_ring

theorem nullToEvent_vCoord (u v : Q) : vCoord (nullToEvent u v) = v := by
  unfold vCoord nullToEvent
  rw [Q.add_div, Q.div_eq_iff two_ne_zero]
  rat_ring

theorem nullToEvent_inv (e : Event) : nullToEvent (uCoord e) (vCoord e) = e := by
  rcases e with ⟨t, x⟩
  unfold nullToEvent uCoord vCoord
  simp only [Prod.mk.injEq]
  constructor
  · rw [Q.div_eq_iff two_ne_zero]; rat_ring
  · rw [Q.div_eq_iff two_ne_zero]; rat_ring

theorem event_eq_zero_of_uv_zero {e : Event} (hu : uCoord e = 0) (hv : vCoord e = 0) :
    e = (0, 0) := by
  rw [← nullToEvent_inv e, hu, hv]
  unfold nullToEvent
  simp only [Prod.mk.injEq]
  constructor <;> decide +kernel

/-- `m`-fold iteration of `boostEvent a b` in `(t, x)` coordinates. -/
def iterBoost (a b : Q) (e : Event) : Nat → Event
  | 0 => e
  | m + 1 => boostEvent a b (iterBoost a b e m)

theorem iterBoost_mem_of_closed {a b : Q} {S : List Event}
    (hclosed : ∀ e ∈ S, boostEvent a b e ∈ S) {e : Event} (he : e ∈ S) :
    ∀ m : Nat, iterBoost a b e m ∈ S
  | 0 => he
  | m + 1 => hclosed _ (iterBoost_mem_of_closed hclosed he m)

/-- In `(t, x)` coordinates, `m`-fold iteration of a normalized boost `(a, b)` scales
`u = t - x` by `k^m` and `v = t + x` by `(k⁻¹)^m`, where `k = doppler a b = a + b`. -/
theorem iterBoost_lightcone {a b : Q} (hnorm : Normalized a b) (e : Event) (m : Nat) :
    uCoord (iterBoost a b e m) = qPow (doppler a b) m * uCoord e ∧
    vCoord (iterBoost a b e m) = qPow (doppler a b)⁻¹ m * vCoord e := by
  induction m with
  | zero =>
    simp [iterBoost, qPow_zero, Q.one_mul]
  | succ m ih =>
    obtain ⟨ihu, ihv⟩ := ih
    obtain ⟨su, sv⟩ := boost_lightcone_scale a b (iterBoost a b e m).1 (iterBoost a b e m).2
    have hconj : a - b = (doppler a b)⁻¹ := conjugate_eq_inv hnorm
    constructor
    · change (boostEvent a b (iterBoost a b e m)).1 - (boostEvent a b (iterBoost a b e m)).2 = _
      unfold boostEvent
      rw [su, ← show doppler a b = a + b from rfl]
      change doppler a b * uCoord (iterBoost a b e m) = _
      rw [ihu, qPow_succ, Q.mul_assoc]
    · change (boostEvent a b (iterBoost a b e m)).1 + (boostEvent a b (iterBoost a b e m)).2 = _
      unfold boostEvent
      rw [sv, hconj]
      change (doppler a b)⁻¹ * vCoord (iterBoost a b e m) = _
      rw [ihv, qPow_succ, Q.mul_assoc]

private theorem qPow_mul_inj {r c : Q} (hr0 : 0 < r) (hr1 : r ≠ 1) (hc : c ≠ 0) :
    ∀ m n : Nat, qPow r m * c = qPow r n * c → m = n := by
  have hneq_of_lt : ∀ m n : Nat, m < n → qPow r m * c ≠ qPow r n * c := by
    intro m n hmn heq
    obtain ⟨d, rfl⟩ : ∃ d, n = m + (d + 1) := ⟨n - m - 1, by omega⟩
    rw [qPow_add] at heq
    have h1 : qPow r m * c = qPow r m * (qPow r (d + 1) * c) := by
      rw [heq]; generalize qPow r m = pm; generalize qPow r (d + 1) = pd; rat_ring
    have h2 : c = qPow r (d + 1) * c := q_mul_cancel_left (qPow_ne_zero hr0 m) h1
    have h3 : 1 * c = qPow r (d + 1) * c := by rw [Q.one_mul]; exact h2
    have h4 : (1 : Q) = qPow r (d + 1) := q_mul_cancel_right hc h3
    dec_cases hgt : 1 < r
    · have hgt' := qPow_gt_one hgt d
      rw [← h4] at hgt'
      exact q_lt_irrefl 1 hgt'
    · have hle : r ≤ 1 := q_le_of_not_lt hgt
      have hlt : r < 1 := by
        apply q_lt_of_not_le
        intro h1le
        exact hr1 (q_le_antisymm hle h1le)
      have hlt' := qPow_lt_one hr0 hlt d
      rw [← h4] at hlt'
      exact q_lt_irrefl 1 hlt'
  intro m n heq
  dec_cases hmn : m = n
  · exact hmn
  · dec_cases hlt : m < n
    · exact absurd heq (hneq_of_lt m n hlt)
    · have hgt : n < m := by omega
      exact absurd heq.symm (hneq_of_lt n m hgt)

/-- On any nonzero event `e ≠ (0, 0)` (in `(t, x)` coordinates) and any nontrivial positive
normalized boost (`0 < k`, `k ≠ 1`), the forward orbit `m ↦ iterBoost a b e m` is injective. -/
theorem iterBoost_inj_of_nonzero {a b : Q} (hnorm : Normalized a b)
    (hk0 : 0 < doppler a b) (hk1 : doppler a b ≠ 1) {e : Event} (he : e ≠ (0, 0)) :
    ∀ m n : Nat, iterBoost a b e m = iterBoost a b e n → m = n := by
  intro m n heq
  dec_cases hu : uCoord e ≠ 0
  · have hmu := congrArg uCoord heq
    rw [(iterBoost_lightcone hnorm e m).1, (iterBoost_lightcone hnorm e n).1] at hmu
    exact qPow_mul_inj hk0 hk1 hu m n hmu
  · have hu0 : uCoord e = 0 := by
      if h : uCoord e = 0 then exact h else exact absurd h hu
    have hv : vCoord e ≠ 0 := fun hv0 => he (event_eq_zero_of_uv_zero hu0 hv0)
    have hmv := congrArg vCoord heq
    rw [(iterBoost_lightcone hnorm e m).2, (iterBoost_lightcone hnorm e n).2] at hmv
    have hinv0 : 0 < (doppler a b)⁻¹ := Q.inv_pos.mpr hk0
    have hinv1 : (doppler a b)⁻¹ ≠ 1 := by
      intro h1
      have hmul := congrArg (doppler a b * ·) h1
      rw [Q.mul_inv_cancel _ (Q.ne_of_gt hk0), Q.mul_one] at hmul
      exact hk1 hmul.symm
    exact qPow_mul_inj hinv0 hinv1 hv m n hmv

/-- **`DER-15030` (Finite boost-closure negative, explicit `(t, x)` coordinates):**
For every normalized rational boost `(a, b)` with positive nontrivial Doppler factor
`0 < doppler a b`, `doppler a b ≠ 1`, every finite list `S : List Event` (in `(t, x)`
coordinates, with or without duplicates) that is forward-closed under `boostEvent a b`
consists solely of the origin `(0, 0)`. -/
theorem finite_boost_closed_subset_origin {a b : Q} (hnorm : Normalized a b)
    (hk0 : 0 < doppler a b) (hk1 : doppler a b ≠ 1)
    (S : List Event) (hclosed : ∀ e ∈ S, boostEvent a b e ∈ S) :
    ∀ e ∈ S, e = (0, 0) := by
  intro e he
  dec_cases hz : e = (0, 0)
  · exact hz
  · exfalso
    have hinj := iterBoost_inj_of_nonzero hnorm hk0 hk1 hz
    let orb : List Event := (List.range (S.length + 1)).map (iterBoost a b e)
    have hnd : orb.Nodup :=
      nodup_map_of_inj (nodup_range_core (S.length + 1)) (fun m _ n _ h => hinj m n h)
    have hsub : ∀ x ∈ orb, x ∈ S := by
      intro x hx
      obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx
      exact iterBoost_mem_of_closed hclosed he m
    have hle := nodup_le_length_of_subset orb S hnd hsub
    have hlen : orb.length = S.length + 1 := by simp [orb]
    omega

/-! ## 2. `DER-15031` — Ray-Dependent Box Escape & Exact `2^(m+1)` Lattice Denominator (Explicit `(t, x)` Coordinates) -/

/-- `L^1` box norm `|t| + |x|` of an event `e = (t, x)` in `(t, x)` coordinates. -/
def l1NormEvent (e : Event) : Q := qAbs e.1 + qAbs e.2

/-- Explicit integer step threshold `⌊R / (c * (k - 1))⌋₊ + 1` for box escape. -/
def escapeStepBound (R c k : Q) : Nat := qFloorNat (R / (c * (k - 1))) + 1

/-- **`DER-15031` Part 1 (Expanding `u`-ray box escape, explicit `(t, x)` coordinates):**
For `Normalized a b` with `k = doppler a b > 1`, `R > 0`, and `e = (t, x)` with
`u(e) = e.1 - e.2 ≠ 0`, every step `m ≥ ⌊R / (|u(e)| * (k - 1))⌋₊ + 1` escapes the box:
`|t_m| + |x_m| > R`. -/
theorem expanding_u_ray_box_escape {a b R : Q} (hnorm : Normalized a b)
    (hk : 1 < doppler a b) (hR : 0 < R) (e : Event) (hu : uCoord e ≠ 0)
    (m : Nat) (hm : escapeStepBound R (qAbs (uCoord e)) (doppler a b) ≤ m) :
    R < l1NormEvent (iterBoost a b e m) := by
  let k := doppler a b
  let c := qAbs (uCoord e)
  have hc : 0 < c := qAbs_pos_of_ne_zero hu
  have hk1 : 0 < k - 1 := (q_sub_pos_iff 1 k).mpr hk
  have hck : 0 < c * (k - 1) := Q.mul_pos hc hk1
  have hz_nonneg : 0 ≤ R / (c * (k - 1)) := q_div_nonneg (q_le_of_lt hR) hck
  have hlt_m : R / (c * (k - 1)) < natToQ m :=
    q_lt_of_lt_of_le (lt_qFloorNat_succ hz_nonneg) (natToQ_le hm)
  have hR_lt : R < natToQ m * (c * (k - 1)) := (q_div_lt_iff hck).mp hlt_m
  have hber : 1 + natToQ m * (k - 1) ≤ qPow k m := qPow_bernoulli (q_le_of_lt hk) m
  have hmul : (1 + natToQ m * (k - 1)) * c ≤ qPow k m * c :=
    q_mul_le_mul_of_nonneg_right hber (q_le_of_lt hc)
  have hR_lt_expand : R < (1 + natToQ m * (k - 1)) * c := by
    have hdiff : (1 + natToQ m * (k - 1)) * c - natToQ m * (c * (k - 1)) = c := by rat_ring
    have hle : natToQ m * (c * (k - 1)) ≤ (1 + natToQ m * (k - 1)) * c := by
      exact (Q.le_iff_sub_nonneg _ _).mpr (by rw [hdiff]; exact q_le_of_lt hc)
    exact q_lt_of_lt_of_le hR_lt hle
  have hkpos : 0 < k := q_lt_trans (by decide +kernel) hk
  have hu_abs : qAbs (uCoord (iterBoost a b e m)) = qPow k m * c := by
    rw [(iterBoost_lightcone hnorm e m).1, qAbs_mul_of_pos_left (qPow_pos hkpos m)]
  have htri : qAbs (uCoord (iterBoost a b e m)) ≤ l1NormEvent (iterBoost a b e m) :=
    qAbs_sub_le (iterBoost a b e m).1 (iterBoost a b e m).2
  exact q_lt_of_lt_of_le (q_lt_of_lt_of_le hR_lt_expand hmul) (by rwa [← hu_abs])

/-- **`DER-15031` Part 2b (Inverse-boost `v`-ray escape, explicit `(t, x)` coordinates):**
Under the inverse boost `(a, -b)` of `Normalized a b` (`k = doppler a b > 1`), `v = t + x`
scales by `k`, so any event with `v(e) = e.1 + e.2 ≠ 0` escapes `|t_m| + |x_m| > R` for all
`m ≥ ⌊R / (|v(e)| * (k - 1))⌋₊ + 1`. -/
theorem inverse_boost_v_ray_box_escape {a b R : Q} (hnorm : Normalized a b)
    (hk : 1 < doppler a b) (hR : 0 < R) (e : Event) (hv : vCoord e ≠ 0)
    (m : Nat) (hm : escapeStepBound R (qAbs (vCoord e)) (doppler a b) ≤ m) :
    R < l1NormEvent (iterBoost a (-b) e m) := by
  have hinv_norm : Normalized a (-b) := inverse_normalized hnorm
  have hinv_dop : doppler a (-b) = (doppler a b)⁻¹ := by
    change a + (-b) = (doppler a b)⁻¹
    have e1 : a + (-b) = a - b := by rat_ring
    rw [e1, conjugate_eq_inv hnorm]
  have hinv_inv : (doppler a (-b))⁻¹ = doppler a b := by
    rw [hinv_dop]
    have hkne : doppler a b ≠ 0 := doppler_ne_zero hnorm
    have hmul : (doppler a b)⁻¹ * doppler a b = 1 := Q.inv_mul_cancel _ hkne
    have hne : (doppler a b)⁻¹ ≠ 0 := by
      intro hz; rw [hz, Q.zero_mul] at hmul; exact (by decide : (0 : Q) ≠ 1) hmul
    exact q_mul_cancel_left hne (by rw [Q.mul_inv_cancel _ hne, hmul])
  let k := doppler a b
  let c := qAbs (vCoord e)
  have hc : 0 < c := qAbs_pos_of_ne_zero hv
  have hk1 : 0 < k - 1 := (q_sub_pos_iff 1 k).mpr hk
  have hck : 0 < c * (k - 1) := Q.mul_pos hc hk1
  have hz_nonneg : 0 ≤ R / (c * (k - 1)) := q_div_nonneg (q_le_of_lt hR) hck
  have hlt_m : R / (c * (k - 1)) < natToQ m :=
    q_lt_of_lt_of_le (lt_qFloorNat_succ hz_nonneg) (natToQ_le hm)
  have hR_lt : R < natToQ m * (c * (k - 1)) := (q_div_lt_iff hck).mp hlt_m
  have hber : 1 + natToQ m * (k - 1) ≤ qPow k m := qPow_bernoulli (q_le_of_lt hk) m
  have hmul : (1 + natToQ m * (k - 1)) * c ≤ qPow k m * c :=
    q_mul_le_mul_of_nonneg_right hber (q_le_of_lt hc)
  have hR_lt_expand : R < (1 + natToQ m * (k - 1)) * c := by
    have hdiff : (1 + natToQ m * (k - 1)) * c - natToQ m * (c * (k - 1)) = c := by rat_ring
    have hle : natToQ m * (c * (k - 1)) ≤ (1 + natToQ m * (k - 1)) * c :=
      (Q.le_iff_sub_nonneg _ _).mpr (by rw [hdiff]; exact q_le_of_lt hc)
    exact q_lt_of_lt_of_le hR_lt hle
  have hkpos : 0 < k := q_lt_trans (by decide +kernel) hk
  have hv_eq : vCoord (iterBoost a (-b) e m) = qPow k m * vCoord e := by
    have hlc := (iterBoost_lightcone hinv_norm e m).2
    rwa [hinv_inv] at hlc
  have hv_abs : qAbs (vCoord (iterBoost a (-b) e m)) = qPow k m * c := by
    rw [hv_eq, qAbs_mul_of_pos_left (qPow_pos hkpos m)]
  have htri : qAbs (vCoord (iterBoost a (-b) e m)) ≤ l1NormEvent (iterBoost a (-b) e m) :=
    qAbs_add_le (iterBoost a (-b) e m).1 (iterBoost a (-b) e m).2
  exact q_lt_of_lt_of_le (q_lt_of_lt_of_le hR_lt_expand hmul) (by rwa [← hv_abs])

private theorem threeFifths_norm : Normalized (5 / 4) (3 / 4) := by decide +kernel

/-- **`DER-15031` Part 2a (Contracting null-ray countermodel, explicit `(t, x)` coordinates):**
On `e = (1, 1)` in `(t, x)` coordinates (corresponding to `(u, v) = (0, 2)`), forward iteration of
`(5/4, 3/4)` (`doppler = 2`) yields `(1 / 2^m, 1 / 2^m)`, staying inside `|t| + |x| ≤ 2` for every
`m : Nat`, whereas the inverse boost `(5/4, -3/4)` escapes every box `R > 0`. -/
theorem contracting_null_ray_countermodel :
    uCoord (1, 1) = 0 ∧
    vCoord (1, 1) = 2 ∧
    (∀ m : Nat, iterBoost (5 / 4) (3 / 4) (1, 1) m = (1 / qPow 2 m, 1 / qPow 2 m)) ∧
    (∀ m : Nat, l1NormEvent (iterBoost (5 / 4) (3 / 4) (1, 1) m) ≤ 2) ∧
    (∀ R : Q, 0 < R → ∀ m : Nat, escapeStepBound R 2 2 ≤ m →
      R < l1NormEvent (iterBoost (5 / 4) (-(3 / 4)) (1, 1) m)) := by
  have hiter : ∀ m : Nat, iterBoost (5 / 4) (3 / 4) (1, 1) m = (1 / qPow 2 m, 1 / qPow 2 m) := by
    intro m
    induction m with
    | zero =>
      simp only [iterBoost, qPow_zero, Q.div_one]
    | succ m ih =>
      simp only [iterBoost, ih, boostEvent, boost, qPow_succ, Prod.mk.injEq]
      have hne : qPow 2 m ≠ 0 := qPow_ne_zero (by decide +kernel) m
      have h2m : 2 * qPow 2 m ≠ 0 := Q.mul_ne_zero two_ne_zero hne
      have hstep : (5 / 4 : Q) * (1 / qPow 2 m) - (3 / 4) * (1 / qPow 2 m) = 1 / (2 * qPow 2 m) := by
        rw [Q.eq_div_iff h2m]
        have hhalf : ((5 / 4 : Q) - 3 / 4) * 2 = 1 := by decide +kernel
        calc ((5 / 4 : Q) * (1 / qPow 2 m) - (3 / 4) * (1 / qPow 2 m)) * (2 * qPow 2 m)
          _ = (((5 / 4 : Q) - 3 / 4) * 2) * ((1 / qPow 2 m) * qPow 2 m) := by
              generalize (5 / 4 : Q) = c5; generalize (3 / 4 : Q) = c3
              generalize (1 / qPow 2 m) = invp; generalize qPow 2 m = p
              rat_ring
          _ = 1 * 1 := by rw [hhalf, Q.div_mul_cancel hne]
          _ = 1 := Q.one_mul 1
      exact ⟨hstep, hstep⟩
  refine ⟨by decide +kernel, by decide +kernel, hiter, ?_, ?_⟩
  · intro m
    rw [hiter m]
    unfold l1NormEvent
    have hp : (0 : Q) < 1 / qPow 2 m := q_div_pos (by decide +kernel) (qPow_pos (by decide +kernel) m)
    rw [qAbs_of_nonneg (q_le_of_lt hp), Q.add_div]
    have h2 : (1 : Q) + 1 = 2 := rfl
    rw [h2, q_div_le_iff (qPow_pos (by decide +kernel) m)]
    have hge1 : (1 : Q) ≤ qPow 2 m := by
      have hb := qPow_bernoulli (by decide +kernel : (1 : Q) ≤ 2) m
      have h0 : 0 ≤ natToQ m * ((2 : Q) - 1) := Q.mul_nonneg (natToQ_nonneg m) (by decide +kernel)
      have h1 : (1 : Q) ≤ 1 + natToQ m * ((2 : Q) - 1) := by
        exact (Q.le_iff_sub_nonneg _ _).mpr (by
          have e : 1 + natToQ m * ((2 : Q) - 1) - 1 = natToQ m * ((2 : Q) - 1) := by
            generalize natToQ m * ((2 : Q) - 1) = x; rat_ring
          rw [e]; exact h0)
      exact q_le_trans h1 hb
    have hm := q_mul_le_mul_of_nonneg_left hge1 (by decide +kernel : (0 : Q) ≤ 2)
    rwa [Q.mul_one] at hm
  · intro R hR m hm
    have hv_abs : qAbs (vCoord (1, 1)) = 2 := by decide +kernel
    have hinv := inverse_boost_v_ray_box_escape threeFifths_norm
      (by rw [three_fifths_doppler]; decide +kernel) hR (1, 1) (by decide +kernel) m
    rw [hv_abs, three_fifths_doppler] at hinv
    exact hinv hm

/-- **`DER-15031` Part 3a (One-step rectangular lattice non-preservation, explicit `(t, x)` coordinates):**
For every positive rational lattice spacing `a > 0`, `boostEvent (5/4) (3/4) (a, 0)` has time
coordinate `(5/4) * a ∉ a Z`. -/
theorem lattice_one_step_not_integer_multiple {a : Q} (ha : 0 < a) :
    (boostEvent (5 / 4) (3 / 4) (a, 0)).1 = (5 / 4 : Q) * a ∧
    ∀ z : Int, (boostEvent (5 / 4) (3 / 4) (a, 0)).1 ≠ (z : Q) * a := by
  have ht : (boostEvent (5 / 4) (3 / 4) (a, 0)).1 = (5 / 4 : Q) * a := by
    simp only [boostEvent, boost]
    generalize (5 / 4 : Q) = c5; generalize (3 / 4 : Q) = c3
    rat_ring
  refine ⟨ht, ?_⟩
  intro z heq
  rw [ht] at heq
  have h54 : (5 / 4 : Q) = (z : Q) := q_mul_cancel_right (Q.ne_of_gt ha) heq
  have h4 : (5 : Q) = (z : Q) * 4 := (Q.div_eq_iff (by decide : (4 : Q) ≠ 0)).mp h54
  have he : RawRat.equiv (RawRat.ofInt 5) (RawRat.mul (RawRat.ofInt z) (RawRat.ofInt 4)) :=
    Quotient.exact h4
  dsimp [RawRat.equiv, RawRat.ofInt, RawRat.mul] at he
  omega

/-! ### Exact `2^(m+1)` reduced denominator arithmetic (adapted in pure core from `TFQM@8938928218` `LorentzBoost.lean`) -/

private theorem two_pow_pos (r : Nat) : 0 < 2 ^ r := by
  induction r with
  | zero => decide
  | succ r ih => rw [Nat.pow_succ]; omega

private theorem two_pow_even {r : Nat} (hr : 1 ≤ r) : 2 ^ r % 2 = 0 := by
  cases r with
  | zero => omega
  | succ k => rw [Nat.pow_succ]; omega

private theorem dvd_two_pow_one_or_even : ∀ (r d : Nat), d ∣ 2 ^ r → d = 1 ∨ 2 ∣ d
  | 0, d, h => by
    obtain ⟨k, hk⟩ := h
    have : d * k = 1 := by simpa using hk.symm
    have hd1 : d = 1 := Nat.eq_one_of_mul_eq_one_right this
    exact Or.inl hd1
  | r + 1, d, h => by
    dec_cases h2 : 2 ∣ d
    · exact Or.inr h2
    · have hodd : d % 2 = 1 := by
        cases hm : d % 2 with
        | zero => exact absurd (Nat.dvd_of_mod_eq_zero hm) h2
        | succ k =>
          have hlt : d % 2 < 2 := Nat.mod_lt d (by decide)
          omega
      obtain ⟨q, hq⟩ := h
      rw [Nat.pow_succ] at hq
      have hq_even : 2 ∣ q := by
        have hmod : (d * q) % 2 = 0 := by rw [← hq]; omega
        rw [Nat.mul_mod, hodd] at hmod
        exact Nat.dvd_of_mod_eq_zero (by omega)
      obtain ⟨q', rfl⟩ := hq_even
      have hd_dvd : d ∣ 2 ^ r := by
        refine ⟨q', ?_⟩
        have : 2 ^ r * 2 = (d * q') * 2 := by
          calc 2 ^ r * 2 = d * (2 * q') := hq
            _ = (d * q') * 2 := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        omega
      exact dvd_two_pow_one_or_even r d hd_dvd

private theorem gcd_two_pow_eq_one_of_odd {x : Nat} (hodd : x % 2 = 1) (r : Nat) :
    Nat.gcd x (2 ^ r) = 1 := by
  have hdvd_r : Nat.gcd x (2 ^ r) ∣ 2 ^ r := Nat.gcd_dvd_right x (2 ^ r)
  rcases dvd_two_pow_one_or_even r (Nat.gcd x (2 ^ r)) hdvd_r with h1 | h2
  · exact h1
  · exfalso
    have h2x : 2 ∣ x := Nat.dvd_trans h2 (Nat.gcd_dvd_left x (2 ^ r))
    have hm : x % 2 = 0 := Nat.mod_eq_zero_of_dvd h2x
    omega

private theorem two_pow_dvd_of_odd_mul_eq {x r d k : Nat} (hodd : x % 2 = 1)
    (heq : x * d = k * 2 ^ r) : 2 ^ r ∣ d := by
  induction r generalizing d k with
  | zero => exact Nat.one_dvd d
  | succ r ih =>
    have h2_xd : 2 ∣ x * d := by
      refine ⟨k * 2 ^ r, ?_⟩
      rw [heq, Nat.pow_succ]
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have h2d : 2 ∣ d := by
      have hm : (x * d) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2_xd
      rw [Nat.mul_mod, hodd] at hm
      exact Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨d', rfl⟩ := h2d
    have heq' : x * d' = k * 2 ^ r := by
      rw [Nat.pow_succ] at heq
      have : (x * d') * 2 = (k * 2 ^ r) * 2 := by
        calc (x * d') * 2 = x * (2 * d') := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          _ = k * (2 ^ r * 2) := heq
          _ = (k * 2 ^ r) * 2 := by simp only [Nat.mul_assoc]
      omega
    obtain ⟨q, hq⟩ := ih heq'
    refine ⟨q, ?_⟩
    rw [hq, Nat.pow_succ]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- **`DER-15031` Part 3b (Exact `2^(m+1)` reduced denominator law, explicit `(t, x)` coordinates):**
On the unit timelike event `e = (1, 0)` in `(t, x)` coordinates (corresponding to `(u, v) = (1, 1)`),
for every `m ≥ 1`:
1. `iterBoost (5/4) (3/4) (1, 0) m = ((2^(2m) + 1) / 2^(m+1), (1 - 2^(2m)) / 2^(m+1))`,
2. Both numerators `2^(2m) + 1` and `2^(2m) - 1` are odd and coprime to `2^(m+1)` (`gcd = 1`),
3. Every positive integer denominator `d` representing either coordinate satisfies `2^(m+1) ∣ d`
   (so `2^(m+1)` is the exact reduced denominator). -/
theorem threeFifths_iter_unit_timelike_exact (m : Nat) (hm : 1 ≤ m) :
    uCoord (1, 0) = 1 ∧
    vCoord (1, 0) = 1 ∧
    iterBoost (5 / 4) (3 / 4) (1, 0) m =
      (natToQ (2 ^ (2 * m) + 1) / natToQ (2 ^ (m + 1)),
       (1 - natToQ (2 ^ (2 * m))) / natToQ (2 ^ (m + 1))) ∧
    (2 ^ (2 * m) + 1) % 2 = 1 ∧
    (2 ^ (2 * m) - 1) % 2 = 1 ∧
    Nat.gcd (2 ^ (2 * m) + 1) (2 ^ (m + 1)) = 1 ∧
    Nat.gcd (2 ^ (2 * m) - 1) (2 ^ (m + 1)) = 1 ∧
    (∀ (n : Int) (d : Nat), 0 < d →
      (iterBoost (5 / 4) (3 / 4) (1, 0) m).1 = (n : Q) / natToQ d → 2 ^ (m + 1) ∣ d) ∧
    (∀ (n : Int) (d : Nat), 0 < d →
      (iterBoost (5 / 4) (3 / 4) (1, 0) m).2 = (n : Q) / natToQ d → 2 ^ (m + 1) ∣ d) := by
  have hlc := iterBoost_lightcone threeFifths_norm (1, 0) m
  have hu1 : uCoord (1, 0) = 1 := by decide +kernel
  have hv1 : vCoord (1, 0) = 1 := by decide +kernel
  rw [three_fifths_doppler, hu1, hv1, Q.mul_one, Q.mul_one] at hlc
  have h2m_ne : natToQ (2 ^ m) ≠ 0 := natToQ_ne_zero (two_pow_pos m)
  have h2m1_ne : natToQ (2 ^ (m + 1)) ≠ 0 := natToQ_ne_zero (two_pow_pos (m + 1))
  have h2sq : natToQ (2 ^ (2 * m)) = natToQ (2 ^ m) * natToQ (2 ^ m) := by
    rw [← natToQ_mul, ← Nat.pow_add, show m + m = 2 * m from by omega]
  have h2succ : natToQ (2 ^ (m + 1)) = 2 * natToQ (2 ^ m) := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, natToQ_mul, natToQ_two]
  have hu_val : uCoord (iterBoost (5 / 4) (3 / 4) (1, 0) m) = natToQ (2 ^ m) := by
    rw [hlc.1, qPow_two_eq_natToQ]
  have hv_val : vCoord (iterBoost (5 / 4) (3 / 4) (1, 0) m) = (natToQ (2 ^ m))⁻¹ := by
    rw [hlc.2, qPow_inv two_ne_zero, qPow_two_eq_natToQ]
  have hcoords : iterBoost (5 / 4) (3 / 4) (1, 0) m =
      (natToQ (2 ^ (2 * m) + 1) / natToQ (2 ^ (m + 1)),
       (1 - natToQ (2 ^ (2 * m))) / natToQ (2 ^ (m + 1))) := by
    rw [← nullToEvent_inv (iterBoost (5 / 4) (3 / 4) (1, 0) m), hu_val, hv_val]
    unfold nullToEvent
    simp only [Prod.mk.injEq]
    constructor
    · rw [Q.eq_div_iff h2m1_ne, h2succ, natToQ_add, natToQ_one, h2sq]
      calc ((natToQ (2 ^ m) + (natToQ (2 ^ m))⁻¹) / 2) * (2 * natToQ (2 ^ m))
        _ = ((natToQ (2 ^ m) + (natToQ (2 ^ m))⁻¹) / 2 * 2) * natToQ (2 ^ m) := by
            generalize (natToQ (2 ^ m) + (natToQ (2 ^ m))⁻¹) / 2 = A
            generalize natToQ (2 ^ m) = B
            rat_ring
        _ = (natToQ (2 ^ m) + (natToQ (2 ^ m))⁻¹) * natToQ (2 ^ m) := by
            rw [Q.div_mul_cancel two_ne_zero]
        _ = natToQ (2 ^ m) * natToQ (2 ^ m) + (natToQ (2 ^ m))⁻¹ * natToQ (2 ^ m) := by
            exact Q.add_mul _ _ _
        _ = natToQ (2 ^ m) * natToQ (2 ^ m) + 1 := by rw [Q.inv_mul_cancel _ h2m_ne]
    · rw [Q.eq_div_iff h2m1_ne, h2succ, h2sq]
      calc (((natToQ (2 ^ m))⁻¹ - natToQ (2 ^ m)) / 2) * (2 * natToQ (2 ^ m))
        _ = (((natToQ (2 ^ m))⁻¹ - natToQ (2 ^ m)) / 2 * 2) * natToQ (2 ^ m) := by
            generalize ((natToQ (2 ^ m))⁻¹ - natToQ (2 ^ m)) / 2 = A
            generalize natToQ (2 ^ m) = B
            rat_ring
        _ = ((natToQ (2 ^ m))⁻¹ - natToQ (2 ^ m)) * natToQ (2 ^ m) := by
            rw [Q.div_mul_cancel two_ne_zero]
        _ = (natToQ (2 ^ m))⁻¹ * natToQ (2 ^ m) - natToQ (2 ^ m) * natToQ (2 ^ m) := by
            exact Q.sub_mul _ _ _
        _ = 1 - natToQ (2 ^ m) * natToQ (2 ^ m) := by rw [Q.inv_mul_cancel _ h2m_ne]
  have h2m_ge : 1 ≤ 2 ^ (2 * m) := two_pow_pos (2 * m)
  have heven : 2 ^ (2 * m) % 2 = 0 := two_pow_even (by omega)
  have hodd_p : (2 ^ (2 * m) + 1) % 2 = 1 := by omega
  have hodd_m : (2 ^ (2 * m) - 1) % 2 = 1 := by omega
  have hgcd_p : Nat.gcd (2 ^ (2 * m) + 1) (2 ^ (m + 1)) = 1 :=
    gcd_two_pow_eq_one_of_odd hodd_p (m + 1)
  have hgcd_m : Nat.gcd (2 ^ (2 * m) - 1) (2 ^ (m + 1)) = 1 :=
    gcd_two_pow_eq_one_of_odd hodd_m (m + 1)
  refine ⟨hu1, hv1, hcoords, hodd_p, hodd_m, hgcd_p, hgcd_m, ?_, ?_⟩
  · intro n d hd hq
    rw [hcoords] at hq
    dsimp only at hq
    have hmul : natToQ (2 ^ (2 * m) + 1) * natToQ d = (n : Q) * natToQ (2 ^ (m + 1)) := by
      have h1 := (Q.div_eq_iff h2m1_ne).mp hq
      have h2 := congrArg (· * natToQ d) h1
      have hdne : natToQ d ≠ 0 := natToQ_ne_zero hd
      have hr : ((n : Q) / natToQ d * natToQ (2 ^ (m + 1))) * natToQ d =
          ((n : Q) / natToQ d * natToQ d) * natToQ (2 ^ (m + 1)) := by
        generalize (n : Q) / natToQ d = A; generalize natToQ (2 ^ (m + 1)) = B
        generalize natToQ d = C; rat_ring
      rw [hr, Q.div_mul_cancel hdne] at h2
      exact h2
    have he := Quotient.exact hmul
    change (((2 ^ (2 * m) + 1 : Nat) : Int) * (d : Int)) * 1 =
      (n * ((2 ^ (m + 1) : Nat) : Int)) * 1 at he
    have hnat : (2 ^ (2 * m) + 1) * d = n.natAbs * 2 ^ (m + 1) := by
      have habs := congrArg Int.natAbs he
      simp only [Int.mul_one, Int.natAbs_mul, Int.natAbs_natCast] at habs
      exact habs
    exact two_pow_dvd_of_odd_mul_eq hodd_p hnat
  · intro n d hd hq
    rw [hcoords] at hq
    dsimp only at hq
    have hneg : 1 - natToQ (2 ^ (2 * m)) = -natToQ (2 ^ (2 * m) - 1) := by
      rw [natToQ_sub h2m_ge, natToQ_one]
      generalize natToQ (2 ^ (2 * m)) = A; rat_ring
    rw [hneg] at hq
    have hmul : (-natToQ (2 ^ (2 * m) - 1)) * natToQ d = (n : Q) * natToQ (2 ^ (m + 1)) := by
      have h1 := (Q.div_eq_iff h2m1_ne).mp hq
      have h2 := congrArg (· * natToQ d) h1
      have hdne : natToQ d ≠ 0 := natToQ_ne_zero hd
      have hr : ((n : Q) / natToQ d * natToQ (2 ^ (m + 1))) * natToQ d =
          ((n : Q) / natToQ d * natToQ d) * natToQ (2 ^ (m + 1)) := by
        generalize (n : Q) / natToQ d = A; generalize natToQ (2 ^ (m + 1)) = B
        generalize natToQ d = C; rat_ring
      rw [hr, Q.div_mul_cancel hdne] at h2
      exact h2
    have he := Quotient.exact hmul
    change ((-((2 ^ (2 * m) - 1 : Nat) : Int)) * (d : Int)) * 1 =
      (n * ((2 ^ (m + 1) : Nat) : Int)) * 1 at he
    have hnat : (2 ^ (2 * m) - 1) * d = n.natAbs * 2 ^ (m + 1) := by
      have habs := congrArg Int.natAbs he
      simp only [Int.mul_one, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast] at habs
      exact habs
    exact two_pow_dvd_of_odd_mul_eq hodd_m hnat

/-! ## 3. `DER-15032` — Uniform `A × B` Grid Sprinkling U-Statistic Moments & Transport vs Re-Sampling -/

/-- The `A × B` null-coordinate grid `{0, ..., A - 1} × {0, ..., B - 1}` (length `A * B`). -/
def gridSites (A B : Nat) : List (Nat × Nat) :=
  (List.range A).flatMap fun u => (List.range B).map fun v => (u, v)

private theorem gridSites_length (A B : Nat) : (gridSites A B).length = A * B := by
  unfold gridSites
  rw [List.length_flatMap]
  have hm : ((List.range A).map fun u => ((List.range B).map fun v => (u, v)).length) =
      (List.range A).map fun _ => B := by
    apply List.map_congr_left
    intro u _
    simp
  rw [hm, listNatSum_map_const, List.length_range]

/-- Distinct weakly coordinate-ordered site comparability indicator on `(u, v)` grid sites
(identical-site ties `(u, v) = (u', v')` are counted as `false` / `0`). -/
def siteComparable (p q : Nat × Nat) : Bool :=
  decide (p ≠ q ∧ ((p.1 ≤ q.1 ∧ p.2 ≤ q.2) ∨ (q.1 ≤ p.1 ∧ q.2 ≤ p.2)))

private theorem siteComparable_symm (p q : Nat × Nat) :
    siteComparable p q = siteComparable q p := by
  unfold siteComparable
  dec_cases h : p ≠ q ∧ ((p.1 ≤ q.1 ∧ p.2 ≤ q.2) ∨ (q.1 ≤ p.1 ∧ q.2 ≤ p.2))
  · have h' : q ≠ p ∧ ((q.1 ≤ p.1 ∧ q.2 ≤ p.2) ∨ (p.1 ≤ q.1 ∧ p.2 ≤ q.2)) :=
      ⟨Ne.symm h.1, h.2.symm⟩
    rw [decide_eq_true h, decide_eq_true h']
  · have h' : ¬ (q ≠ p ∧ ((q.1 ≤ p.1 ∧ q.2 ≤ p.2) ∨ (p.1 ≤ q.1 ∧ p.2 ≤ q.2))) := by
      intro hx; exact h ⟨Ne.symm hx.1, hx.2.symm⟩
    rw [decide_eq_false h, decide_eq_false h']

/-- Number of sites in `sites` comparable with `p`. -/
def siteDeg (sites : List (Nat × Nat)) (p : Nat × Nat) : Nat :=
  (sites.filter (siteComparable p)).length

/-- All `N`-tuples drawn with replacement from `sites` (equal tuple weights `sites.length ^ (-N)`). -/
def allTuples (sites : List (Nat × Nat)) : Nat → List (List (Nat × Nat))
  | 0 => [[]]
  | N + 1 => sites.flatMap fun s => (allTuples sites N).map fun xs => s :: xs

theorem allTuples_length (sites : List (Nat × Nat)) (N : Nat) :
    (allTuples sites N).length = sites.length ^ N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    unfold allTuples
    rw [List.length_flatMap]
    have hm : (sites.map fun s => ((allTuples sites N).map fun xs => s :: xs).length) =
        sites.map fun _ => sites.length ^ N := by
      apply List.map_congr_left
      intro s _
      rw [List.length_map, ih]
    rw [hm, listNatSum_map_const, Nat.pow_succ, Nat.mul_comm]

/-- Count of comparable unordered index pairs `{r, s}` (`r < s`) in a tuple `xs`. -/
def tupleRelCount : List (Nat × Nat) → Nat
  | [] => 0
  | p :: xs => (xs.filter (siteComparable p)).length + tupleRelCount xs

/-- Ordering fraction estimator `\hat{R}_N` on a tuple `xs` of length `N`. -/
def tupleHatR (N : Nat) (xs : List (Nat × Nat)) : Q :=
  (2 : Q) * natToQ (tupleRelCount xs) / (natToQ N * natToQ (N - 1))

/-- Closed-form pair comparability probability `p_{A,B} = ((A + 1)(B + 1) - 4) / (2 A B)`. -/
def pGrid (A B : Nat) : Q :=
  (natToQ (A + 1) * natToQ (B + 1) - 4) / (2 * natToQ A * natToQ B)

/-- Closed-form single-overlap covariance `gamma_{A,B} = (A^2 - 1)(B^2 - 1) / (36 A^2 B^2)`. -/
def gammaGrid (A B : Nat) : Q :=
  (natToQ (A * A - 1) * natToQ (B * B - 1)) /
    (36 * natToQ A * natToQ A * natToQ B * natToQ B)

/-- Closed-form U-statistic variance `V_{A,B,N} = (2 p(1 - p) + 4(N - 2) gamma) / (N (N - 1))`. -/
def varGrid (A B N : Nat) : Q :=
  (2 * pGrid A B * (1 - pGrid A B) + 4 * natToQ (N - 2) * gammaGrid A B) /
    (natToQ N * natToQ (N - 1))

/-- Exact finite-tuple mean of `\hat{R}_N` under equal weights `(A * B)^(-N)` on `(Fin A × Fin B)^N`. -/
def meanR (A B N : Nat) : Q :=
  listQSum ((allTuples (gridSites A B) N).map (tupleHatR N)) / natToQ ((A * B) ^ N)

/-- Exact finite-tuple second moment of `\hat{R}_N` under equal weights `(A * B)^(-N)`. -/
def meanSqR (A B N : Nat) : Q :=
  listQSum ((allTuples (gridSites A B) N).map fun xs => tupleHatR N xs * tupleHatR N xs) /
    natToQ ((A * B) ^ N)

/-- Exact finite-tuple tail fraction `P(|R_N - p_{A,B}| ≥ eps)` under equal weights `(A * B)^(-N)`. -/
def tailFrac (A B N : Nat) (eps : Q) : Q :=
  natToQ (((allTuples (gridSites A B) N).filter fun xs =>
    decide (eps ≤ qAbs (tupleHatR N xs - pGrid A B))).length) / natToQ ((A * B) ^ N)

/-! ### Exact grid degree sums `K_1 = ∑ d(p)` and `K_2 = ∑ d(p)^2` -/

private theorem range_filter_le_length (n u : Nat) (hu : u < n) :
    ((List.range n).filter fun x => decide (x ≤ u)).length = u + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    simp only [List.filter_cons, List.filter_nil]
    dec_cases h : u < n
    · have hfalse : decide (n ≤ u) = false := decide_eq_false (by omega)
      rw [hfalse]
      simp [ih h]
    · have heq : u = n := by omega
      subst heq
      have htrue : decide (u ≤ u) = true := decide_eq_true (Nat.le_refl u)
      have hall : ((List.range u).filter fun x => decide (x ≤ u)) = List.range u := by
        apply filter_eq_self_of_forall
        intro x hx
        have hlt := List.mem_range.mp hx
        exact decide_eq_true (by omega)
      rw [htrue, hall]
      simp

private theorem range_filter_ge_length (n u : Nat) (hu : u < n) :
    ((List.range n).filter fun x => decide (u ≤ x)).length = n - u := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    simp only [List.filter_cons, List.filter_nil]
    have htrue : decide (u ≤ n) = true := decide_eq_true (by omega)
    rw [htrue]
    dec_cases h : u < n
    · rw [ih h]; simp; omega
    · have heq : u = n := by omega
      subst heq
      have hnone : ((List.range u).filter fun x => decide (u ≤ x)) = [] := by
        apply filter_eq_nil_of_forall
        intro x hx h'
        have hlt := List.mem_range.mp hx
        have hle := of_decide_eq_true h'
        omega
      rw [hnone]; simp

private theorem range_filter_eq_length (n u : Nat) (hu : u < n) :
    ((List.range n).filter fun x => decide (x = u)).length = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    simp only [List.filter_cons, List.filter_nil]
    dec_cases h : u < n
    · have hne : decide (n = u) = false := decide_eq_false (by omega)
      rw [hne]; simp [ih h]
    · have heq : u = n := by omega
      subst heq
      have heq' : decide (u = u) = true := decide_eq_true rfl
      have hnone : ((List.range u).filter fun x => decide (x = u)) = [] := by
        apply filter_eq_nil_of_forall
        intro x hx h'
        have hlt := List.mem_range.mp hx
        have hxe := of_decide_eq_true h'
        omega
      rw [heq', hnone]; simp

private theorem siteDeg_grid_formula {A B u v : Nat} (hu : u < A) (hv : v < B) :
    siteDeg (gridSites A B) (u, v) + 2 = (A - u) * (B - v) + (u + 1) * (v + 1) := by
  unfold siteDeg gridSites
  rw [list_filter_length_eq_sum, listNatSum_flatMap]
  -- Pointwise identity for each `(u', v')`:
  -- `[comp (u,v) (u',v')] + 2*[u'=u ∧ v'=v] = [u ≤ u' ∧ v ≤ v'] + [u' ≤ u ∧ v' ≤ v]`
  have hpt : ∀ u' v' : Nat,
      (if siteComparable (u, v) (u', v') then 1 else 0) +
        2 * (if decide (u' = u) && decide (v' = v) then 1 else 0) =
      (if decide (u ≤ u') && decide (v ≤ v') then 1 else 0) +
        (if decide (u' ≤ u) && decide (v' ≤ v) then 1 else 0) := by
    intro u' v'
    unfold siteComparable
    dec_cases h1 : u' = u ∧ v' = v
    · rcases h1 with ⟨rfl, rfl⟩
      simp
    · have hne : (u, v) ≠ (u', v') := by
        intro heq; apply h1
        have := Prod.mk.inj heq
        exact ⟨this.1.symm, this.2.symm⟩
      have hnotboth : ¬ ((u ≤ u' ∧ v ≤ v') ∧ (u' ≤ u ∧ v' ≤ v)) := by
        rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩; exact h1 ⟨by omega, by omega⟩
      have hbd : (decide (u' = u) && decide (v' = v)) = false := by
        cases hdu : decide (u' = u) <;> cases hdv : decide (v' = v) <;> simp_all
      rw [hbd]
      dec_cases hge : u ≤ u' ∧ v ≤ v'
      · have hle : ¬ (u' ≤ u ∧ v' ≤ v) := fun h => hnotboth ⟨hge, h⟩
        have hcomp : ((u, v) ≠ (u', v') ∧ ((u ≤ u' ∧ v ≤ v') ∨ (u' ≤ u ∧ v' ≤ v))) :=
          ⟨hne, Or.inl hge⟩
        have hb1 : (decide (u ≤ u') && decide (v ≤ v')) = true := by
          rw [decide_eq_true hge.1, decide_eq_true hge.2]; rfl
        have hb2 : (decide (u' ≤ u) && decide (v' ≤ v)) = false := by
          dec_cases hd1 : u' ≤ u
          · have hd2 : ¬ (v' ≤ v) := fun h2 => hle ⟨hd1, h2⟩
            rw [decide_eq_true hd1, decide_eq_false hd2]; rfl
          · rw [decide_eq_false hd1]; rfl
        rw [decide_eq_true hcomp, hb1, hb2]; rfl
      · dec_cases hle : u' ≤ u ∧ v' ≤ v
        · have hcomp : ((u, v) ≠ (u', v') ∧ ((u ≤ u' ∧ v ≤ v') ∨ (u' ≤ u ∧ v' ≤ v))) :=
            ⟨hne, Or.inr hle⟩
          have hb1 : (decide (u ≤ u') && decide (v ≤ v')) = false := by
            dec_cases hd1 : u ≤ u'
            · have hd2 : ¬ (v ≤ v') := fun h2 => hge ⟨hd1, h2⟩
              rw [decide_eq_true hd1, decide_eq_false hd2]; rfl
            · rw [decide_eq_false hd1]; rfl
          have hb2 : (decide (u' ≤ u) && decide (v' ≤ v)) = true := by
            rw [decide_eq_true hle.1, decide_eq_true hle.2]; rfl
          rw [decide_eq_true hcomp, hb1, hb2]; rfl
        · have hcomp : ¬ ((u, v) ≠ (u', v') ∧ ((u ≤ u' ∧ v ≤ v') ∨ (u' ≤ u ∧ v' ≤ v))) := by
            rintro ⟨_, h | h⟩
            · exact hge h
            · exact hle h
          have hb1 : (decide (u ≤ u') && decide (v ≤ v')) = false := by
            dec_cases hd1 : u ≤ u'
            · have hd2 : ¬ (v ≤ v') := fun h2 => hge ⟨hd1, h2⟩
              rw [decide_eq_true hd1, decide_eq_false hd2]; rfl
            · rw [decide_eq_false hd1]; rfl
          have hb2 : (decide (u' ≤ u) && decide (v' ≤ v)) = false := by
            dec_cases hd1 : u' ≤ u
            · have hd2 : ¬ (v' ≤ v) := fun h2 => hle ⟨hd1, h2⟩
              rw [decide_eq_true hd1, decide_eq_false hd2]; rfl
            · rw [decide_eq_false hd1]; rfl
          rw [decide_eq_false hcomp, hb1, hb2]; rfl
  have hsum_eq :
      ((List.range A).map fun u' =>
        (((List.range B).map fun v' => (u', v')).map fun q =>
          if siteComparable (u, v) q then 1 else 0).sum).sum +
      2 * ((List.range A).map fun u' =>
        ((List.range B).map fun v' =>
          if decide (u' = u) && decide (v' = v) then 1 else 0).sum).sum =
      ((List.range A).map fun u' =>
        ((List.range B).map fun v' =>
          if decide (u ≤ u') && decide (v ≤ v') then 1 else 0).sum).sum +
      ((List.range A).map fun u' =>
        ((List.range B).map fun v' =>
          if decide (u' ≤ u) && decide (v' ≤ v) then 1 else 0).sum).sum := by
    rw [← listNatSum_map_mul_left, ← listNatSum_map_add, ← listNatSum_map_add]
    apply listNatSum_map_congr
    intro u' _
    rw [List.map_map, ← listNatSum_map_mul_left, ← listNatSum_map_add, ← listNatSum_map_add]
    apply listNatSum_map_congr
    intro v' _
    exact hpt u' v'
  -- Helper to factor separable indicator sums `∑_{u'} ∑_{v'} [p u' && q v'] = |filter p| * |filter q|`
  have hsep : ∀ (p q : Nat → Bool),
      ((List.range A).map fun u' =>
        ((List.range B).map fun v' => if p u' && q v' then 1 else 0).sum).sum =
      ((List.range A).filter p).length * ((List.range B).filter q).length := by
    intro p q
    have hinner : ∀ u' : Nat,
        ((List.range B).map fun v' => if p u' && q v' then 1 else 0).sum =
        (if p u' then 1 else 0) * ((List.range B).filter q).length := by
      intro u'
      cases hp : p u' with
      | false =>
        simp only [Bool.false_and, ↓reduceIte, Nat.zero_mul]
        simpa [Nat.mul_zero] using listNatSum_map_const 0 (List.range B)
      | true =>
        simp only [Bool.true_and, ↓reduceIte, Nat.one_mul]
        exact (list_filter_length_eq_sum (List.range B) q).symm
    rw [listNatSum_map_congr (fun u' _ => hinner u'),
        listNatSum_map_mul_right, ← list_filter_length_eq_sum]
  rw [hsep (fun u' => decide (u' = u)) (fun v' => decide (v' = v)),
      hsep (fun u' => decide (u ≤ u')) (fun v' => decide (v ≤ v')),
      hsep (fun u' => decide (u' ≤ u)) (fun v' => decide (v' ≤ v)),
      range_filter_eq_length A u hu, range_filter_eq_length B v hv,
      range_filter_ge_length A u hu, range_filter_ge_length B v hv,
      range_filter_le_length A u hu, range_filter_le_length B v hv] at hsum_eq
  simpa using hsum_eq

private theorem sum_range_succ (n : Nat) :
    2 * ((List.range n).map fun u => u + 1).sum = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Nat.mul_add, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [← Nat.add_mul]
    simp only [Nat.mul_comm]

private theorem sum_range_rev (n : Nat) :
    2 * ((List.range n).map fun u => n - u).sum = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hstep : ((List.range (n + 1)).map fun u => n + 1 - u).sum =
        ((List.range n).map fun u => n - u).sum + (n + 1) := by
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        Nat.add_sub_cancel_left]
      have h1 : ((List.range n).map fun u => n + 1 - u).sum =
          ((List.range n).map fun u => (n - u) + 1).sum := by
        apply listNatSum_map_congr
        intro u hu
        have hlt := List.mem_range.mp hu
        omega
      rw [h1, listNatSum_map_add, listNatSum_map_const, List.length_range, Nat.mul_one]
      have heq : (List.map (HSub.hSub n) (List.range n)) = (List.map (fun u => n - u) (List.range n)) := rfl
      rw [heq]
      omega
    rw [hstep, Nat.mul_add, ih, ← Nat.add_mul]
    simp only [Nat.mul_comm]

private theorem sum_range_id (m : Nat) :
    2 * ((List.range m).map fun u : Nat => u).sum = m * (m - 1) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Nat.mul_add, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    cases k with
    | zero => rfl
    | succ j =>
      simp only [Nat.add_sub_cancel]
      have : (j + 1) * j + 2 * (j + 1) = (j + 2) * (j + 1) := by
        simp only [Nat.add_mul, Nat.mul_add]; omega
      exact this

private theorem sum_range_sq (m : Nat) :
    6 * ((List.range m).map fun u : Nat => u * u).sum = m * (m - 1) * (2 * m - 1) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Nat.mul_add, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    cases k with
    | zero => rfl
    | succ j =>
      simp only [Nat.add_sub_cancel]
      have h1 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
      have h2 : 2 * (j + 2) - 1 = 2 * j + 3 := by omega
      rw [h1, h2]
      have hl : (j + 1) * j * (2 * j + 1) + 6 * ((j + 1) * (j + 1)) =
          (j + 1) * (j * (2 * j + 1) + 6 * (j + 1)) := by
        rw [Nat.mul_add (j + 1) (j * (2 * j + 1)) (6 * (j + 1))]
        have h6 : (j + 1) * (6 * (j + 1)) = 6 * ((j + 1) * (j + 1)) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]
        rw [Nat.mul_assoc (j + 1) j (2 * j + 1), h6]
      have hr : (j + 2) * (j + 1) * (2 * j + 3) = (j + 1) * ((j + 2) * (2 * j + 3)) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm]
      have hmid : j * (2 * j + 1) + 6 * (j + 1) = (j + 2) * (2 * j + 3) := by
        have e1 : j * (2 * j + 1) = 2 * (j * j) + j := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
        have e2 : (j + 2) * (2 * j + 3) = 2 * (j * j) + 7 * j + 6 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          have a1 : j * (2 * j) = 2 * (j * j) := Nat.mul_left_comm j 2 j
          have a2 : 2 * (2 * j) = 4 * j := by omega
          have a3 : j * 3 = 3 * j := Nat.mul_comm j 3
          omega
        omega
      rw [hl, hr, hmid]

private theorem sum_range_centered_int_sq (n : Nat) :
    3 * ((List.range n).map fun u : Nat =>
      ((2 * (u : Int) + 1 - (n : Int)) * (2 * (u : Int) + 1 - (n : Int))).toNat).sum =
    n * (n * n - 1) := by
  have hS1 := sum_range_id n
  have hS2 := sum_range_sq n
  have hterm : ∀ u ∈ List.range n,
      (((2 * (u : Int) + 1 - (n : Int)) * (2 * (u : Int) + 1 - (n : Int))).toNat : Int) =
      4 * (u : Int) * (u : Int) + 4 * (1 - (n : Int)) * (u : Int) + ((n : Int) - 1) * ((n : Int) - 1) := by
    intro u _
    rw [Int.toNat_of_nonneg (int_sq_nonneg _)]
    have h4 : (4 : Int) = 2 + 2 := rfl
    have h22 : (2 : Int) * 2 = 4 := rfl
    generalize (u : Int) = U; generalize (n : Int) = N
    calc (2 * U + 1 - N) * (2 * U + 1 - N)
      _ = (2 * 2) * (U * U) + (2 + 2) * (1 - N) * U + (N - 1) * (N - 1) := by int_ring
      _ = 4 * U * U + 4 * (1 - N) * U + (N - 1) * (N - 1) := by rw [h22, ← h4]; int_ring
  have hsum_int : ∀ (l : List Nat) (f : Nat → Nat),
      ((l.map f).sum : Int) = (l.map fun x : Nat => (f x : Int)).sum := by
    intro l f
    induction l with
    | nil => rfl
    | cons a as ih => simp [ih]
  have hlin : ∀ (a b c : Int) (l : List Nat),
      (l.map fun u : Nat => a * (u : Int) * (u : Int) + b * (u : Int) + c).sum =
      a * (((l.map fun u : Nat => u * u).sum : Nat) : Int) +
        b * (((l.map fun u : Nat => u).sum : Nat) : Int) + c * (l.length : Int) := by
    intro a b c l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Int.natCast_add, Int.natCast_mul]
      int_ring
  have hcast :
      (((List.range n).map fun u : Nat =>
        ((2 * (u : Int) + 1 - (n : Int)) * (2 * (u : Int) + 1 - (n : Int))).toNat).sum : Int) =
      4 * (((List.range n).map fun u : Nat => u * u).sum : Int) +
      4 * (1 - (n : Int)) * (((List.range n).map fun u : Nat => u).sum : Int) +
      ((n : Int) - 1) * ((n : Int) - 1) * (n : Int) := by
    rw [hsum_int]
    have hcongr : ((List.range n).map fun u : Nat =>
          (((2 * (u : Int) + 1 - (n : Int)) * (2 * (u : Int) + 1 - (n : Int))).toNat : Int)) =
        ((List.range n).map fun u : Nat =>
          4 * (u : Int) * (u : Int) + 4 * (1 - (n : Int)) * (u : Int) +
            ((n : Int) - 1) * ((n : Int) - 1)) := by
      apply List.map_congr_left
      exact hterm
    rw [hcongr, hlin, List.length_range]
  cases n with
  | zero => rfl
  | succ k =>
    have hS1i : 2 * (((List.range (k + 1)).map fun u : Nat => u).sum : Int) =
        ((k + 1 : Nat) : Int) * (k : Int) := by
      have := congrArg (fun x : Nat => (x : Int)) hS1
      simpa using this
    have hS2i : 6 * (((List.range (k + 1)).map fun u : Nat => u * u).sum : Int) =
        ((k + 1 : Nat) : Int) * (k : Int) * (2 * (k : Int) + 1) := by
      have := congrArg (fun x : Nat => (x : Int)) hS2
      have he : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [he] at this
      simpa [Int.natCast_add, Int.natCast_mul] using this
    have h6 := congrArg (6 * ·) hcast
    have h6_rhs :
        6 * (4 * (((List.range (k + 1)).map fun u : Nat => u * u).sum : Int) +
          4 * (1 - ((k + 1 : Nat) : Int)) * (((List.range (k + 1)).map fun u : Nat => u).sum : Int) +
          (((k + 1 : Nat) : Int) - 1) * (((k + 1 : Nat) : Int) - 1) * ((k + 1 : Nat) : Int)) =
        4 * (6 * (((List.range (k + 1)).map fun u : Nat => u * u).sum : Int)) +
        12 * (1 - ((k + 1 : Nat) : Int)) * (2 * (((List.range (k + 1)).map fun u : Nat => u).sum : Int)) +
        6 * (((k + 1 : Nat) : Int) - 1) * (((k + 1 : Nat) : Int) - 1) * ((k + 1 : Nat) : Int) := by
      generalize (((List.range (k + 1)).map fun u : Nat => u * u).sum : Int) = A
      generalize (((List.range (k + 1)).map fun u : Nat => u).sum : Int) = B
      generalize ((k + 1 : Nat) : Int) = M
      have tA : (6 : Int) * (4 * A) = 4 * (6 * A) := by
        have c : (6 : Int) * 4 = 4 * 6 := rfl
        rw [← Int.mul_assoc, c, Int.mul_assoc]
      have tB : (6 : Int) * (4 * (1 - M) * B) = 12 * (1 - M) * (2 * B) := by
        have c : (6 : Int) * 4 = 12 * 2 := rfl
        calc (6 : Int) * (4 * (1 - M) * B) = (6 * 4) * ((1 - M) * B) := by int_ring
          _ = (12 * 2) * ((1 - M) * B) := by rw [c]
          _ = 12 * (1 - M) * (2 * B) := by int_ring
      have tC : (6 : Int) * ((M - 1) * (M - 1) * M) = 6 * (M - 1) * (M - 1) * M := by int_ring
      rw [Int.mul_add, Int.mul_add, tA, tB, tC]
    rw [h6_rhs, hS2i, hS1i] at h6
    have hfin : 4 * (((k + 1 : Nat) : Int) * (k : Int) * (2 * (k : Int) + 1)) +
        12 * (1 - ((k + 1 : Nat) : Int)) * (((k + 1 : Nat) : Int) * (k : Int)) +
        6 * (((k + 1 : Nat) : Int) - 1) * (((k + 1 : Nat) : Int) - 1) * ((k + 1 : Nat) : Int) =
        2 * (((k + 1 : Nat) : Int) * (((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int) - 1)) := by
      simp only [Int.natCast_add, Int.natCast_one]
      generalize (k : Int) = K
      have e1 : (1 : Int) - (K + 1) = -K := by omega
      have e2 : (K + 1 : Int) - 1 = K := by omega
      have e3 : (K + 1 : Int) * (K + 1) - 1 = K * K + 2 * K := by int_ring
      rw [e1, e2, e3]
      have h8 : (4 : Int) * 2 = 8 := rfl
      have h4 : (2 : Int) * 2 = 4 := rfl
      have hl : 4 * ((K + 1) * K * (2 * K + 1)) + 12 * (-K) * ((K + 1) * K) + 6 * K * K * (K + 1) =
          (K + 1) * K * (2 * K + 4) := by
        have t1 : 4 * ((K + 1) * K * (2 * K + 1)) = (K + 1) * K * (8 * K + 4) := by
          calc 4 * ((K + 1) * K * (2 * K + 1)) = (K + 1) * K * ((4 * 2) * K + 4) := by int_ring
            _ = (K + 1) * K * (8 * K + 4) := by rw [h8]
        have t2 : 12 * (-K) * ((K + 1) * K) = (K + 1) * K * (-12 * K) := by int_ring
        have t3 : 6 * K * K * (K + 1) = (K + 1) * K * (6 * K) := by int_ring
        rw [t1, t2, t3, ← Int.mul_add, ← Int.mul_add]
        congr 1; omega
      have hr : 2 * ((K + 1) * (K * K + 2 * K)) = (K + 1) * K * (2 * K + 4) := by
        calc 2 * ((K + 1) * (K * K + 2 * K)) = (K + 1) * K * (2 * K + (2 * 2)) := by int_ring
          _ = (K + 1) * K * (2 * K + 4) := by rw [h4]
      rw [hl, hr]
    rw [hfin] at h6
    have hsub1 : (((k + 1) * ((k + 1) * (k + 1) - 1) : Nat) : Int) =
        ((k + 1 : Nat) : Int) * (((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int) - 1) := by
      have hge : 1 ≤ (k + 1) * (k + 1) := Nat.mul_pos (by omega) (by omega)
      rw [Int.natCast_mul, Int.ofNat_sub hge, Int.natCast_mul]
      rfl
    omega

/-- Exact first degree sum on the `A × B` grid: `2 * K_1 = A * B * ((A + 1) * (B + 1) - 4)`. -/
theorem grid_K1_closed (A B : Nat) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    2 * ((gridSites A B).map (siteDeg (gridSites A B))).sum =
      A * B * ((A + 1) * (B + 1) - 4) := by
  have hplus : ((gridSites A B).map fun p => siteDeg (gridSites A B) p + 2).sum =
      ((gridSites A B).map (siteDeg (gridSites A B))).sum + 2 * (A * B) := by
    rw [listNatSum_map_add, listNatSum_map_const, gridSites_length, Nat.mul_comm (A * B) 2]
  have hgrid : ((gridSites A B).map fun p => siteDeg (gridSites A B) p + 2).sum =
      ((List.range A).map fun u =>
        ((List.range B).map fun v => (A - u) * (B - v) + (u + 1) * (v + 1)).sum).sum := by
    unfold gridSites
    rw [listNatSum_flatMap]
    apply listNatSum_map_congr
    intro u hu
    rw [List.map_map]
    apply listNatSum_map_congr
    intro v hv
    exact siteDeg_grid_formula (List.mem_range.mp hu) (List.mem_range.mp hv)
  have hfact : 2 * ((List.range A).map fun u =>
        ((List.range B).map fun v => (A - u) * (B - v) + (u + 1) * (v + 1)).sum).sum =
      A * B * ((A + 1) * (B + 1)) := by
    have hsplit : ((List.range A).map fun u =>
        ((List.range B).map fun v => (A - u) * (B - v) + (u + 1) * (v + 1)).sum).sum =
        ((List.range A).map fun u => A - u).sum * ((List.range B).map fun v => B - v).sum +
        ((List.range A).map fun u => u + 1).sum * ((List.range B).map fun v => v + 1).sum := by
      have h1 : ∀ u : Nat,
          ((List.range B).map fun v => (A - u) * (B - v) + (u + 1) * (v + 1)).sum =
          (A - u) * ((List.range B).map fun v => B - v).sum +
          (u + 1) * ((List.range B).map fun v => v + 1).sum := by
        intro u
        rw [listNatSum_map_add, listNatSum_map_mul_left, listNatSum_map_mul_left]
      rw [listNatSum_map_congr (fun u _ => h1 u), listNatSum_map_add,
          listNatSum_map_mul_right, listNatSum_map_mul_right]
    rw [hsplit]
    have h4 : 4 * (((List.range A).map fun u => A - u).sum * ((List.range B).map fun v => B - v).sum +
        ((List.range A).map fun u => u + 1).sum * ((List.range B).map fun v => v + 1).sum) =
        (2 * ((List.range A).map fun u => A - u).sum) * (2 * ((List.range B).map fun v => B - v).sum) +
        (2 * ((List.range A).map fun u => u + 1).sum) * (2 * ((List.range B).map fun v => v + 1).sum) := by
      generalize ((List.range A).map fun u => A - u).sum = X1
      generalize ((List.range B).map fun v => B - v).sum = Y1
      generalize ((List.range A).map fun u => u + 1).sum = X2
      generalize ((List.range B).map fun v => v + 1).sum = Y2
      have h4_eq : ∀ x y : Nat, 4 * (x * y) = (2 * x) * (2 * y) := by
        intro x y
        have h22 : 4 = 2 * 2 := rfl
        rw [h22]
        simp only [Nat.mul_assoc, Nat.mul_left_comm]
      rw [Nat.mul_add, h4_eq X1 Y1, h4_eq X2 Y2]
    rw [sum_range_rev A, sum_range_rev B, sum_range_succ A, sum_range_succ B] at h4
    have h4' : 2 * (2 * (((List.range A).map fun u => A - u).sum * ((List.range B).map fun v => B - v).sum +
        ((List.range A).map fun u => u + 1).sum * ((List.range B).map fun v => v + 1).sum)) =
        2 * (A * B * ((A + 1) * (B + 1))) := by
      calc 2 * (2 * _) = 4 * _ := by rw [← Nat.mul_assoc]
        _ = A * (A + 1) * (B * (B + 1)) + A * (A + 1) * (B * (B + 1)) := h4
        _ = 2 * (A * B * ((A + 1) * (B + 1))) := by
            have e : A * (A + 1) * (B * (B + 1)) = A * B * ((A + 1) * (B + 1)) := by
              simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
            rw [e]; omega
    omega
  have hge4 : 4 ≤ (A + 1) * (B + 1) :=
    Nat.mul_le_mul (show 2 ≤ A + 1 by omega) (show 2 ≤ B + 1 by omega)
  have hmul_sub : A * B * ((A + 1) * (B + 1) - 4) = A * B * ((A + 1) * (B + 1)) - 4 * (A * B) := by
    rw [Nat.mul_sub, Nat.mul_comm (A * B) 4]
  rw [hmul_sub, ← hfact, ← hgrid, hplus]
  omega

/-- Centered degree identity on each grid site `(u, v)` (`u < A, v < B`):
`d(u, v) - mu = (2u + 1 - A)(2v + 1 - B) / 2` where `mu = ((A + 1)(B + 1) - 4) / 2`. -/
private theorem siteDeg_centered_Q {A B u v : Nat} (hu : u < A) (hv : v < B) :
    natToQ (siteDeg (gridSites A B) (u, v)) - (natToQ (A + 1) * natToQ (B + 1) - 4) / 2 =
      ((2 * natToQ u + 1 - natToQ A) * (2 * natToQ v + 1 - natToQ B)) / 2 := by
  have hd := siteDeg_grid_formula hu hv
  have hdQ : natToQ (siteDeg (gridSites A B) (u, v)) + 2 =
      (natToQ A - natToQ u) * (natToQ B - natToQ v) + (natToQ u + 1) * (natToQ v + 1) := by
    have hq := congrArg natToQ hd
    rw [natToQ_add, natToQ_two, natToQ_add, natToQ_mul, natToQ_mul,
        natToQ_sub (Nat.le_of_lt hu), natToQ_sub (Nat.le_of_lt hv),
        natToQ_add, natToQ_add, natToQ_one] at hq
    exact hq
  have hd_sol : natToQ (siteDeg (gridSites A B) (u, v)) =
      (natToQ A - natToQ u) * (natToQ B - natToQ v) + (natToQ u + 1) * (natToQ v + 1) - 2 := by
    have := congrArg (· - 2) hdQ
    have hl : natToQ (siteDeg (gridSites A B) (u, v)) + 2 - 2 =
        natToQ (siteDeg (gridSites A B) (u, v)) := by
      generalize natToQ (siteDeg (gridSites A B) (u, v)) = X; rat_ring
    rwa [hl] at this
  rw [hd_sol]
  rw [natToQ_add, natToQ_add, natToQ_one, Q.eq_div_iff two_ne_zero]
  rw [Q.sub_mul, Q.div_mul_cancel two_ne_zero]
  generalize natToQ A = QA; generalize natToQ B = QB
  generalize natToQ u = QU; generalize natToQ v = QV
  have eL : ((QA - QU) * (QB - QV) + (QU + 1) * (QV + 1) - 2) * 2 =
      2 * (QA * QB) - 2 * (QA * QV) - 2 * (QB * QU) + 4 * (QU * QV) + 2 * QU + 2 * QV - 2 := by
    have c4 : (4 : Q) = 2 + 2 := by decide +kernel
    have c12 : (1 : Q) + -2 = -1 := by decide +kernel
    have c11 : (-1 : Q) + -1 = -2 := by decide +kernel
    have e1 : (QA - QU) * (QB - QV) + (QU + 1) * (QV + 1) - 2 =
        QA * QB - QA * QV - QB * QU + 2 * (QU * QV) + QU + QV + (1 + -2) := by
      rat_ring
    rw [e1, c12]
    generalize QA * QB = P1; generalize QA * QV = P2; generalize QB * QU = P3; generalize QU * QV = P4
    calc (P1 - P2 - P3 + 2 * P4 + QU + QV + -1) * 2
      _ = 2 * P1 - 2 * P2 - 2 * P3 + (2 + 2) * P4 + 2 * QU + 2 * QV + (-1 + -1) := by rat_ring
      _ = 2 * P1 - 2 * P2 - 2 * P3 + 4 * P4 + 2 * QU + 2 * QV - 2 := by
          rw [← c4, c11, ← Q.sub_eq_add_neg _ 2]
  have eM : (QA + 1) * (QB + 1) - 4 = QA * QB + QA + QB - 3 := by
    have c3 : (3 : Q) = 4 - 1 := by decide +kernel
    rw [c3]; rat_ring
  have eR : (2 * QU + 1 - QA) * (2 * QV + 1 - QB) =
      4 * (QU * QV) + 2 * QU + 2 * QV - 2 * (QA * QV) - 2 * (QB * QU) + QA * QB - QA - QB + 1 := by
    have c4 : (4 : Q) = 2 * 2 := by decide +kernel
    rw [c4]; rat_ring
  rw [eL, eM, eR]
  have c1 : (-2 : Q) + 3 = 1 := by decide +kernel
  generalize QA * QB = P1
  generalize 4 * (QU * QV) = F4
  generalize 2 * QU = U2; generalize 2 * QV = V2
  generalize 2 * (QA * QV) = B2; generalize 2 * (QB * QU) = C2
  have hL1 : 2 * P1 - B2 - C2 + F4 + U2 + V2 - 2 =
      (F4 + U2 + V2 - B2 - C2) + 2 * P1 - 2 := by
    have hre : 2 * P1 - B2 - C2 + F4 + U2 + V2 = (F4 + U2 + V2 - B2 - C2) + 2 * P1 := by
      generalize 2 * P1 = A2
      calc A2 - B2 - C2 + F4 + U2 + V2
        _ = (A2 - B2 - C2) + (F4 + U2 + V2) := by generalize A2 - B2 - C2 = X; rat_ring
        _ = ((F4 + U2 + V2) - B2 - C2) + A2 := by generalize F4 + U2 + V2 = S; rat_ring
    rw [hre]
  have hR1 : F4 + U2 + V2 - B2 - C2 + P1 - QA - QB + 1 =
      (F4 + U2 + V2 - B2 - C2) + (P1 - QA - QB + 1) := by
    generalize F4 + U2 + V2 - B2 - C2 = T; rat_ring
  rw [hL1, hR1]
  generalize F4 + U2 + V2 - B2 - C2 = T
  calc (T + 2 * P1 - 2) - (P1 + QA + QB - 3)
    _ = T + (P1 - QA - QB) + (-2 + 3) := by rat_ring
    _ = T + (P1 - QA - QB + 1) := by rw [c1]; rat_ring

/-- Exact sum of squared centered degree deviations on the `A × B` grid:
`∑_{p ∈ G} (d(p) - mu)^2 = A(A^2 - 1) B(B^2 - 1) / 36`. -/
private theorem grid_centered_dev_sq_Q (A B : Nat) :
    listQSum ((gridSites A B).map fun p =>
      (natToQ (siteDeg (gridSites A B) p) - (natToQ (A + 1) * natToQ (B + 1) - 4) / 2) *
      (natToQ (siteDeg (gridSites A B) p) - (natToQ (A + 1) * natToQ (B + 1) - 4) / 2)) =
    (natToQ A * natToQ (A * A - 1) * natToQ B * natToQ (B * B - 1)) / 36 := by
  have hsq_nat : ∀ (n u : Nat),
      (2 * natToQ u + 1 - natToQ n) * (2 * natToQ u + 1 - natToQ n) =
      natToQ (((2 * (u : Int) + 1 - (n : Int)) * (2 * (u : Int) + 1 - (n : Int))).toNat) := by
    intro n u
    unfold natToQ
    rw [Int.toNat_of_nonneg (int_sq_nonneg _)]
    apply Quotient.sound
    change RawRat.equiv _ _
    dsimp [RawRat.equiv, RawRat.mul, RawRat.sub, RawRat.add, RawRat.ofInt]
    int_ring
  let fA (u : Nat) : Nat := ((2 * (u : Int) + 1 - (A : Int)) * (2 * (u : Int) + 1 - (A : Int))).toNat
  let fB (v : Nat) : Nat := ((2 * (v : Int) + 1 - (B : Int)) * (2 * (v : Int) + 1 - (B : Int))).toNat
  have hsum_flat :
      listQSum ((gridSites A B).map fun p =>
        (natToQ (siteDeg (gridSites A B) p) - (natToQ (A + 1) * natToQ (B + 1) - 4) / 2) *
        (natToQ (siteDeg (gridSites A B) p) - (natToQ (A + 1) * natToQ (B + 1) - 4) / 2)) =
      natToQ (((List.range A).map fA).sum * ((List.range B).map fB).sum) / 4 := by
    have hterm_eq : ∀ p ∈ gridSites A B,
        (natToQ (siteDeg (gridSites A B) p) - (natToQ (A + 1) * natToQ (B + 1) - 4) / 2) *
        (natToQ (siteDeg (gridSites A B) p) - (natToQ (A + 1) * natToQ (B + 1) - 4) / 2) =
        natToQ (fA p.1 * fB p.2) / 4 := by
      intro p hp
      unfold gridSites at hp
      obtain ⟨u, hu, hpm⟩ := List.mem_flatMap.mp hp
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hpm
      rw [siteDeg_centered_Q (List.mem_range.mp hu) (List.mem_range.mp hv), Q.div_mul_div]
      have h22 : (2 : Q) * 2 = 4 := rfl
      rw [h22, natToQ_mul, ← hsq_nat A u, ← hsq_nat B v]
      congr 1
      generalize (2 * natToQ u + 1 - natToQ A) = X
      generalize (2 * natToQ v + 1 - natToQ B) = Y
      rat_ring
    have hmap_eq : ((gridSites A B).map fun p =>
          (natToQ (siteDeg (gridSites A B) p) - (natToQ (A + 1) * natToQ (B + 1) - 4) / 2) *
          (natToQ (siteDeg (gridSites A B) p) - (natToQ (A + 1) * natToQ (B + 1) - 4) / 2)) =
        ((gridSites A B).map fun p => natToQ (fA p.1 * fB p.2) * (4 : Q)⁻¹) := by
      apply List.map_congr_left
      intro p hp
      rw [hterm_eq p hp, Q.div_def]
    rw [hmap_eq, listQSum_map_mul_right, listQSum_map_natToQ, ← Q.div_def]
    apply congrArg (fun k => natToQ k / 4)
    unfold gridSites
    rw [listNatSum_flatMap]
    have hinner : ∀ u : Nat,
        (((List.range B).map fun v => (u, v)).map fun p => fA p.1 * fB p.2).sum =
        fA u * ((List.range B).map fB).sum := by
      intro u
      rw [List.map_map]
      dsimp only [Function.comp_def]
      exact listNatSum_map_mul_left (fA u) (List.range B) fB
    rw [listNatSum_map_congr (fun u _ => hinner u), listNatSum_map_mul_right]
  rw [hsum_flat]
  have hSA := sum_range_centered_int_sq A
  have hSB := sum_range_centered_int_sq B
  have h9 : 9 * (((List.range A).map fA).sum * ((List.range B).map fB).sum) =
      A * (A * A - 1) * (B * (B * B - 1)) := by
    have c9 : 9 = 3 * 3 := rfl
    calc 9 * (((List.range A).map fA).sum * ((List.range B).map fB).sum)
      _ = (3 * ((List.range A).map fA).sum) * (3 * ((List.range B).map fB).sum) := by
          rw [c9]
          generalize ((List.range A).map fA).sum = X
          generalize ((List.range B).map fB).sum = Y
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = _ := by rw [hSA, hSB]
  have h9Q : (9 : Q) * natToQ (((List.range A).map fA).sum * ((List.range B).map fB).sum) =
      natToQ A * natToQ (A * A - 1) * natToQ B * natToQ (B * B - 1) := by
    have c9 : (9 : Q) = natToQ 9 := rfl
    rw [c9, ← natToQ_mul, h9, natToQ_mul, natToQ_mul, natToQ_mul]
    generalize natToQ A = QA; generalize natToQ (A * A - 1) = QAA
    generalize natToQ B = QB; generalize natToQ (B * B - 1) = QBB
    rat_ring
  rw [← h9Q, Q.div_eq_iff (by decide : (4 : Q) ≠ 0)]
  apply q_mul_cancel_right (by decide : (9 : Q) ≠ 0)
  have h36 : (36 : Q) = 4 * 9 := rfl
  calc natToQ (((List.range A).map fA).sum * ((List.range B).map fB).sum) * 9
    _ = 9 * natToQ (((List.range A).map fA).sum * ((List.range B).map fB).sum) := Q.mul_comm _ _
    _ = 9 * natToQ (((List.range A).map fA).sum * ((List.range B).map fB).sum) / 36 * 36 :=
        (Q.div_mul_cancel (by decide : (36 : Q) ≠ 0)).symm
    _ = 9 * natToQ (((List.range A).map fA).sum * ((List.range B).map fB).sum) / 36 * 4 * 9 := by
        rw [h36, Q.mul_assoc]

/-- Exact second degree sum on the `A × B` grid (expressed in `Q` via centered variance):
`K_2 / (A * B)^3 = pGrid A B ^ 2 + gammaGrid A B`. -/
theorem grid_K2_closed_Q (A B : Nat) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    natToQ ((gridSites A B).map fun p => siteDeg (gridSites A B) p * siteDeg (gridSites A B) p).sum /
      natToQ ((A * B) ^ 3) =
    pGrid A B * pGrid A B + gammaGrid A B := by
  let D := A * B
  have hD_pos : 0 < D := Nat.mul_pos (by omega) (by omega)
  have hA_ne : natToQ A ≠ 0 := natToQ_ne_zero (by omega)
  have hB_ne : natToQ B ≠ 0 := natToQ_ne_zero (by omega)
  have hD_ne : natToQ D ≠ 0 := natToQ_ne_zero hD_pos
  have hD_eq : natToQ D = natToQ A * natToQ B := natToQ_mul A B
  let mu : Q := (natToQ (A + 1) * natToQ (B + 1) - 4) / 2
  have hp_eq : pGrid A B = mu / natToQ D := by
    unfold pGrid
    rw [hD_eq, Q.eq_div_iff (Q.mul_ne_zero hA_ne hB_ne)]
    dsimp [mu]
    have hden : (2 : Q) * natToQ A * natToQ B ≠ 0 :=
      Q.mul_ne_zero (Q.mul_ne_zero two_ne_zero hA_ne) hB_ne
    apply q_mul_cancel_right two_ne_zero
    rw [Q.div_mul_cancel two_ne_zero]
    calc (natToQ (A + 1) * natToQ (B + 1) - 4) / (2 * natToQ A * natToQ B) *
          (natToQ A * natToQ B) * 2
      _ = (natToQ (A + 1) * natToQ (B + 1) - 4) / (2 * natToQ A * natToQ B) *
            (2 * natToQ A * natToQ B) := by
          generalize (natToQ (A + 1) * natToQ (B + 1) - 4) / (2 * natToQ A * natToQ B) = P
          generalize natToQ A = QA; generalize natToQ B = QB; rat_ring
      _ = natToQ (A + 1) * natToQ (B + 1) - 4 := Q.div_mul_cancel hden
  have hdev_sq :
      listQSum ((gridSites A B).map fun p =>
        (natToQ (siteDeg (gridSites A B) p) - mu) * (natToQ (siteDeg (gridSites A B) p) - mu)) =
      (natToQ A * natToQ (A * A - 1) * natToQ B * natToQ (B * B - 1)) / 36 :=
    grid_centered_dev_sq_Q A B
  -- Expand `∑ (d(p) - mu)^2 = ∑ d(p)^2 - 2 * mu * ∑ d(p) + D * mu^2`, using `∑ d(p) = D * mu`!
  have hK1_Q : listQSum ((gridSites A B).map fun p => natToQ (siteDeg (gridSites A B) p)) =
      natToQ D * mu := by
    rw [listQSum_map_natToQ]
    have hK1 := grid_K1_closed A B hA hB
    have hge4 : 4 ≤ (A + 1) * (B + 1) :=
      Nat.mul_le_mul (show 2 ≤ A + 1 by omega) (show 2 ≤ B + 1 by omega)
    have hK1q : (2 : Q) * natToQ ((gridSites A B).map (siteDeg (gridSites A B))).sum =
        natToQ D * (natToQ (A + 1) * natToQ (B + 1) - 4) := by
      have c2 : (2 : Q) = natToQ 2 := rfl
      have c4 : (4 : Q) = natToQ 4 := rfl
      rw [c2, ← natToQ_mul, hK1, natToQ_mul, natToQ_sub hge4, natToQ_mul (A + 1) (B + 1), c4]
    dsimp [mu]
    apply q_mul_cancel_left two_ne_zero
    rw [hK1q]
    calc natToQ D * (natToQ (A + 1) * natToQ (B + 1) - 4)
      _ = natToQ D * ((natToQ (A + 1) * natToQ (B + 1) - 4) / 2 * 2) := by
          rw [Q.div_mul_cancel two_ne_zero]
      _ = 2 * (natToQ D * ((natToQ (A + 1) * natToQ (B + 1) - 4) / 2)) := by
          generalize natToQ D = QD
          generalize (natToQ (A + 1) * natToQ (B + 1) - 4) / 2 = M
          rat_ring
  have hexpand :
      listQSum ((gridSites A B).map fun p =>
        (natToQ (siteDeg (gridSites A B) p) - mu) * (natToQ (siteDeg (gridSites A B) p) - mu)) =
      natToQ ((gridSites A B).map fun p => siteDeg (gridSites A B) p * siteDeg (gridSites A B) p).sum -
        natToQ D * (mu * mu) := by
    have hpt : ((gridSites A B).map fun p =>
        (natToQ (siteDeg (gridSites A B) p) - mu) * (natToQ (siteDeg (gridSites A B) p) - mu)) =
        ((gridSites A B).map fun p =>
          (natToQ (siteDeg (gridSites A B) p * siteDeg (gridSites A B) p) + mu * mu) -
            (2 * mu) * natToQ (siteDeg (gridSites A B) p)) := by
      apply List.map_congr_left
      intro p _
      rw [natToQ_mul]
      generalize natToQ (siteDeg (gridSites A B) p) = X
      generalize mu = M
      rat_ring
    rw [hpt, listQSum_map_sub, listQSum_map_add, listQSum_map_natToQ,
        listQSum_map_const, gridSites_length, listQSum_map_mul_left, hK1_Q]
    generalize natToQ ((gridSites A B).map fun p => siteDeg (gridSites A B) p * siteDeg (gridSites A B) p).sum = K2
    generalize natToQ D = QD
    generalize mu = M
    rat_ring
  -- Divide by `D^3`!
  have hD3_eq : natToQ (D ^ 3) = natToQ D * natToQ D * natToQ D := by
    have e3 : D ^ 3 = D * D * D := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [e3, natToQ_mul, natToQ_mul]
  have hD3_ne : natToQ (D ^ 3) ≠ 0 := by
    rw [hD3_eq]; exact Q.mul_ne_zero (Q.mul_ne_zero hD_ne hD_ne) hD_ne
  rw [Q.div_eq_iff hD3_ne, hp_eq]
  have hK2_eq :
      natToQ ((gridSites A B).map fun p => siteDeg (gridSites A B) p * siteDeg (gridSites A B) p).sum =
      natToQ D * (mu * mu) + (natToQ A * natToQ (A * A - 1) * natToQ B * natToQ (B * B - 1)) / 36 := by
    have h1 : natToQ ((gridSites A B).map fun p => siteDeg (gridSites A B) p * siteDeg (gridSites A B) p).sum -
        natToQ D * (mu * mu) =
        (natToQ A * natToQ (A * A - 1) * natToQ B * natToQ (B * B - 1)) / 36 := by
      rw [← hexpand, hdev_sq]
    have h2 := congrArg (· + natToQ D * (mu * mu)) h1
    have hl : natToQ ((gridSites A B).map fun p => siteDeg (gridSites A B) p * siteDeg (gridSites A B) p).sum -
        natToQ D * (mu * mu) + natToQ D * (mu * mu) =
        natToQ ((gridSites A B).map fun p => siteDeg (gridSites A B) p * siteDeg (gridSites A B) p).sum := by
      generalize natToQ ((gridSites A B).map fun p => siteDeg (gridSites A B) p * siteDeg (gridSites A B) p).sum = X
      generalize natToQ D * (mu * mu) = Y; rat_ring
    rw [hl, Q.add_comm] at h2
    exact h2
  rw [hK2_eq, Q.add_mul, hD3_eq]
  congr 1
  · calc natToQ D * (mu * mu)
      _ = ((mu / natToQ D * natToQ D) * (mu / natToQ D * natToQ D)) * natToQ D := by
          rw [Q.div_mul_cancel hD_ne]; generalize mu = M; generalize natToQ D = QD; rat_ring
      _ = (mu / natToQ D * (mu / natToQ D)) * (natToQ D * natToQ D * natToQ D) := by
          generalize mu / natToQ D = P; generalize natToQ D = QD; rat_ring
  · unfold gammaGrid
    have hden : (36 : Q) * natToQ A * natToQ A * natToQ B * natToQ B ≠ 0 := by
      refine Q.mul_ne_zero (Q.mul_ne_zero (Q.mul_ne_zero (Q.mul_ne_zero ?_ hA_ne) hA_ne) hB_ne) hB_ne
      decide
    rw [hD_eq, Q.div_eq_iff (by decide : (36 : Q) ≠ 0)]
    have h36 : (36 : Q) * natToQ A * natToQ A * natToQ B * natToQ B =
        36 * (natToQ A * natToQ B * (natToQ A * natToQ B)) := by
      generalize natToQ A = QA; generalize natToQ B = QB; rat_ring
    calc natToQ A * natToQ (A * A - 1) * natToQ B * natToQ (B * B - 1)
      _ = ((natToQ (A * A - 1) * natToQ (B * B - 1)) /
            (36 * natToQ A * natToQ A * natToQ B * natToQ B) *
            (36 * natToQ A * natToQ A * natToQ B * natToQ B)) * (natToQ A * natToQ B) := by
          rw [Q.div_mul_cancel hden]
          generalize natToQ A = QA; generalize natToQ B = QB
          generalize natToQ (A * A - 1) = QAA; generalize natToQ (B * B - 1) = QBB
          rat_ring
      _ = (natToQ (A * A - 1) * natToQ (B * B - 1)) /
            (36 * natToQ A * natToQ A * natToQ B * natToQ B) *
            (natToQ A * natToQ B * (natToQ A * natToQ B) * (natToQ A * natToQ B)) * 36 := by
          rw [h36]
          generalize (natToQ (A * A - 1) * natToQ (B * B - 1)) /
            (36 * natToQ A * natToQ A * natToQ B * natToQ B) = G
          generalize natToQ A * natToQ B = QD
          rat_ring

/-! ### Exact inductive U-statistic tuple-sum formulas for any symmetric site list -/

private def degSumOfTuple (sites : List (Nat × Nat)) : List (Nat × Nat) → Nat
  | [] => 0
  | q :: xs => siteDeg sites q + degSumOfTuple sites xs

private theorem sum_filter_over_sites (sites : List (Nat × Nat))
    (hsym : ∀ p q, siteComparable p q = siteComparable q p) (xs : List (Nat × Nat)) :
    (sites.map fun p => (xs.filter (siteComparable p)).length).sum = degSumOfTuple sites xs := by
  induction xs with
  | nil =>
    simp only [List.filter_nil, List.length_nil, degSumOfTuple]
    simpa [Nat.mul_zero] using listNatSum_map_const 0 sites
  | cons q xs ih =>
    have hstep : ∀ p : Nat × Nat,
        ((q :: xs).filter (siteComparable p)).length =
        (if siteComparable q p then 1 else 0) + (xs.filter (siteComparable p)).length := by
      intro p
      rw [List.filter_cons, hsym p q]
      cases siteComparable q p <;> simp [Nat.add_comm]
    rw [listNatSum_map_congr (fun p _ => hstep p), listNatSum_map_add, ih,
        ← list_filter_length_eq_sum]
    rfl

/-- Sum of `c(p, xs)` over `allTuples sites N` equals `N * D^(N-1) * d(p)` (times `D` to avoid `N-1`). -/
private theorem sum_tuple_filter_deg (sites : List (Nat × Nat)) (p : Nat × Nat) (N : Nat) :
    sites.length * ((allTuples sites N).map fun xs => (xs.filter (siteComparable p)).length).sum =
      N * sites.length ^ N * siteDeg sites p := by
  let D := sites.length
  induction N with
  | zero =>
    simp [allTuples]
  | succ N ih =>
    unfold allTuples
    rw [listNatSum_flatMap]
    have hinner : ∀ q : Nat × Nat,
        (((allTuples sites N).map fun xs => q :: xs).map fun ys =>
          (ys.filter (siteComparable p)).length).sum =
        (if siteComparable p q then 1 else 0) * D ^ N +
          ((allTuples sites N).map fun xs => (xs.filter (siteComparable p)).length).sum := by
      intro q
      rw [List.map_map]
      dsimp only [Function.comp_def]
      have hpt : ∀ xs : List (Nat × Nat),
          ((q :: xs).filter (siteComparable p)).length =
          (if siteComparable p q then 1 else 0) + (xs.filter (siteComparable p)).length := by
        intro xs; rw [List.filter_cons]; cases siteComparable p q <;> simp [Nat.add_comm]
      rw [listNatSum_map_congr (fun xs _ => hpt xs), listNatSum_map_add, listNatSum_map_const,
          allTuples_length, Nat.mul_comm]
    rw [listNatSum_map_congr (fun q _ => hinner q), listNatSum_map_add,
        listNatSum_map_mul_right, ← list_filter_length_eq_sum, listNatSum_map_const]
    change sites.length * (siteDeg sites p * sites.length ^ N +
      sites.length * ((allTuples sites N).map fun xs => (xs.filter (siteComparable p)).length).sum) = _
    rw [Nat.mul_add, ih, Nat.pow_succ]
    generalize sites.length = Ds
    generalize siteDeg sites p = dp
    generalize Ds ^ N = DN
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one,
      Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_comm]

/-- Sum of `tupleRelCount xs` over `allTuples sites N`:
`2 * D^2 * ∑ tupleRelCount = N * (N - 1) * D^N * K_1`. -/
private theorem sum_allTuples_relCount (sites : List (Nat × Nat)) (N : Nat) :
    2 * (sites.length * sites.length) *
      ((allTuples sites N).map tupleRelCount).sum =
    N * (N - 1) * sites.length ^ N * (sites.map (siteDeg sites)).sum := by
  let D := sites.length
  let K1 := (sites.map (siteDeg sites)).sum
  induction N with
  | zero => simp [allTuples, tupleRelCount]
  | succ N ih =>
    unfold allTuples
    rw [listNatSum_flatMap]
    have hinner : ∀ p : Nat × Nat,
        (((allTuples sites N).map fun xs => p :: xs).map tupleRelCount).sum =
        ((allTuples sites N).map fun xs => (xs.filter (siteComparable p)).length).sum +
        ((allTuples sites N).map tupleRelCount).sum := by
      intro p
      rw [List.map_map]
      exact listNatSum_map_add (allTuples sites N)
        (fun xs => (xs.filter (siteComparable p)).length) tupleRelCount
    rw [listNatSum_map_congr (fun p _ => hinner p), listNatSum_map_add, listNatSum_map_const]
    have hfirst : D * (sites.map fun p =>
        ((allTuples sites N).map fun xs => (xs.filter (siteComparable p)).length).sum).sum =
        N * D ^ N * K1 := by
      rw [← listNatSum_map_mul_left]
      rw [listNatSum_map_congr (fun p _ => sum_tuple_filter_deg sites p N)]
      rw [listNatSum_map_mul_left]
    have hstep : 2 * (D * D) * ((sites.map fun p =>
          ((allTuples sites N).map fun xs => (xs.filter (siteComparable p)).length).sum).sum +
        D * ((allTuples sites N).map tupleRelCount).sum) =
        2 * D * (D * (sites.map fun p =>
          ((allTuples sites N).map fun xs => (xs.filter (siteComparable p)).length).sum).sum) +
        D * (2 * (D * D) * ((allTuples sites N).map tupleRelCount).sum) := by
      generalize (sites.map fun p =>
        ((allTuples sites N).map fun xs => (xs.filter (siteComparable p)).length).sum).sum = A
      generalize ((allTuples sites N).map tupleRelCount).sum = B
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    dsimp only [D, K1] at hfirst hstep ⊢
    rw [hstep, hfirst, ih, Nat.pow_succ]
    cases N with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      generalize sites.length = Ds
      generalize (sites.map (siteDeg sites)).sum = K1s
      generalize Ds ^ (k + 1) = DN
      have hcoef : 2 * (k + 1) + (k + 1) * k = (k + 2) * (k + 1) := by
        simp only [Nat.add_mul, Nat.mul_add]; omega
      calc 2 * Ds * ((k + 1) * DN * K1s) + Ds * ((k + 1) * k * DN * K1s)
        _ = (2 * (k + 1) + (k + 1) * k) * (DN * Ds * K1s) := by
            rw [Nat.add_mul (2 * (k + 1)) ((k + 1) * k) (DN * Ds * K1s)]
            congr 1 <;> simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        _ = (k + 2) * (k + 1) * (DN * Ds * K1s) := by rw [hcoef]
        _ = (k + 2) * (k + 1) * (DN * Ds) * K1s := by simp only [Nat.mul_assoc]

/-- Sum of `c(p, xs)^2` over `allTuples sites N` for fixed `p`:
`D^2 * ∑ c(p, xs)^2 = N * D^(N+1) * d(p) + N * (N - 1) * D^N * d(p)^2`. -/
private theorem sum_tuple_filter_deg_sq (sites : List (Nat × Nat)) (p : Nat × Nat) (N : Nat) :
    sites.length * sites.length *
      ((allTuples sites N).map fun xs =>
        (xs.filter (siteComparable p)).length * (xs.filter (siteComparable p)).length).sum =
    N * sites.length ^ (N + 1) * siteDeg sites p +
      N * (N - 1) * sites.length ^ N * (siteDeg sites p * siteDeg sites p) := by
  let D := sites.length
  let dp := siteDeg sites p
  induction N with
  | zero => simp [allTuples]
  | succ N ih =>
    unfold allTuples
    rw [listNatSum_flatMap]
    have hinner : ∀ q : Nat × Nat,
        (((allTuples sites N).map fun xs => q :: xs).map fun ys =>
          (ys.filter (siteComparable p)).length * (ys.filter (siteComparable p)).length).sum =
        (if siteComparable p q then 1 else 0) * D ^ N +
        2 * (if siteComparable p q then 1 else 0) *
          ((allTuples sites N).map fun xs => (xs.filter (siteComparable p)).length).sum +
        ((allTuples sites N).map fun xs =>
          (xs.filter (siteComparable p)).length * (xs.filter (siteComparable p)).length).sum := by
      intro q
      rw [List.map_map]
      dsimp only [Function.comp_def]
      have hpt : ∀ xs : List (Nat × Nat),
          ((q :: xs).filter (siteComparable p)).length *
            ((q :: xs).filter (siteComparable p)).length =
          (if siteComparable p q then 1 else 0) +
            2 * (if siteComparable p q then 1 else 0) * (xs.filter (siteComparable p)).length +
            (xs.filter (siteComparable p)).length * (xs.filter (siteComparable p)).length := by
        intro xs
        rw [List.filter_cons]
        cases siteComparable p q with
        | false => simp
        | true =>
          simp only [List.length_cons, ↓reduceIte, Nat.mul_one]
          generalize (xs.filter (siteComparable p)).length = c
          simp only [Nat.add_mul, Nat.mul_add]
          omega
      rw [listNatSum_map_congr (fun xs _ => hpt xs), listNatSum_map_add, listNatSum_map_add,
          listNatSum_map_const, allTuples_length, listNatSum_map_mul_left, Nat.mul_comm (D ^ N)]
    rw [listNatSum_map_congr (fun q _ => hinner q), listNatSum_map_add, listNatSum_map_add,
        listNatSum_map_mul_right, listNatSum_map_mul_right, listNatSum_map_mul_left,
        ← list_filter_length_eq_sum, listNatSum_map_const]
    have hstep : D * D * (dp * D ^ N +
          2 * dp * ((allTuples sites N).map fun xs => (xs.filter (siteComparable p)).length).sum +
          D * ((allTuples sites N).map fun xs =>
            (xs.filter (siteComparable p)).length * (xs.filter (siteComparable p)).length).sum) =
        D * D * (dp * D ^ N) +
        2 * D * dp * (D * ((allTuples sites N).map fun xs => (xs.filter (siteComparable p)).length).sum) +
        D * (D * D * ((allTuples sites N).map fun xs =>
          (xs.filter (siteComparable p)).length * (xs.filter (siteComparable p)).length).sum) := by
      generalize ((allTuples sites N).map fun xs => (xs.filter (siteComparable p)).length).sum = S1
      generalize ((allTuples sites N).map fun xs =>
        (xs.filter (siteComparable p)).length * (xs.filter (siteComparable p)).length).sum = S2
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    dsimp only [D, dp, siteDeg] at hstep ⊢
    rw [hstep, sum_tuple_filter_deg sites p N, ih]
    cases N with
    | zero =>
      simp only [siteDeg, Nat.pow_succ, Nat.pow_zero, Nat.zero_add, Nat.sub_self,
        Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
    | succ k =>
      simp only [siteDeg, Nat.add_sub_cancel]
      rw [Nat.pow_succ sites.length (k + 1 + 1), Nat.pow_succ sites.length (k + 1)]
      generalize sites.length = Ds
      generalize (sites.filter (siteComparable p)).length = dps
      generalize Ds ^ (k + 1) = DN
      have h1 : 1 + (k + 1) = k + 2 := by omega
      have h2 : 2 * (k + 1) + (k + 1) * k = (k + 2) * (k + 1) := by
        simp only [Nat.add_mul, Nat.mul_add]; omega
      have t1 : Ds * Ds * (dps * DN) + Ds * ((k + 1) * (DN * Ds) * dps) =
          (1 + (k + 1)) * (DN * Ds * Ds * dps) := by
        rw [Nat.add_mul 1 (k + 1) (DN * Ds * Ds * dps), Nat.one_mul]
        congr 1 <;> simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      have t2 : 2 * Ds * dps * ((k + 1) * DN * dps) + Ds * ((k + 1) * k * DN * (dps * dps)) =
          (2 * (k + 1) + (k + 1) * k) * (DN * Ds * (dps * dps)) := by
        rw [Nat.add_mul (2 * (k + 1)) ((k + 1) * k) (DN * Ds * (dps * dps))]
        congr 1 <;> simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      calc Ds * Ds * (dps * DN) + 2 * Ds * dps * ((k + 1) * DN * dps) +
            Ds * ((k + 1) * (DN * Ds) * dps + (k + 1) * k * DN * (dps * dps))
        _ = (Ds * Ds * (dps * DN) + Ds * ((k + 1) * (DN * Ds) * dps)) +
            (2 * Ds * dps * ((k + 1) * DN * dps) + Ds * ((k + 1) * k * DN * (dps * dps))) := by
            rw [Nat.mul_add]; omega
        _ = (1 + (k + 1)) * (DN * Ds * Ds * dps) +
            (2 * (k + 1) + (k + 1) * k) * (DN * Ds * (dps * dps)) := by rw [t1, t2]
        _ = (k + 2) * (DN * Ds * Ds) * dps + (k + 2) * (k + 1) * (DN * Ds) * (dps * dps) := by
            rw [h1, h2]; simp only [Nat.mul_assoc]

/-- Sum of `degSumOfTuple sites xs` over `allTuples sites N`:
`D * ∑ W(xs) = N * D^N * K_1`. -/
private theorem sum_allTuples_degSum (sites : List (Nat × Nat)) (N : Nat) :
    sites.length * ((allTuples sites N).map (degSumOfTuple sites)).sum =
      N * sites.length ^ N * (sites.map (siteDeg sites)).sum := by
  let D := sites.length
  let K1 := (sites.map (siteDeg sites)).sum
  induction N with
  | zero => simp [allTuples, degSumOfTuple]
  | succ N ih =>
    unfold allTuples
    rw [listNatSum_flatMap]
    have hinner : ∀ q : Nat × Nat,
        (((allTuples sites N).map fun xs => q :: xs).map (degSumOfTuple sites)).sum =
        siteDeg sites q * D ^ N + ((allTuples sites N).map (degSumOfTuple sites)).sum := by
      intro q
      rw [List.map_map]
      dsimp only [Function.comp_def]
      have hpt : ∀ xs, degSumOfTuple sites (q :: xs) = siteDeg sites q + degSumOfTuple sites xs :=
        fun _ => rfl
      rw [listNatSum_map_congr (fun xs _ => hpt xs), listNatSum_map_add, listNatSum_map_const,
          allTuples_length, Nat.mul_comm]
    rw [listNatSum_map_congr (fun q _ => hinner q), listNatSum_map_add, listNatSum_map_mul_right,
        listNatSum_map_const, Nat.mul_add, ih, Nat.pow_succ]
    dsimp only [D, K1]
    generalize sites.length = Ds
    generalize (sites.map (siteDeg sites)).sum = K1s
    generalize Ds ^ N = DN
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one,
      Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_comm]

/-- Sum of `(degSumOfTuple sites xs)^2` over `allTuples sites N`:
`D^2 * ∑ W(xs)^2 = N * D^(N+1) * K_2 + N * (N - 1) * D^N * K_1^2`. -/
private theorem sum_allTuples_degSum_sq (sites : List (Nat × Nat)) (N : Nat) :
    sites.length * sites.length *
      ((allTuples sites N).map fun xs => degSumOfTuple sites xs * degSumOfTuple sites xs).sum =
    N * sites.length ^ (N + 1) * (sites.map fun p => siteDeg sites p * siteDeg sites p).sum +
      N * (N - 1) * sites.length ^ N *
        ((sites.map (siteDeg sites)).sum * (sites.map (siteDeg sites)).sum) := by
  let D := sites.length
  let K1 := (sites.map (siteDeg sites)).sum
  let K2 := (sites.map fun p => siteDeg sites p * siteDeg sites p).sum
  induction N with
  | zero => simp [allTuples, degSumOfTuple]
  | succ N ih =>
    unfold allTuples
    rw [listNatSum_flatMap]
    have hinner : ∀ q : Nat × Nat,
        (((allTuples sites N).map fun xs => q :: xs).map fun ys =>
          degSumOfTuple sites ys * degSumOfTuple sites ys).sum =
        siteDeg sites q * siteDeg sites q * D ^ N +
        2 * siteDeg sites q * ((allTuples sites N).map (degSumOfTuple sites)).sum +
        ((allTuples sites N).map fun xs => degSumOfTuple sites xs * degSumOfTuple sites xs).sum := by
      intro q
      rw [List.map_map]
      dsimp only [Function.comp_def]
      have hpt : ∀ xs,
          degSumOfTuple sites (q :: xs) * degSumOfTuple sites (q :: xs) =
          siteDeg sites q * siteDeg sites q +
          2 * siteDeg sites q * degSumOfTuple sites xs +
          degSumOfTuple sites xs * degSumOfTuple sites xs := by
        intro xs
        dsimp [degSumOfTuple]
        generalize siteDeg sites q = a; generalize degSumOfTuple sites xs = b
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.two_mul, Nat.add_mul]
        have hab : b * a = a * b := Nat.mul_comm b a
        rw [hab]; omega
      rw [listNatSum_map_congr (fun xs _ => hpt xs), listNatSum_map_add, listNatSum_map_add,
          listNatSum_map_const, allTuples_length, listNatSum_map_mul_left, Nat.mul_comm (D ^ N)]
    rw [listNatSum_map_congr (fun q _ => hinner q), listNatSum_map_add, listNatSum_map_add,
        listNatSum_map_mul_right, listNatSum_map_mul_right, listNatSum_map_mul_left,
        listNatSum_map_const]
    have hstep : D * D * (K2 * D ^ N +
          2 * K1 * ((allTuples sites N).map (degSumOfTuple sites)).sum +
          D * ((allTuples sites N).map fun xs =>
            degSumOfTuple sites xs * degSumOfTuple sites xs).sum) =
        D * D * (K2 * D ^ N) +
        2 * D * K1 * (D * ((allTuples sites N).map (degSumOfTuple sites)).sum) +
        D * (D * D * ((allTuples sites N).map fun xs =>
          degSumOfTuple sites xs * degSumOfTuple sites xs).sum) := by
      generalize ((allTuples sites N).map (degSumOfTuple sites)).sum = S1
      generalize ((allTuples sites N).map fun xs =>
        degSumOfTuple sites xs * degSumOfTuple sites xs).sum = S2
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    dsimp only [D, K1, K2] at hstep ⊢
    rw [hstep, sum_allTuples_degSum sites N, ih]
    cases N with
    | zero =>
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.zero_add, Nat.sub_self,
        Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
    | succ k =>
      simp only [Nat.add_sub_cancel]
      rw [Nat.pow_succ sites.length (k + 1 + 1), Nat.pow_succ sites.length (k + 1)]
      generalize sites.length = Ds
      generalize (sites.map (siteDeg sites)).sum = K1s
      generalize (sites.map fun p => siteDeg sites p * siteDeg sites p).sum = K2s
      generalize Ds ^ (k + 1) = DN
      have h1 : 1 + (k + 1) = k + 2 := by omega
      have h2 : 2 * (k + 1) + (k + 1) * k = (k + 2) * (k + 1) := by
        simp only [Nat.add_mul, Nat.mul_add]; omega
      have t1 : Ds * Ds * (K2s * DN) + Ds * ((k + 1) * (DN * Ds) * K2s) =
          (1 + (k + 1)) * (DN * Ds * Ds * K2s) := by
        rw [Nat.add_mul 1 (k + 1) (DN * Ds * Ds * K2s), Nat.one_mul]
        congr 1 <;> simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      have t2 : 2 * Ds * K1s * ((k + 1) * DN * K1s) + Ds * ((k + 1) * k * DN * (K1s * K1s)) =
          (2 * (k + 1) + (k + 1) * k) * (DN * Ds * (K1s * K1s)) := by
        rw [Nat.add_mul (2 * (k + 1)) ((k + 1) * k) (DN * Ds * (K1s * K1s))]
        congr 1 <;> simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      calc Ds * Ds * (K2s * DN) + 2 * Ds * K1s * ((k + 1) * DN * K1s) +
            Ds * ((k + 1) * (DN * Ds) * K2s + (k + 1) * k * DN * (K1s * K1s))
        _ = (Ds * Ds * (K2s * DN) + Ds * ((k + 1) * (DN * Ds) * K2s)) +
            (2 * Ds * K1s * ((k + 1) * DN * K1s) + Ds * ((k + 1) * k * DN * (K1s * K1s))) := by
            rw [Nat.mul_add]; omega
        _ = (1 + (k + 1)) * (DN * Ds * Ds * K2s) +
            (2 * (k + 1) + (k + 1) * k) * (DN * Ds * (K1s * K1s)) := by rw [t1, t2]
        _ = (k + 2) * (DN * Ds * Ds) * K2s + (k + 2) * (k + 1) * (DN * Ds) * (K1s * K1s) := by
            rw [h1, h2]; simp only [Nat.mul_assoc]

/-- Cross sum `∑ W(xs) * R(xs)` over `allTuples sites N`:
`2 * D^3 * ∑ W * R = 2 * N * (N - 1) * D^(N+1) * K_2 + N * (N - 1) * (N - 2) * D^N * K_1^2`. -/
private theorem sum_allTuples_degSum_mul_relCount (sites : List (Nat × Nat)) (N : Nat) :
    2 * (sites.length * sites.length * sites.length) *
      ((allTuples sites N).map fun xs => degSumOfTuple sites xs * tupleRelCount xs).sum =
    2 * N * (N - 1) * sites.length ^ (N + 1) *
        (sites.map fun p => siteDeg sites p * siteDeg sites p).sum +
      N * (N - 1) * (N - 2) * sites.length ^ N *
        ((sites.map (siteDeg sites)).sum * (sites.map (siteDeg sites)).sum) := by
  let D := sites.length
  let K1 := (sites.map (siteDeg sites)).sum
  let K2 := (sites.map fun p => siteDeg sites p * siteDeg sites p).sum
  induction N with
  | zero => simp [allTuples, degSumOfTuple, tupleRelCount]
  | succ N ih =>
    unfold allTuples
    rw [listNatSum_flatMap]
    have hinner : ∀ q : Nat × Nat,
        (((allTuples sites N).map fun xs => q :: xs).map fun ys =>
          degSumOfTuple sites ys * tupleRelCount ys).sum =
        siteDeg sites q * ((allTuples sites N).map fun xs => (xs.filter (siteComparable q)).length).sum +
        siteDeg sites q * ((allTuples sites N).map tupleRelCount).sum +
        ((allTuples sites N).map fun xs =>
          degSumOfTuple sites xs * (xs.filter (siteComparable q)).length).sum +
        ((allTuples sites N).map fun xs => degSumOfTuple sites xs * tupleRelCount xs).sum := by
      intro q
      rw [List.map_map]
      dsimp only [Function.comp_def]
      have hpt : ∀ xs,
          degSumOfTuple sites (q :: xs) * tupleRelCount (q :: xs) =
          siteDeg sites q * (xs.filter (siteComparable q)).length +
          siteDeg sites q * tupleRelCount xs +
          degSumOfTuple sites xs * (xs.filter (siteComparable q)).length +
          degSumOfTuple sites xs * tupleRelCount xs := by
        intro xs
        dsimp [degSumOfTuple, tupleRelCount]
        generalize siteDeg sites q = a; generalize degSumOfTuple sites xs = b
        generalize (xs.filter (siteComparable q)).length = c; generalize tupleRelCount xs = r
        simp only [Nat.add_mul, Nat.mul_add]; omega
      rw [listNatSum_map_congr (fun xs _ => hpt xs),
          listNatSum_map_add, listNatSum_map_add, listNatSum_map_add,
          listNatSum_map_mul_left, listNatSum_map_mul_left]
    rw [listNatSum_map_congr (fun q _ => hinner q),
        listNatSum_map_add, listNatSum_map_add, listNatSum_map_add,
        listNatSum_map_mul_right, listNatSum_map_const]
    -- Term 3 swaps `q` and `xs` to give `∑ W(xs)^2`!
    have hterm3 :
        (sites.map fun q => ((allTuples sites N).map fun xs =>
          degSumOfTuple sites xs * (xs.filter (siteComparable q)).length).sum).sum =
        ((allTuples sites N).map fun xs => degSumOfTuple sites xs * degSumOfTuple sites xs).sum := by
      rw [listNatSum_swap]
      apply listNatSum_map_congr
      intro xs _
      rw [listNatSum_map_mul_left, sum_filter_over_sites sites siteComparable_symm xs]
    rw [hterm3]
    -- Term 1 times `D`: `∑ d(q) * (D * ∑ c(q, xs)) = N * D^N * K_2`
    have hterm1 : D * (sites.map fun q =>
        siteDeg sites q * ((allTuples sites N).map fun xs => (xs.filter (siteComparable q)).length).sum).sum =
        N * D ^ N * K2 := by
      rw [← listNatSum_map_mul_left]
      have hq : ∀ q : Nat × Nat,
          D * (siteDeg sites q * ((allTuples sites N).map fun xs => (xs.filter (siteComparable q)).length).sum) =
          N * D ^ N * (siteDeg sites q * siteDeg sites q) := by
        intro q
        dsimp only [D]
        have hmul : sites.length * (siteDeg sites q * ((allTuples sites N).map fun xs =>
            (xs.filter (siteComparable q)).length).sum) =
            siteDeg sites q * (sites.length * ((allTuples sites N).map fun xs =>
              (xs.filter (siteComparable q)).length).sum) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]
        rw [hmul, sum_tuple_filter_deg sites q N]
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [listNatSum_map_congr (fun q _ => hq q), listNatSum_map_mul_left]
    have hstep : 2 * (D * D * D) * (
          (sites.map fun q => siteDeg sites q *
            ((allTuples sites N).map fun xs => (xs.filter (siteComparable q)).length).sum).sum +
          K1 * ((allTuples sites N).map tupleRelCount).sum +
          ((allTuples sites N).map fun xs => degSumOfTuple sites xs * degSumOfTuple sites xs).sum +
          D * ((allTuples sites N).map fun xs => degSumOfTuple sites xs * tupleRelCount xs).sum) =
        2 * (D * D) * (D * (sites.map fun q => siteDeg sites q *
          ((allTuples sites N).map fun xs => (xs.filter (siteComparable q)).length).sum).sum) +
        D * K1 * (2 * (D * D) * ((allTuples sites N).map tupleRelCount).sum) +
        2 * D * (D * D * ((allTuples sites N).map fun xs =>
          degSumOfTuple sites xs * degSumOfTuple sites xs).sum) +
        D * (2 * (D * D * D) * ((allTuples sites N).map fun xs =>
          degSumOfTuple sites xs * tupleRelCount xs).sum) := by
      generalize (sites.map fun q => siteDeg sites q *
        ((allTuples sites N).map fun xs => (xs.filter (siteComparable q)).length).sum).sum = T1
      generalize ((allTuples sites N).map tupleRelCount).sum = T2
      generalize ((allTuples sites N).map fun xs => degSumOfTuple sites xs * degSumOfTuple sites xs).sum = T3
      generalize ((allTuples sites N).map fun xs => degSumOfTuple sites xs * tupleRelCount xs).sum = T4
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    dsimp only [D, K1, K2] at hterm1 hstep ⊢
    rw [hstep, hterm1, sum_allTuples_relCount sites N, sum_allTuples_degSum_sq sites N, ih]
    cases N with
    | zero => simp
    | succ k =>
      cases k with
      | zero =>
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.zero_add, Nat.sub_self,
          show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl,
          Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
        generalize sites.length = Ds
        generalize (sites.map fun p => siteDeg sites p * siteDeg sites p).sum = K2s
        have h4 : 2 * (Ds * Ds) * (Ds * K2s) + 2 * Ds * (Ds * Ds * K2s) =
            2 * 2 * (Ds * Ds * Ds) * K2s := by
          have e1 : 2 * (Ds * Ds) * (Ds * K2s) = 2 * (Ds * Ds * Ds * K2s) := by
            simp only [Nat.mul_assoc]
          have e2 : 2 * Ds * (Ds * Ds * K2s) = 2 * (Ds * Ds * Ds * K2s) := by
            simp only [Nat.mul_assoc]
          have c4 : 2 * 2 = 2 + 2 := rfl
          have e3 : 2 * 2 * (Ds * Ds * Ds) * K2s = (2 + 2) * (Ds * Ds * Ds * K2s) := by
            rw [c4]; simp only [Nat.mul_assoc]
          rw [e1, e2, e3, Nat.add_mul]
        exact h4
      | succ j =>
        simp only [Nat.add_sub_cancel, show j + 2 - 2 = j from by omega,
          show j + 3 - 2 = j + 1 from by omega]
        rw [Nat.pow_succ sites.length (j + 2 + 1), Nat.pow_succ sites.length (j + 2)]
        generalize sites.length = Ds
        generalize (sites.map (siteDeg sites)).sum = K1s
        generalize (sites.map fun p => siteDeg sites p * siteDeg sites p).sum = K2s
        generalize Ds ^ (j + 2) = DN
        have hc2 : 2 * (j + 2) + 2 * (j + 2) + 2 * (j + 2) * (j + 1) =
            2 * (j + 3) * (j + 2) := by
          have e : 2 * (j + 2) + 2 * (j + 2) + 2 * (j + 2) * (j + 1) =
              (1 + 1 + (j + 1)) * (2 * (j + 2)) := by
            rw [Nat.add_mul (1 + 1) (j + 1) (2 * (j + 2)),
                Nat.add_mul 1 1 (2 * (j + 2)), Nat.one_mul, Nat.mul_comm (j + 1)]
          rw [e, show 1 + 1 + (j + 1) = j + 3 by omega]
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        have hc1 : (j + 2) * (j + 1) + 2 * (j + 2) * (j + 1) + (j + 2) * (j + 1) * j =
            (j + 3) * (j + 2) * (j + 1) := by
          have e : (j + 2) * (j + 1) + 2 * (j + 2) * (j + 1) + (j + 2) * (j + 1) * j =
              (1 + 2 + j) * ((j + 2) * (j + 1)) := by
            rw [Nat.add_mul (1 + 2) j ((j + 2) * (j + 1)),
                Nat.add_mul 1 2 ((j + 2) * (j + 1)), Nat.one_mul, Nat.mul_assoc 2, Nat.mul_comm j]
          rw [e, show 1 + 2 + j = j + 3 by omega, Nat.mul_assoc]
        have tK2 : 2 * (Ds * Ds) * ((j + 2) * DN * K2s) +
            2 * Ds * ((j + 2) * (DN * Ds) * K2s) +
            Ds * (2 * (j + 2) * (j + 1) * (DN * Ds) * K2s) =
            (2 * (j + 2) + 2 * (j + 2) + 2 * (j + 2) * (j + 1)) * (DN * Ds * Ds * K2s) := by
          rw [Nat.add_mul (2 * (j + 2) + 2 * (j + 2)) (2 * (j + 2) * (j + 1)) (DN * Ds * Ds * K2s),
              Nat.add_mul (2 * (j + 2)) (2 * (j + 2)) (DN * Ds * Ds * K2s)]
          congr 1
          · congr 1 <;> simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          · simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        have tK1 : Ds * K1s * ((j + 2) * (j + 1) * DN * K1s) +
            2 * Ds * ((j + 2) * (j + 1) * DN * (K1s * K1s)) +
            Ds * ((j + 2) * (j + 1) * j * DN * (K1s * K1s)) =
            ((j + 2) * (j + 1) + 2 * (j + 2) * (j + 1) + (j + 2) * (j + 1) * j) *
              (DN * Ds * (K1s * K1s)) := by
          rw [Nat.add_mul ((j + 2) * (j + 1) + 2 * (j + 2) * (j + 1)) ((j + 2) * (j + 1) * j) (DN * Ds * (K1s * K1s)),
              Nat.add_mul ((j + 2) * (j + 1)) (2 * (j + 2) * (j + 1)) (DN * Ds * (K1s * K1s))]
          congr 1
          · congr 1 <;> simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          · simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        calc 2 * (Ds * Ds) * ((j + 2) * DN * K2s) +
              Ds * K1s * ((j + 2) * (j + 1) * DN * K1s) +
              2 * Ds * ((j + 2) * (DN * Ds) * K2s + (j + 2) * (j + 1) * DN * (K1s * K1s)) +
              Ds * (2 * (j + 2) * (j + 1) * (DN * Ds) * K2s + (j + 2) * (j + 1) * j * DN * (K1s * K1s))
          _ = (2 * (Ds * Ds) * ((j + 2) * DN * K2s) +
                2 * Ds * ((j + 2) * (DN * Ds) * K2s) +
                Ds * (2 * (j + 2) * (j + 1) * (DN * Ds) * K2s)) +
              (Ds * K1s * ((j + 2) * (j + 1) * DN * K1s) +
                2 * Ds * ((j + 2) * (j + 1) * DN * (K1s * K1s)) +
                Ds * ((j + 2) * (j + 1) * j * DN * (K1s * K1s))) := by
              rw [Nat.mul_add (2 * Ds), Nat.mul_add Ds]; omega
          _ = (2 * (j + 2) + 2 * (j + 2) + 2 * (j + 2) * (j + 1)) * (DN * Ds * Ds * K2s) +
              ((j + 2) * (j + 1) + 2 * (j + 2) * (j + 1) + (j + 2) * (j + 1) * j) *
                (DN * Ds * (K1s * K1s)) := by rw [tK2, tK1]
          _ = 2 * (j + 3) * (j + 2) * (DN * Ds * Ds) * K2s +
              (j + 3) * (j + 2) * (j + 1) * (DN * Ds) * (K1s * K1s) := by
              rw [hc2, hc1]; simp only [Nat.mul_assoc]

/-- Exact second moment of `tupleRelCount` over `allTuples sites N`:
`4 * D^4 * ∑ R(xs)^2 = 2 * N(N-1) * D^(N+2) * K_1 + 4 * N(N-1)(N-2) * D^(N+1) * K_2 + N(N-1)(N-2)(N-3) * D^N * K_1^2`. -/
private theorem sum_allTuples_relCount_sq (sites : List (Nat × Nat)) (N : Nat) :
    4 * (sites.length * sites.length * sites.length * sites.length) *
      ((allTuples sites N).map fun xs => tupleRelCount xs * tupleRelCount xs).sum =
    2 * N * (N - 1) * sites.length ^ (N + 2) * (sites.map (siteDeg sites)).sum +
      4 * N * (N - 1) * (N - 2) * sites.length ^ (N + 1) *
        (sites.map fun p => siteDeg sites p * siteDeg sites p).sum +
      N * (N - 1) * (N - 2) * (N - 3) * sites.length ^ N *
        ((sites.map (siteDeg sites)).sum * (sites.map (siteDeg sites)).sum) := by
  let D := sites.length
  let K1 := (sites.map (siteDeg sites)).sum
  let K2 := (sites.map fun p => siteDeg sites p * siteDeg sites p).sum
  induction N with
  | zero => simp [allTuples, tupleRelCount]
  | succ N ih =>
    unfold allTuples
    rw [listNatSum_flatMap]
    have hinner : ∀ p : Nat × Nat,
        (((allTuples sites N).map fun xs => p :: xs).map fun ys =>
          tupleRelCount ys * tupleRelCount ys).sum =
        ((allTuples sites N).map fun xs =>
          (xs.filter (siteComparable p)).length * (xs.filter (siteComparable p)).length).sum +
        2 * ((allTuples sites N).map fun xs =>
          (xs.filter (siteComparable p)).length * tupleRelCount xs).sum +
        ((allTuples sites N).map fun xs => tupleRelCount xs * tupleRelCount xs).sum := by
      intro p
      rw [List.map_map]
      dsimp only [Function.comp_def]
      have hpt : ∀ xs,
          tupleRelCount (p :: xs) * tupleRelCount (p :: xs) =
          (xs.filter (siteComparable p)).length * (xs.filter (siteComparable p)).length +
          2 * ((xs.filter (siteComparable p)).length * tupleRelCount xs) +
          tupleRelCount xs * tupleRelCount xs := by
        intro xs
        dsimp [tupleRelCount]
        generalize (xs.filter (siteComparable p)).length = c; generalize tupleRelCount xs = r
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.two_mul]
        have hrc : r * c = c * r := Nat.mul_comm r c
        rw [hrc]; omega
      rw [listNatSum_map_congr (fun xs _ => hpt xs), listNatSum_map_add, listNatSum_map_add,
          listNatSum_map_mul_left]
    rw [listNatSum_map_congr (fun p _ => hinner p), listNatSum_map_add, listNatSum_map_add,
        listNatSum_map_mul_left, listNatSum_map_const]
    -- Term 2 swaps `p` and `xs` to give `∑ W(xs) * R(xs)`!
    have hterm2 :
        (sites.map fun p => ((allTuples sites N).map fun xs =>
          (xs.filter (siteComparable p)).length * tupleRelCount xs).sum).sum =
        ((allTuples sites N).map fun xs => degSumOfTuple sites xs * tupleRelCount xs).sum := by
      rw [listNatSum_swap]
      apply listNatSum_map_congr
      intro xs _
      rw [listNatSum_map_mul_right, sum_filter_over_sites sites siteComparable_symm xs]
    rw [hterm2]
    -- Term 1 times `D^2`
    have hterm1 : D * D * (sites.map fun p =>
        ((allTuples sites N).map fun xs =>
          (xs.filter (siteComparable p)).length * (xs.filter (siteComparable p)).length).sum).sum =
        N * D ^ (N + 1) * K1 + N * (N - 1) * D ^ N * K2 := by
      rw [← listNatSum_map_mul_left]
      rw [listNatSum_map_congr (fun p _ => sum_tuple_filter_deg_sq sites p N)]
      rw [listNatSum_map_add, listNatSum_map_mul_left, listNatSum_map_mul_left]
    have hstep : 4 * (D * D * D * D) * (
          (sites.map fun p => ((allTuples sites N).map fun xs =>
            (xs.filter (siteComparable p)).length * (xs.filter (siteComparable p)).length).sum).sum +
          2 * ((allTuples sites N).map fun xs => degSumOfTuple sites xs * tupleRelCount xs).sum +
          D * ((allTuples sites N).map fun xs => tupleRelCount xs * tupleRelCount xs).sum) =
        4 * (D * D) * (D * D * (sites.map fun p => ((allTuples sites N).map fun xs =>
            (xs.filter (siteComparable p)).length * (xs.filter (siteComparable p)).length).sum).sum) +
        4 * D * (2 * (D * D * D) * ((allTuples sites N).map fun xs =>
          degSumOfTuple sites xs * tupleRelCount xs).sum) +
        D * (4 * (D * D * D * D) * ((allTuples sites N).map fun xs =>
          tupleRelCount xs * tupleRelCount xs).sum) := by
      generalize (sites.map fun p => ((allTuples sites N).map fun xs =>
        (xs.filter (siteComparable p)).length * (xs.filter (siteComparable p)).length).sum).sum = T1
      generalize ((allTuples sites N).map fun xs => degSumOfTuple sites xs * tupleRelCount xs).sum = T2
      generalize ((allTuples sites N).map fun xs => tupleRelCount xs * tupleRelCount xs).sum = T3
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    dsimp only [D, K1, K2] at hterm1 hstep ⊢
    rw [hstep, hterm1, sum_allTuples_degSum_mul_relCount sites N, ih]
    cases N with
    | zero => simp
    | succ k =>
      cases k with
      | zero =>
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.zero_add, Nat.sub_self,
          show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl, show 2 - 3 = 0 from rfl,
          Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
        generalize sites.length = Ds
        generalize (sites.map (siteDeg sites)).sum = K1s
        have c4 : 4 = 2 * 2 := rfl
        rw [c4]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      | succ j =>
        cases j with
        | zero =>
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.zero_add, Nat.sub_self,
            show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl, show 2 - 3 = 0 from rfl,
            show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl, show 3 - 3 = 0 from rfl,
            Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
          generalize sites.length = Ds
          generalize (sites.map (siteDeg sites)).sum = K1s
          generalize (sites.map fun p => siteDeg sites p * siteDeg sites p).sum = K2s
          have tK1 : 4 * (Ds * Ds) * (2 * (Ds * Ds * Ds) * K1s) +
              Ds * (2 * 2 * (Ds * Ds * Ds * Ds) * K1s) =
              2 * 3 * 2 * (Ds * Ds * Ds * Ds * Ds) * K1s := by
            have e1 : 4 * (Ds * Ds) * (2 * (Ds * Ds * Ds) * K1s) = 8 * (Ds * Ds * Ds * Ds * Ds * K1s) := by
              have c8 : 4 * 2 = 8 := rfl
              calc _ = (4 * 2) * (Ds * Ds * Ds * Ds * Ds * K1s) := by
                    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
                _ = _ := by rw [c8]
            have e2 : Ds * (2 * 2 * (Ds * Ds * Ds * Ds) * K1s) = 4 * (Ds * Ds * Ds * Ds * Ds * K1s) := by
              have c4 : 2 * 2 = 4 := rfl
              calc _ = (2 * 2) * (Ds * Ds * Ds * Ds * Ds * K1s) := by
                    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
                _ = _ := by rw [c4]
            have e3 : 2 * 3 * 2 * (Ds * Ds * Ds * Ds * Ds) * K1s = 12 * (Ds * Ds * Ds * Ds * Ds * K1s) := by
              have c12 : 2 * 3 * 2 = 12 := rfl
              rw [c12]; simp only [Nat.mul_assoc]
            rw [e1, e2, e3, ← Nat.add_mul]
          have tK2 : 4 * (Ds * Ds) * (2 * (Ds * Ds) * K2s) +
              4 * Ds * (2 * 2 * (Ds * Ds * Ds) * K2s) =
              4 * 3 * 2 * (Ds * Ds * Ds * Ds) * K2s := by
            have e1 : 4 * (Ds * Ds) * (2 * (Ds * Ds) * K2s) = 8 * (Ds * Ds * Ds * Ds * K2s) := by
              have c8 : 4 * 2 = 8 := rfl
              calc _ = (4 * 2) * (Ds * Ds * Ds * Ds * K2s) := by
                    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
                _ = _ := by rw [c8]
            have e2 : 4 * Ds * (2 * 2 * (Ds * Ds * Ds) * K2s) = 16 * (Ds * Ds * Ds * Ds * K2s) := by
              have c16 : 4 * (2 * 2) = 16 := rfl
              calc _ = (4 * (2 * 2)) * (Ds * Ds * Ds * Ds * K2s) := by
                    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
                _ = _ := by rw [c16]
            have e3 : 4 * 3 * 2 * (Ds * Ds * Ds * Ds) * K2s = 24 * (Ds * Ds * Ds * Ds * K2s) := by
              have c24 : 4 * 3 * 2 = 24 := rfl
              rw [c24]; simp only [Nat.mul_assoc]
            rw [e1, e2, e3, ← Nat.add_mul]
          calc 4 * (Ds * Ds) * (2 * (Ds * Ds * Ds) * K1s + 2 * (Ds * Ds) * K2s) +
                4 * Ds * (2 * 2 * (Ds * Ds * Ds) * K2s) +
                Ds * (2 * 2 * (Ds * Ds * Ds * Ds) * K1s)
            _ = (4 * (Ds * Ds) * (2 * (Ds * Ds * Ds) * K1s) +
                  Ds * (2 * 2 * (Ds * Ds * Ds * Ds) * K1s)) +
                (4 * (Ds * Ds) * (2 * (Ds * Ds) * K2s) +
                  4 * Ds * (2 * 2 * (Ds * Ds * Ds) * K2s)) := by
                rw [Nat.mul_add (4 * (Ds * Ds))]; omega
            _ = _ := by rw [tK1, tK2]
        | succ m =>
          simp only [Nat.add_sub_cancel,
            show m + 3 - 2 = m + 1 from by omega,
            show m + 3 - 3 = m from by omega,
            show m + 4 - 2 = m + 2 from by omega,
            show m + 4 - 3 = m + 1 from by omega]
          rw [Nat.pow_succ sites.length (m + 3 + 2),
              Nat.pow_succ sites.length (m + 3 + 1),
              Nat.pow_succ sites.length (m + 3)]
          generalize sites.length = Ds
          generalize (sites.map (siteDeg sites)).sum = K1s
          generalize (sites.map fun p => siteDeg sites p * siteDeg sites p).sum = K2s
          generalize Ds ^ (m + 3) = DN
          have hc1 : 4 * (m + 3) + 2 * (m + 3) * (m + 2) = 2 * (m + 4) * (m + 3) := by
            have e : 4 * (m + 3) + 2 * (m + 3) * (m + 2) = (2 + (m + 2)) * (2 * (m + 3)) := by
              rw [Nat.add_mul 2 (m + 2) (2 * (m + 3)), Nat.mul_comm (m + 2)]
              have c4 : 2 * 2 = 4 := rfl
              rw [← Nat.mul_assoc 2 2, c4]
            rw [e, show 2 + (m + 2) = m + 4 by omega]
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          have hc2 : 4 * (m + 3) * (m + 2) + 8 * (m + 3) * (m + 2) + 4 * (m + 3) * (m + 2) * (m + 1) =
              4 * (m + 4) * (m + 3) * (m + 2) := by
            have e : 4 * (m + 3) * (m + 2) + 8 * (m + 3) * (m + 2) + 4 * (m + 3) * (m + 2) * (m + 1) =
                (1 + 2 + (m + 1)) * (4 * (m + 3) * (m + 2)) := by
              rw [Nat.add_mul (1 + 2) (m + 1) (4 * (m + 3) * (m + 2)),
                  Nat.add_mul 1 2 (4 * (m + 3) * (m + 2)), Nat.one_mul, Nat.mul_comm (m + 1)]
              have c8 : 2 * (4 * (m + 3) * (m + 2)) = 8 * (m + 3) * (m + 2) := by
                have k8 : 2 * 4 = 8 := rfl
                rw [← Nat.mul_assoc 2 (4 * (m + 3)), ← Nat.mul_assoc 2 4, k8]
              rw [c8]
            rw [e, show 1 + 2 + (m + 1) = m + 4 by omega]
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          have hc3 : 4 * (m + 3) * (m + 2) * (m + 1) + (m + 3) * (m + 2) * (m + 1) * m =
              (m + 4) * (m + 3) * (m + 2) * (m + 1) := by
            have e : 4 * (m + 3) * (m + 2) * (m + 1) + (m + 3) * (m + 2) * (m + 1) * m =
                (4 + m) * ((m + 3) * (m + 2) * (m + 1)) := by
              rw [Nat.add_mul 4 m ((m + 3) * (m + 2) * (m + 1)), Nat.mul_comm m]
              simp only [Nat.mul_assoc]
            rw [e, show 4 + m = m + 4 by omega]; simp only [Nat.mul_assoc]
          have tK1 : 4 * (Ds * Ds) * ((m + 3) * (DN * Ds) * K1s) +
              Ds * (2 * (m + 3) * (m + 2) * (DN * Ds * Ds) * K1s) =
              (4 * (m + 3) + 2 * (m + 3) * (m + 2)) * (DN * Ds * Ds * Ds * K1s) := by
            rw [Nat.add_mul (4 * (m + 3)) (2 * (m + 3) * (m + 2)) (DN * Ds * Ds * Ds * K1s)]
            congr 1 <;> simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          have tK2 : 4 * (Ds * Ds) * ((m + 3) * (m + 2) * DN * K2s) +
              4 * Ds * (2 * (m + 3) * (m + 2) * (DN * Ds) * K2s) +
              Ds * (4 * (m + 3) * (m + 2) * (m + 1) * (DN * Ds) * K2s) =
              (4 * (m + 3) * (m + 2) + 8 * (m + 3) * (m + 2) + 4 * (m + 3) * (m + 2) * (m + 1)) *
                (DN * Ds * Ds * K2s) := by
            have e2 : 4 * Ds * (2 * (m + 3) * (m + 2) * (DN * Ds) * K2s) =
                8 * (m + 3) * (m + 2) * (DN * Ds * Ds * K2s) := by
              have c8 : 4 * 2 = 8 := rfl
              calc _ = (4 * 2) * ((m + 3) * (m + 2) * (DN * Ds * Ds * K2s)) := by
                    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
                _ = _ := by rw [c8]; simp only [Nat.mul_assoc]
            rw [Nat.add_mul (4 * (m + 3) * (m + 2) + 8 * (m + 3) * (m + 2))
                  (4 * (m + 3) * (m + 2) * (m + 1)) (DN * Ds * Ds * K2s),
                Nat.add_mul (4 * (m + 3) * (m + 2)) (8 * (m + 3) * (m + 2)) (DN * Ds * Ds * K2s), e2]
            congr 1
            · congr 1
              simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
            · simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          have tK11 : 4 * Ds * ((m + 3) * (m + 2) * (m + 1) * DN * (K1s * K1s)) +
              Ds * ((m + 3) * (m + 2) * (m + 1) * m * DN * (K1s * K1s)) =
              (4 * (m + 3) * (m + 2) * (m + 1) + (m + 3) * (m + 2) * (m + 1) * m) *
                (DN * Ds * (K1s * K1s)) := by
            rw [Nat.add_mul (4 * (m + 3) * (m + 2) * (m + 1))
                  ((m + 3) * (m + 2) * (m + 1) * m) (DN * Ds * (K1s * K1s))]
            congr 1 <;> simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          calc 4 * (Ds * Ds) * ((m + 3) * (DN * Ds) * K1s + (m + 3) * (m + 2) * DN * K2s) +
                4 * Ds * (2 * (m + 3) * (m + 2) * (DN * Ds) * K2s +
                  (m + 3) * (m + 2) * (m + 1) * DN * (K1s * K1s)) +
                Ds * (2 * (m + 3) * (m + 2) * (DN * Ds * Ds) * K1s +
                  4 * (m + 3) * (m + 2) * (m + 1) * (DN * Ds) * K2s +
                  (m + 3) * (m + 2) * (m + 1) * m * DN * (K1s * K1s))
            _ = (4 * (Ds * Ds) * ((m + 3) * (DN * Ds) * K1s) +
                  Ds * (2 * (m + 3) * (m + 2) * (DN * Ds * Ds) * K1s)) +
                (4 * (Ds * Ds) * ((m + 3) * (m + 2) * DN * K2s) +
                  4 * Ds * (2 * (m + 3) * (m + 2) * (DN * Ds) * K2s) +
                  Ds * (4 * (m + 3) * (m + 2) * (m + 1) * (DN * Ds) * K2s)) +
                (4 * Ds * ((m + 3) * (m + 2) * (m + 1) * DN * (K1s * K1s)) +
                  Ds * ((m + 3) * (m + 2) * (m + 1) * m * DN * (K1s * K1s))) := by
                rw [Nat.mul_add (4 * (Ds * Ds)), Nat.mul_add (4 * Ds),
                    Nat.mul_add Ds, Nat.mul_add Ds]; omega
            _ = (4 * (m + 3) + 2 * (m + 3) * (m + 2)) * (DN * Ds * Ds * Ds * K1s) +
                (4 * (m + 3) * (m + 2) + 8 * (m + 3) * (m + 2) + 4 * (m + 3) * (m + 2) * (m + 1)) *
                  (DN * Ds * Ds * K2s) +
                (4 * (m + 3) * (m + 2) * (m + 1) + (m + 3) * (m + 2) * (m + 1) * m) *
                  (DN * Ds * (K1s * K1s)) := by rw [tK1, tK2, tK11]
            _ = 2 * (m + 4) * (m + 3) * (DN * Ds * Ds * Ds) * K1s +
                4 * (m + 4) * (m + 3) * (m + 2) * (DN * Ds * Ds) * K2s +
                (m + 4) * (m + 3) * (m + 2) * (m + 1) * (DN * Ds) * (K1s * K1s) := by
                rw [hc1, hc2, hc3]; simp only [Nat.mul_assoc]

/-! ### `DER-15032` Main Theorems -/

/-- **`DER-15032` Part 1 (Exact finite-tuple mean):**
Under equal weights `(A * B)^(-N)` on `(Fin A × Fin B)^N`, `meanR A B N = pGrid A B` for all
`A ≥ 1, B ≥ 1, N ≥ 2`. -/
theorem meanR_eq_pGrid (A B N : Nat) (hA : 1 ≤ A) (hB : 1 ≤ B) (hN : 2 ≤ N) :
    meanR A B N = pGrid A B := by
  unfold meanR tupleHatR
  let sites := gridSites A B
  have hlen : sites.length = A * B := gridSites_length A B
  have hD_pos : 0 < A * B := Nat.mul_pos (by omega) (by omega)
  have hDN_pos : 0 < (A * B) ^ N := Nat.pow_pos hD_pos
  have hDN_ne : natToQ ((A * B) ^ N) ≠ 0 := natToQ_ne_zero hDN_pos
  have hN_ne : natToQ N ≠ 0 := natToQ_ne_zero (by omega)
  have hNm1_ne : natToQ (N - 1) ≠ 0 := natToQ_ne_zero (by omega)
  have hNN_ne : natToQ N * natToQ (N - 1) ≠ 0 := Q.mul_ne_zero hN_ne hNm1_ne
  have hA_ne : natToQ A ≠ 0 := natToQ_ne_zero (by omega)
  have hB_ne : natToQ B ≠ 0 := natToQ_ne_zero (by omega)
  have hD_ne : natToQ (A * B) ≠ 0 := natToQ_ne_zero hD_pos
  -- Pull `(2 / (N * (N - 1)))` outside the tuple sum
  have hmap : ((allTuples sites N).map fun xs =>
        (2 : Q) * natToQ (tupleRelCount xs) / (natToQ N * natToQ (N - 1))) =
      ((allTuples sites N).map fun xs =>
        ((2 : Q) / (natToQ N * natToQ (N - 1))) * natToQ (tupleRelCount xs)) := by
    apply List.map_congr_left
    intro xs _
    simp only [Q.div_def]
    generalize natToQ (tupleRelCount xs) = R
    generalize (natToQ N * natToQ (N - 1))⁻¹ = I
    rat_ring
  rw [hmap, listQSum_map_mul_left, listQSum_map_natToQ]
  have hsum := sum_allTuples_relCount sites N
  rw [hlen] at hsum
  have hK1 := grid_K1_closed A B hA hB
  have hge4 : 4 ≤ (A + 1) * (B + 1) :=
    Nat.mul_le_mul (show 2 ≤ A + 1 by omega) (show 2 ≤ B + 1 by omega)
  have hK1_Q : natToQ (sites.map (siteDeg sites)).sum =
      pGrid A B * (natToQ (A * B) * natToQ (A * B)) := by
    unfold pGrid
    have h2K1 : (2 : Q) * natToQ (sites.map (siteDeg sites)).sum =
        natToQ (A * B) * (natToQ (A + 1) * natToQ (B + 1) - 4) := by
      have c2 : (2 : Q) = natToQ 2 := rfl
      have c4 : (4 : Q) = natToQ 4 := rfl
      rw [c2, ← natToQ_mul, hK1, natToQ_mul, natToQ_sub hge4, natToQ_mul (A + 1) (B + 1), c4]
    have hden : (2 : Q) * natToQ A * natToQ B ≠ 0 :=
      Q.mul_ne_zero (Q.mul_ne_zero two_ne_zero hA_ne) hB_ne
    apply q_mul_cancel_left two_ne_zero
    rw [h2K1]
    have hAB : natToQ (A * B) = natToQ A * natToQ B := natToQ_mul A B
    rw [hAB]
    calc natToQ A * natToQ B * (natToQ (A + 1) * natToQ (B + 1) - 4)
      _ = (natToQ (A + 1) * natToQ (B + 1) - 4) / (2 * natToQ A * natToQ B) *
            (2 * natToQ A * natToQ B) * (natToQ A * natToQ B) := by
          rw [Q.div_mul_cancel hden]
          generalize natToQ A = QA; generalize natToQ B = QB
          generalize natToQ (A + 1) * natToQ (B + 1) - 4 = X; rat_ring
      _ = 2 * ((natToQ (A + 1) * natToQ (B + 1) - 4) / (2 * natToQ A * natToQ B) *
            (natToQ A * natToQ B * (natToQ A * natToQ B))) := by
          generalize (natToQ (A + 1) * natToQ (B + 1) - 4) / (2 * natToQ A * natToQ B) = P
          generalize natToQ A = QA; generalize natToQ B = QB; rat_ring
  have hsumQ : (2 : Q) * (natToQ (A * B) * natToQ (A * B)) *
        natToQ ((allTuples sites N).map tupleRelCount).sum =
      natToQ N * natToQ (N - 1) * natToQ ((A * B) ^ N) *
        (pGrid A B * (natToQ (A * B) * natToQ (A * B))) := by
    have c2 : (2 : Q) = natToQ 2 := rfl
    have hq := congrArg natToQ hsum
    simp only [natToQ_mul] at hq
    rw [← natToQ_mul A B] at hq
    rw [c2, hq, hK1_Q]
  have hDD_ne : natToQ (A * B) * natToQ (A * B) ≠ 0 := Q.mul_ne_zero hD_ne hD_ne
  have hsum_simp : (2 : Q) * natToQ ((allTuples sites N).map tupleRelCount).sum =
      natToQ N * natToQ (N - 1) * natToQ ((A * B) ^ N) * pGrid A B := by
    apply q_mul_cancel_right hDD_ne
    calc (2 : Q) * natToQ ((allTuples sites N).map tupleRelCount).sum * (natToQ (A * B) * natToQ (A * B))
      _ = 2 * (natToQ (A * B) * natToQ (A * B)) * natToQ ((allTuples sites N).map tupleRelCount).sum := by
          generalize natToQ ((allTuples sites N).map tupleRelCount).sum = S
          generalize natToQ (A * B) * natToQ (A * B) = DD; rat_ring
      _ = _ := hsumQ
      _ = _ := by
          generalize natToQ N * natToQ (N - 1) * natToQ ((A * B) ^ N) = C
          generalize pGrid A B = P; generalize natToQ (A * B) * natToQ (A * B) = DD; rat_ring
  rw [Q.div_eq_iff hDN_ne]
  calc (2 : Q) / (natToQ N * natToQ (N - 1)) * natToQ ((allTuples sites N).map tupleRelCount).sum
    _ = ((2 : Q) * natToQ ((allTuples sites N).map tupleRelCount).sum) / (natToQ N * natToQ (N - 1)) := by
        simp only [Q.div_def]
        generalize natToQ ((allTuples sites N).map tupleRelCount).sum = S
        generalize (natToQ N * natToQ (N - 1))⁻¹ = I; rat_ring
    _ = (natToQ N * natToQ (N - 1) * natToQ ((A * B) ^ N) * pGrid A B) / (natToQ N * natToQ (N - 1)) := by
        rw [hsum_simp]
    _ = pGrid A B * natToQ ((A * B) ^ N) := by
        rw [Q.div_eq_iff hNN_ne]
        generalize natToQ N * natToQ (N - 1) = NN
        generalize natToQ ((A * B) ^ N) = DN; generalize pGrid A B = P; rat_ring

/-- Concrete check `p_{2,2} = 5/8`, `gamma_{2,2} = 1/64`, `V_{2,2,3} = 17/192`, and
`p_{2,3} = 2/3`, `V_{2,3,4} = 4/81`. -/
theorem grid_moments_concrete_witnesses :
    pGrid 2 2 = 5 / 8 ∧
    gammaGrid 2 2 = 1 / 64 ∧
    varGrid 2 2 3 = 17 / 192 ∧
    pGrid 2 3 = 2 / 3 ∧
    varGrid 2 3 4 = 4 / 81 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- **`DER-15032` Part 1b (Square-grid mean bias bound):**
For every `M ≥ 2`, `p_{M,M} = 1/2 + (2 M - 3) / (2 M^2)` and `|p_{M,M} - 1/2| ≤ 1 / M`. -/
theorem pGrid_square_bias_bound (M : Nat) (hM : 2 ≤ M) :
    pGrid M M - 1 / 2 = (2 * natToQ M - 3) / (2 * natToQ M * natToQ M) ∧
    qAbs (pGrid M M - 1 / 2) ≤ 1 / natToQ M := by
  have hM_pos : (0 : Q) < natToQ M := natToQ_pos (by omega)
  have hM_ne : natToQ M ≠ 0 := Q.ne_of_gt hM_pos
  have hden_pos : (0 : Q) < 2 * natToQ M * natToQ M :=
    Q.mul_pos (Q.mul_pos (by decide +kernel) hM_pos) hM_pos
  have hden_ne : 2 * natToQ M * natToQ M ≠ 0 := Q.ne_of_gt hden_pos
  have hdiff : pGrid M M - 1 / 2 = (2 * natToQ M - 3) / (2 * natToQ M * natToQ M) := by
    unfold pGrid
    rw [Q.eq_div_iff hden_ne, Q.sub_mul, Q.div_mul_cancel hden_ne, natToQ_add, natToQ_one]
    have hhalf : (1 / 2 : Q) * (2 * natToQ M * natToQ M) = natToQ M * natToQ M := by
      have h12 : (1 / 2 : Q) * 2 = 1 := by decide +kernel
      calc (1 / 2 : Q) * (2 * natToQ M * natToQ M)
        _ = ((1 / 2 : Q) * 2) * (natToQ M * natToQ M) := by
            generalize (1 / 2 : Q) = H; generalize natToQ M = QM; rat_ring
        _ = natToQ M * natToQ M := by rw [h12, Q.one_mul]
    rw [hhalf]
    have c14 : (1 : Q) + -4 = -3 := by decide +kernel
    generalize natToQ M = QM
    calc (QM + 1) * (QM + 1) - 4 - QM * QM
      _ = QM + (QM + (1 + -4)) := by rat_ring
      _ = QM + (QM + -3) := by rw [c14]
      _ = 2 * QM - 3 := by rat_ring
  refine ⟨hdiff, ?_⟩
  rw [hdiff]
  have hnum_pos : (0 : Q) ≤ 2 * natToQ M - 3 := by
    have h2M : (3 : Q) ≤ 2 * natToQ M := by
      have c2 : (2 : Q) = natToQ 2 := rfl
      have c3 : (3 : Q) = natToQ 3 := rfl
      rw [c2, c3, ← natToQ_mul]
      exact natToQ_le (by omega)
    exact (Q.le_iff_sub_nonneg 3 (2 * natToQ M)).mp h2M
  rw [qAbs_of_nonneg (q_div_nonneg hnum_pos hden_pos)]
  rw [q_div_le_iff hden_pos]
  have hrhs : 1 / natToQ M * (2 * natToQ M * natToQ M) = 2 * natToQ M := by
    calc 1 / natToQ M * (2 * natToQ M * natToQ M)
      _ = (1 / natToQ M * natToQ M) * (2 * natToQ M) := by
          generalize 1 / natToQ M = IM; generalize natToQ M = QM; rat_ring
      _ = 2 * natToQ M := by rw [Q.div_mul_cancel hM_ne, Q.one_mul]
  rw [hrhs]
  exact (Q.le_iff_sub_nonneg _ _).mpr (by
    have e : 2 * natToQ M - (2 * natToQ M - 3) = 3 := by
      generalize natToQ M = QM; rat_ring
    rw [e]; decide +kernel)

/-- **`DER-15032` Part 2 (Exact finite-tuple second moment & U-statistic variance):**
For all `A ≥ 1, B ≥ 1, N ≥ 2`, `meanSqR A B N = pGrid A B ^ 2 + varGrid A B N`. -/
theorem meanSqR_eq_pGrid_sq_add_varGrid (A B N : Nat) (hA : 1 ≤ A) (hB : 1 ≤ B) (hN : 2 ≤ N) :
    meanSqR A B N = pGrid A B * pGrid A B + varGrid A B N := by
  unfold meanSqR tupleHatR varGrid
  let sites := gridSites A B
  let D := A * B
  have hlen : sites.length = D := gridSites_length A B
  have hD_pos : 0 < D := Nat.mul_pos (by omega) (by omega)
  have hD_ne : natToQ D ≠ 0 := natToQ_ne_zero hD_pos
  have hDN_ne : natToQ (D ^ N) ≠ 0 := natToQ_ne_zero (Nat.pow_pos hD_pos)
  have hN_ne : natToQ N ≠ 0 := natToQ_ne_zero (by omega)
  have hNm1_ne : natToQ (N - 1) ≠ 0 := natToQ_ne_zero (by omega)
  have hNN_ne : natToQ N * natToQ (N - 1) ≠ 0 := Q.mul_ne_zero hN_ne hNm1_ne
  have hA_ne : natToQ A ≠ 0 := natToQ_ne_zero (by omega)
  have hB_ne : natToQ B ≠ 0 := natToQ_ne_zero (by omega)
  -- Pull `4 / (N * (N - 1))^2` outside the sum
  have hmap : ((allTuples sites N).map fun xs =>
        ((2 : Q) * natToQ (tupleRelCount xs) / (natToQ N * natToQ (N - 1))) *
        ((2 : Q) * natToQ (tupleRelCount xs) / (natToQ N * natToQ (N - 1)))) =
      ((allTuples sites N).map fun xs =>
        ((4 : Q) / ((natToQ N * natToQ (N - 1)) * (natToQ N * natToQ (N - 1)))) *
          natToQ (tupleRelCount xs * tupleRelCount xs)) := by
    apply List.map_congr_left
    intro xs _
    rw [natToQ_mul, Q.div_mul_div, Q.div_def, Q.div_def]
    have c4 : (4 : Q) = 2 * 2 := by decide +kernel
    rw [c4]
    generalize natToQ (tupleRelCount xs) = R
    generalize ((natToQ N * natToQ (N - 1)) * (natToQ N * natToQ (N - 1)))⁻¹ = I
    rat_ring
  rw [hmap, listQSum_map_mul_left, listQSum_map_natToQ]
  -- Express `K_1 = p * D^2` and `K_2 = (p^2 + gamma) * D^3`
  have hK1_Q : natToQ (sites.map (siteDeg sites)).sum = pGrid A B * (natToQ D * natToQ D) := by
    have hK1 := grid_K1_closed A B hA hB
    have hge4 : 4 ≤ (A + 1) * (B + 1) :=
      Nat.mul_le_mul (show 2 ≤ A + 1 by omega) (show 2 ≤ B + 1 by omega)
    have h2K1 : (2 : Q) * natToQ (sites.map (siteDeg sites)).sum =
        natToQ D * (natToQ (A + 1) * natToQ (B + 1) - 4) := by
      have c2 : (2 : Q) = natToQ 2 := rfl
      have c4 : (4 : Q) = natToQ 4 := rfl
      rw [c2, ← natToQ_mul, hK1, natToQ_mul, natToQ_sub hge4, natToQ_mul (A + 1) (B + 1), c4]
    have hden : (2 : Q) * natToQ A * natToQ B ≠ 0 :=
      Q.mul_ne_zero (Q.mul_ne_zero two_ne_zero hA_ne) hB_ne
    apply q_mul_cancel_left two_ne_zero
    rw [h2K1]
    unfold pGrid
    have hAB : natToQ D = natToQ A * natToQ B := natToQ_mul A B
    rw [hAB]
    calc natToQ A * natToQ B * (natToQ (A + 1) * natToQ (B + 1) - 4)
      _ = (natToQ (A + 1) * natToQ (B + 1) - 4) / (2 * natToQ A * natToQ B) *
            (2 * natToQ A * natToQ B) * (natToQ A * natToQ B) := by
          rw [Q.div_mul_cancel hden]
          generalize natToQ A = QA; generalize natToQ B = QB
          generalize natToQ (A + 1) * natToQ (B + 1) - 4 = X; rat_ring
      _ = 2 * ((natToQ (A + 1) * natToQ (B + 1) - 4) / (2 * natToQ A * natToQ B) *
            (natToQ A * natToQ B * (natToQ A * natToQ B))) := by
          generalize (natToQ (A + 1) * natToQ (B + 1) - 4) / (2 * natToQ A * natToQ B) = P
          generalize natToQ A = QA; generalize natToQ B = QB; rat_ring
  have hK2_Q : natToQ (sites.map fun p => siteDeg sites p * siteDeg sites p).sum =
      (pGrid A B * pGrid A B + gammaGrid A B) * (natToQ D * natToQ D * natToQ D) := by
    have hK2 := grid_K2_closed_Q A B hA hB
    have hD3_eq : natToQ (D ^ 3) = natToQ D * natToQ D * natToQ D := by
      have e3 : D ^ 3 = D * D * D := by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      rw [e3, natToQ_mul, natToQ_mul]
    have hD3_ne : natToQ (D ^ 3) ≠ 0 := by
      rw [hD3_eq]; exact Q.mul_ne_zero (Q.mul_ne_zero hD_ne hD_ne) hD_ne
    have h1 := (Q.div_eq_iff hD3_ne).mp hK2
    rwa [hD3_eq] at h1
  -- Lift `sum_allTuples_relCount_sq` to `Q` and cancel `D^4`!
  have hsum2 := sum_allTuples_relCount_sq sites N
  rw [hlen] at hsum2
  have hsum2Q : (4 : Q) * natToQ ((allTuples sites N).map fun xs => tupleRelCount xs * tupleRelCount xs).sum =
      natToQ (D ^ N) * (
        2 * natToQ N * natToQ (N - 1) * pGrid A B +
        4 * natToQ N * natToQ (N - 1) * natToQ (N - 2) * (pGrid A B * pGrid A B + gammaGrid A B) +
        natToQ N * natToQ (N - 1) * natToQ (N - 2) * natToQ (N - 3) * (pGrid A B * pGrid A B)) := by
    have hD4_ne : natToQ D * natToQ D * natToQ D * natToQ D ≠ 0 :=
      Q.mul_ne_zero (Q.mul_ne_zero (Q.mul_ne_zero hD_ne hD_ne) hD_ne) hD_ne
    apply q_mul_cancel_right hD4_ne
    have hq := congrArg natToQ hsum2
    have hDN1 : natToQ (D ^ (N + 1)) = natToQ (D ^ N) * natToQ D := by
      rw [Nat.pow_succ, natToQ_mul]
    have hDN2 : natToQ (D ^ (N + 2)) = natToQ (D ^ N) * natToQ D * natToQ D := by
      rw [Nat.pow_succ, Nat.pow_succ, natToQ_mul, natToQ_mul]
    simp only [natToQ_add, natToQ_mul] at hq
    rw [hDN2, hDN1, hK1_Q, hK2_Q] at hq
    have c4 : natToQ 4 = (4 : Q) := rfl
    have c2 : natToQ 2 = (2 : Q) := rfl
    rw [c4, c2] at hq
    calc (4 : Q) * natToQ ((allTuples sites N).map fun xs => tupleRelCount xs * tupleRelCount xs).sum *
          (natToQ D * natToQ D * natToQ D * natToQ D)
      _ = 4 * (natToQ D * natToQ D * natToQ D * natToQ D) *
            natToQ ((allTuples sites N).map fun xs => tupleRelCount xs * tupleRelCount xs).sum := by
          generalize natToQ ((allTuples sites N).map fun xs => tupleRelCount xs * tupleRelCount xs).sum = S
          generalize natToQ D = QD; rat_ring
      _ = _ := hq
      _ = _ := by
          generalize natToQ (D ^ N) = DN; generalize natToQ D = QD
          generalize natToQ N = QN; generalize natToQ (N - 1) = QN1
          generalize natToQ (N - 2) = QN2; generalize natToQ (N - 3) = QN3
          generalize pGrid A B = P; generalize gammaGrid A B = G
          have t1 : 2 * QN * QN1 * (DN * QD * QD) * (P * (QD * QD)) =
              DN * (2 * QN * QN1 * P) * (QD * QD * QD * QD) := by
            generalize 2 * QN * QN1 = C; rat_ring
          have t2 : 4 * QN * QN1 * QN2 * (DN * QD) * ((P * P + G) * (QD * QD * QD)) =
              DN * (4 * QN * QN1 * QN2 * (P * P + G)) * (QD * QD * QD * QD) := by
            generalize 4 * QN * QN1 * QN2 = C; generalize P * P + G = PG; rat_ring
          have t3 : QN * QN1 * QN2 * QN3 * DN * (P * (QD * QD) * (P * (QD * QD))) =
              DN * (QN * QN1 * QN2 * QN3 * (P * P)) * (QD * QD * QD * QD) := by
            generalize QN * QN1 * QN2 * QN3 = C; rat_ring
          rw [t1, t2, t3, ← Q.add_mul, ← Q.add_mul, ← Q.mul_add, ← Q.mul_add]
  -- Check polynomial identity for `N ≥ 2`:
  -- `2 N(N-1) p + 4 N(N-1)(N-2) (p^2 + g) + N(N-1)(N-2)(N-3) p^2 = (N(N-1))^2 p^2 + N(N-1)(2 p(1-p) + 4(N-2) g)`
  have hpoly :
      2 * natToQ N * natToQ (N - 1) * pGrid A B +
      4 * natToQ N * natToQ (N - 1) * natToQ (N - 2) * (pGrid A B * pGrid A B + gammaGrid A B) +
      natToQ N * natToQ (N - 1) * natToQ (N - 2) * natToQ (N - 3) * (pGrid A B * pGrid A B) =
      (natToQ N * natToQ (N - 1)) * (natToQ N * natToQ (N - 1)) * (pGrid A B * pGrid A B) +
      (natToQ N * natToQ (N - 1)) * (2 * pGrid A B * (1 - pGrid A B) + 4 * natToQ (N - 2) * gammaGrid A B) := by
    have hN1 : natToQ (N - 1) = natToQ N - 1 := by rw [natToQ_sub (by omega), natToQ_one]
    have hN2 : natToQ (N - 2) = natToQ N - 2 := by rw [natToQ_sub (by omega), natToQ_two]
    dec_cases hN2eq : N = 2
    · subst hN2eq
      have c0 : natToQ 0 = 0 := rfl
      have c1 : natToQ 1 = 1 := rfl
      have c2 : natToQ 2 = 2 := rfl
      simp only [show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl, show 2 - 3 = 0 from rfl,
        c0, c1, c2]
      generalize pGrid A B = P; generalize gammaGrid A B = G; rat_ring
    · have hN3 : natToQ (N - 3) = natToQ N - 3 := by
        rw [natToQ_sub (by omega)]; rfl
      rw [hN1, hN2, hN3]
      generalize natToQ N = QN; generalize pGrid A B = P; generalize gammaGrid A B = G
      have hquad : 4 * (QN - 2) + (QN - 2) * (QN - 3) = QN * (QN - 1) - 2 := by
        have c42 : (4 : Q) * (-2) = -8 := by decide +kernel
        have c23 : (-2 : Q) * (-3) = 6 := by decide +kernel
        have c86 : (-8 : Q) + 6 = -2 := by decide +kernel
        have c432 : (4 : Q) + (-3 + -2) = -1 := by decide +kernel
        have h1 : 4 * (QN - 2) = 4 * QN + -8 := by
          calc 4 * (QN - 2) = 4 * QN + 4 * (-2) := by rat_ring
            _ = 4 * QN + -8 := by rw [c42]
        have h2 : (QN - 2) * (QN - 3) = QN * QN + (-3 + -2) * QN + 6 := by
          calc (QN - 2) * (QN - 3) = QN * QN + (-3 + -2) * QN + (-2) * (-3) := by rat_ring
            _ = QN * QN + (-3 + -2) * QN + 6 := by rw [c23]
        rw [h1, h2]
        calc (4 * QN + -8) + (QN * QN + (-3 + -2) * QN + 6)
          _ = QN * QN + (4 + (-3 + -2)) * QN + (-8 + 6) := by rat_ring
          _ = QN * QN + (-1) * QN + -2 := by rw [c432, c86]
          _ = QN * (QN - 1) - 2 := by rat_ring
      have hfactor :
          2 * P + 4 * (QN - 2) * (P * P + G) + (QN - 2) * (QN - 3) * (P * P) =
          (QN * (QN - 1)) * (P * P) + (2 * P * (1 - P) + 4 * (QN - 2) * G) := by
        calc 2 * P + 4 * (QN - 2) * (P * P + G) + (QN - 2) * (QN - 3) * (P * P)
          _ = (4 * (QN - 2) + (QN - 2) * (QN - 3)) * (P * P) + 2 * P + 4 * (QN - 2) * G := by
              generalize 4 * (QN - 2) = A; generalize (QN - 2) * (QN - 3) = B; generalize P * P = PP; rat_ring
          _ = (QN * (QN - 1) - 2) * (P * P) + 2 * P + 4 * (QN - 2) * G := by rw [hquad]
          _ = (QN * (QN - 1)) * (P * P) + (2 * P * (1 - P) + 4 * (QN - 2) * G) := by
              generalize QN * (QN - 1) = NN; generalize 4 * (QN - 2) * G = GG; rat_ring
      calc 2 * QN * (QN - 1) * P + 4 * QN * (QN - 1) * (QN - 2) * (P * P + G) +
            QN * (QN - 1) * (QN - 2) * (QN - 3) * (P * P)
        _ = (QN * (QN - 1)) * (2 * P + 4 * (QN - 2) * (P * P + G) + (QN - 2) * (QN - 3) * (P * P)) := by
            rw [Q.mul_assoc 2 QN (QN - 1), Q.mul_assoc 4 QN (QN - 1)]
            generalize QN * (QN - 1) = NN; generalize QN - 2 = Q2; generalize QN - 3 = Q3
            generalize P * P = PP; rat_ring
        _ = (QN * (QN - 1)) * ((QN * (QN - 1)) * (P * P) + (2 * P * (1 - P) + 4 * (QN - 2) * G)) := by
            rw [hfactor]
        _ = _ := by
            generalize QN * (QN - 1) = NN; generalize P * P = PP
            generalize 2 * P * (1 - P) + 4 * (QN - 2) * G = V; rat_ring
  rw [hpoly] at hsum2Q
  rw [Q.div_eq_iff hDN_ne]
  have hNN2_ne : (natToQ N * natToQ (N - 1)) * (natToQ N * natToQ (N - 1)) ≠ 0 :=
    Q.mul_ne_zero hNN_ne hNN_ne
  calc (4 : Q) / ((natToQ N * natToQ (N - 1)) * (natToQ N * natToQ (N - 1))) *
        natToQ ((allTuples sites N).map fun xs => tupleRelCount xs * tupleRelCount xs).sum
    _ = ((4 : Q) * natToQ ((allTuples sites N).map fun xs => tupleRelCount xs * tupleRelCount xs).sum) /
          ((natToQ N * natToQ (N - 1)) * (natToQ N * natToQ (N - 1))) := by
        simp only [Q.div_def]
        generalize natToQ ((allTuples sites N).map fun xs => tupleRelCount xs * tupleRelCount xs).sum = S
        generalize ((natToQ N * natToQ (N - 1)) * (natToQ N * natToQ (N - 1)))⁻¹ = I
        rat_ring
    _ = (natToQ (D ^ N) * ((natToQ N * natToQ (N - 1)) * (natToQ N * natToQ (N - 1)) *
          (pGrid A B * pGrid A B) + (natToQ N * natToQ (N - 1)) *
          (2 * pGrid A B * (1 - pGrid A B) + 4 * natToQ (N - 2) * gammaGrid A B))) /
          ((natToQ N * natToQ (N - 1)) * (natToQ N * natToQ (N - 1))) := by
        rw [hsum2Q]
    _ = (pGrid A B * pGrid A B +
          (2 * pGrid A B * (1 - pGrid A B) + 4 * natToQ (N - 2) * gammaGrid A B) /
            (natToQ N * natToQ (N - 1))) * natToQ (D ^ N) := by
        rw [Q.div_eq_iff hNN2_ne, Q.mul_add, Q.add_mul, Q.add_mul]
        congr 1
        · generalize natToQ (D ^ N) = DN
          generalize natToQ N * natToQ (N - 1) = NN
          generalize pGrid A B = P; rat_ring
        · calc natToQ (D ^ N) * (natToQ N * natToQ (N - 1) *
                (2 * pGrid A B * (1 - pGrid A B) + 4 * natToQ (N - 2) * gammaGrid A B))
            _ = (2 * pGrid A B * (1 - pGrid A B) + 4 * natToQ (N - 2) * gammaGrid A B) /
                  (natToQ N * natToQ (N - 1)) * (natToQ N * natToQ (N - 1)) *
                  (natToQ N * natToQ (N - 1) * natToQ (D ^ N)) := by
                rw [Q.div_mul_cancel hNN_ne]
                generalize (2 * pGrid A B * (1 - pGrid A B) + 4 * natToQ (N - 2) * gammaGrid A B) = W
                generalize natToQ N * natToQ (N - 1) = NN
                generalize natToQ (D ^ N) = DN; rat_ring
            _ = _ := by
                generalize (2 * pGrid A B * (1 - pGrid A B) + 4 * natToQ (N - 2) * gammaGrid A B) /
                  (natToQ N * natToQ (N - 1)) = V
                generalize natToQ N * natToQ (N - 1) = NN
                generalize natToQ (D ^ N) = DN; rat_ring

/-- **`DER-15032` Part 3a (Sharp uniform variance bound `C = 1/2`):**
For all `A, B, N ≥ 2`,
`V_{A,B,N} ≤ (2 N + 5) / (18 N (N - 1)) ≤ 1 / (2 N)`. -/
theorem varGrid_uniform_bounds (A B N : Nat) (hA : 2 ≤ A) (hB : 2 ≤ B) (hN : 2 ≤ N) :
    varGrid A B N ≤ (2 * natToQ N + 5) / (18 * natToQ N * natToQ (N - 1)) ∧
    (2 * natToQ N + 5) / (18 * natToQ N * natToQ (N - 1)) ≤ 1 / (2 * natToQ N) := by
  have hN_pos : (0 : Q) < natToQ N := natToQ_pos (by omega)
  have hNm1_pos : (0 : Q) < natToQ (N - 1) := natToQ_pos (by omega)
  have hNN_pos : (0 : Q) < natToQ N * natToQ (N - 1) := Q.mul_pos hN_pos hNm1_pos
  have hA_pos : (0 : Q) < natToQ A := natToQ_pos (by omega)
  have hB_pos : (0 : Q) < natToQ B := natToQ_pos (by omega)
  -- `p(1 - p) ≤ 1/4`
  have hp_le : pGrid A B * (1 - pGrid A B) ≤ 1 / 4 := by
    have hdiff : (1 / 4 : Q) - pGrid A B * (1 - pGrid A B) =
        (pGrid A B - 1 / 2) * (pGrid A B - 1 / 2) := by
      have c14 : (1 / 2 : Q) * (1 / 2) = 1 / 4 := by decide +kernel
      have c2h : (2 : Q) * (1 / 2) = 1 := by decide +kernel
      calc (1 / 4 : Q) - pGrid A B * (1 - pGrid A B)
        _ = (1 / 2 : Q) * (1 / 2) - pGrid A B * (1 - pGrid A B) := by rw [c14]
        _ = pGrid A B * pGrid A B - (2 * (1 / 2)) * pGrid A B + (1 / 2) * (1 / 2) := by
            rw [c2h]; generalize pGrid A B = P; generalize (1 / 2 : Q) = H; rat_ring
        _ = (pGrid A B - 1 / 2) * (pGrid A B - 1 / 2) := by
            generalize pGrid A B = P; generalize (1 / 2 : Q) = H; rat_ring
    exact (Q.le_iff_sub_nonneg _ _).mpr (by rw [hdiff]; exact q_sq_nonneg _)
  -- `gamma_{A,B} ≤ 1/36`
  have hgamma_le : gammaGrid A B ≤ 1 / 36 := by
    unfold gammaGrid
    have hden_pos : (0 : Q) < 36 * natToQ A * natToQ A * natToQ B * natToQ B :=
      Q.mul_pos (Q.mul_pos (Q.mul_pos (Q.mul_pos (by decide +kernel) hA_pos) hA_pos) hB_pos) hB_pos
    rw [q_div_le_iff hden_pos]
    have hrhs : (1 / 36 : Q) * (36 * natToQ A * natToQ A * natToQ B * natToQ B) =
        natToQ (A * A) * natToQ (B * B) := by
      have c36 : (1 / 36 : Q) * 36 = 1 := by decide +kernel
      rw [natToQ_mul, natToQ_mul]
      calc (1 / 36 : Q) * (36 * natToQ A * natToQ A * natToQ B * natToQ B)
        _ = ((1 / 36 : Q) * 36) * (natToQ A * natToQ A * (natToQ B * natToQ B)) := by
            generalize (1 / 36 : Q) = I; generalize natToQ A = QA; generalize natToQ B = QB; rat_ring
        _ = natToQ A * natToQ A * (natToQ B * natToQ B) := by rw [c36, Q.one_mul]
    rw [hrhs, ← natToQ_mul, ← natToQ_mul]
    exact natToQ_le (Nat.mul_le_mul (Nat.sub_le (A * A) 1) (Nat.sub_le (B * B) 1))
  -- Combine `2 p(1-p) + 4(N-2) gamma ≤ (2 N + 5) / 18`
  have hnum_le : 2 * pGrid A B * (1 - pGrid A B) + 4 * natToQ (N - 2) * gammaGrid A B ≤
      (2 * natToQ N + 5) / 18 := by
    have h1 : 2 * pGrid A B * (1 - pGrid A B) ≤ 2 * (1 / 4 : Q) := by
      rw [Q.mul_assoc]
      exact q_mul_le_mul_of_nonneg_left hp_le (by decide +kernel)
    have h2 : 4 * natToQ (N - 2) * gammaGrid A B ≤ 4 * natToQ (N - 2) * (1 / 36 : Q) := by
      exact q_mul_le_mul_of_nonneg_left hgamma_le (Q.mul_nonneg (by decide +kernel) (natToQ_nonneg _))
    have hsum := q_add_le_add h1 h2
    have heq : 2 * (1 / 4 : Q) + 4 * natToQ (N - 2) * (1 / 36 : Q) = (2 * natToQ N + 5) / 18 := by
      rw [natToQ_sub hN, natToQ_two, Q.eq_div_iff (by decide : (18 : Q) ≠ 0)]
      have h18_1 : (2 * (1 / 4 : Q)) * 18 = 9 := by decide +kernel
      have h18_2 : (4 : Q) * (1 / 36 : Q) * 18 = 2 := by decide +kernel
      calc (2 * (1 / 4 : Q) + 4 * (natToQ N - 2) * (1 / 36 : Q)) * 18
        _ = (2 * (1 / 4 : Q)) * 18 + (4 * (1 / 36 : Q) * 18) * (natToQ N - 2) := by
            generalize (1 / 4 : Q) = Q4; generalize (1 / 36 : Q) = Q36
            generalize natToQ N = QN; rat_ring
        _ = 9 + 2 * (natToQ N - 2) := by rw [h18_1, h18_2]
        _ = 2 * natToQ N + 5 := by
            have c94 : (9 : Q) + (-2 + -2) = 5 := by decide +kernel
            generalize natToQ N = QN
            calc 9 + 2 * (QN - 2) = QN + (QN + (9 + (-2 + -2))) := by rat_ring
              _ = QN + (QN + 5) := by rw [c94]
              _ = 2 * QN + 5 := by rat_ring
    rwa [heq] at hsum
  constructor
  · unfold varGrid
    have h18_pos : (0 : Q) < 18 * natToQ N * natToQ (N - 1) :=
      Q.mul_pos (Q.mul_pos (by decide +kernel) hN_pos) hNm1_pos
    have h18_eq : (2 * natToQ N + 5) / (18 * natToQ N * natToQ (N - 1)) =
        ((2 * natToQ N + 5) / 18) / (natToQ N * natToQ (N - 1)) := by
      rw [Q.div_eq_iff (Q.ne_of_gt h18_pos)]
      calc (2 * natToQ N + 5)
        _ = ((2 * natToQ N + 5) / 18 * 18) := by rw [Q.div_mul_cancel (by decide : (18 : Q) ≠ 0)]
        _ = (((2 * natToQ N + 5) / 18) / (natToQ N * natToQ (N - 1)) * (natToQ N * natToQ (N - 1))) * 18 := by
            rw [Q.div_mul_cancel (Q.ne_of_gt hNN_pos)]
        _ = _ := by
            generalize ((2 * natToQ N + 5) / 18) / (natToQ N * natToQ (N - 1)) = W
            generalize natToQ N = QN; generalize natToQ (N - 1) = QN1; rat_ring
    rw [h18_eq, Q.div_def, Q.div_def]
    exact q_mul_le_mul_of_nonneg_right hnum_le (q_le_of_lt (Q.inv_pos.mpr hNN_pos))
  · have h18_pos : (0 : Q) < 18 * natToQ N * natToQ (N - 1) :=
      Q.mul_pos (Q.mul_pos (by decide +kernel) hN_pos) hNm1_pos
    have h2N_ne : 2 * natToQ N ≠ 0 := Q.mul_ne_zero two_ne_zero (Q.ne_of_gt hN_pos)
    rw [q_div_le_iff h18_pos]
    have hrhs : 1 / (2 * natToQ N) * (18 * natToQ N * natToQ (N - 1)) = 9 * natToQ (N - 1) := by
      have c18 : (18 : Q) = 2 * 9 := by decide +kernel
      calc 1 / (2 * natToQ N) * (18 * natToQ N * natToQ (N - 1))
        _ = (1 / (2 * natToQ N) * (2 * natToQ N)) * (9 * natToQ (N - 1)) := by
            rw [c18]; generalize 1 / (2 * natToQ N) = I; generalize natToQ N = QN
            generalize natToQ (N - 1) = QN1; rat_ring
        _ = 9 * natToQ (N - 1) := by rw [Q.div_mul_cancel h2N_ne, Q.one_mul]
    rw [hrhs, natToQ_sub (by omega : 1 ≤ N), natToQ_one]
    have hdiff : 9 * (natToQ N - 1) - (2 * natToQ N + 5) = 7 * (natToQ N - 2) := by
      have c9 : (9 : Q) = 7 + 2 := by decide +kernel
      have c14 : (-9 : Q) + -5 = -(7 * 2) := by decide +kernel
      generalize natToQ N = QN
      calc 9 * (QN - 1) - (2 * QN + 5)
        _ = (7 + 2) * QN + (-9 + -5) - 2 * QN := by rw [← c9]; rat_ring
        _ = (7 + 2) * QN + -(7 * 2) - 2 * QN := by rw [c14]
        _ = 7 * (QN - 2) := by rat_ring
    exact (Q.le_iff_sub_nonneg _ _).mpr (by
      rw [hdiff]
      exact Q.mul_nonneg (by decide +kernel) ((Q.le_iff_sub_nonneg 2 (natToQ N)).mp (natToQ_le hN)))

/-- Sharpness of `C = 1/2` at `N = 2` on square grids `A = B = M ≥ 2`:
`2 * V_{M,M,2} = 1/2 - 2 * (p_{M,M} - 1/2)^2`. -/
theorem varGrid_sharp_at_N2 (M : Nat) (_hM : 2 ≤ M) :
    2 * varGrid M M 2 = 1 / 2 - 2 * (pGrid M M - 1 / 2) * (pGrid M M - 1 / 2) := by
  unfold varGrid
  have c0 : natToQ 0 = 0 := rfl
  have c1 : natToQ 1 = 1 := rfl
  have c2 : natToQ 2 = 2 := rfl
  simp only [show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl, c0, c1, c2,
    Q.mul_zero, Q.zero_mul, Q.add_zero, Q.mul_one]
  rw [Q.mul_div_cancel two_ne_zero]
  have h12 : (2 : Q) * (1 / 2) = 1 := by decide +kernel
  have h14 : (2 : Q) * ((1 / 2 : Q) * (1 / 2)) = 1 / 2 := by decide +kernel
  calc 2 * pGrid M M * (1 - pGrid M M)
    _ = 2 * ((1 / 2 : Q) * (1 / 2)) - 2 * (pGrid M M * pGrid M M - (2 * (1 / 2)) * pGrid M M + (1 / 2) * (1 / 2)) := by
        rw [h12]; generalize pGrid M M = P; generalize (1 / 2 : Q) = H; rat_ring
    _ = 1 / 2 - 2 * (pGrid M M - 1 / 2) * (pGrid M M - 1 / 2) := by
        rw [h14]; generalize pGrid M M = P; generalize (1 / 2 : Q) = H; rat_ring

/-- **`DER-15032` Part 3b (Finite Chebyshev tail bound):**
From finite tuple counts over `allTuples (gridSites A B) N`, for all `A, B, N ≥ 2` and `eps > 0`,
`tailFrac A B N eps ≤ min(1, V_{A,B,N} / eps^2) ≤ 1 / (2 N eps^2)`. -/
theorem tailFrac_chebyshev_bound (A B N : Nat) (hA : 2 ≤ A) (hB : 2 ≤ B) (hN : 2 ≤ N)
    {eps : Q} (heps : 0 < eps) :
    tailFrac A B N eps ≤ qMin 1 (varGrid A B N / (eps * eps)) ∧
    tailFrac A B N eps ≤ 1 / (2 * natToQ N * (eps * eps)) := by
  let L := allTuples (gridSites A B) N
  let mu := pGrid A B
  have hD_pos : 0 < A * B := Nat.mul_pos (by omega) (by omega)
  have hDN_pos : 0 < (A * B) ^ N := Nat.pow_pos hD_pos
  have hDN_Qpos : (0 : Q) < natToQ ((A * B) ^ N) := natToQ_pos hDN_pos
  have hDN_ne : natToQ ((A * B) ^ N) ≠ 0 := Q.ne_of_gt hDN_Qpos
  have hL_len : L.length = (A * B) ^ N := by
    dsimp [L]; rw [allTuples_length, gridSites_length]
  have heps2_pos : 0 < eps * eps := Q.mul_pos heps heps
  -- Bound 1: `tailFrac ≤ 1`
  have hle1 : tailFrac A B N eps ≤ 1 := by
    unfold tailFrac
    rw [q_div_le_iff hDN_Qpos, Q.one_mul, ← hL_len]
    exact natToQ_le (List.length_filter_le _ _)
  -- Bound 2: Markov on `(tupleHatR N xs - mu)^2` over finite list `L`
  have hmarkov :
      natToQ ((L.filter fun xs => decide (eps ≤ qAbs (tupleHatR N xs - mu))).length) * (eps * eps) ≤
      listQSum (L.map fun xs => (tupleHatR N xs - mu) * (tupleHatR N xs - mu)) := by
    have hind : ∀ (M : List (List (Nat × Nat))),
        natToQ ((M.filter fun xs => decide (eps ≤ qAbs (tupleHatR N xs - mu))).length) * (eps * eps) ≤
        listQSum (M.map fun xs => (tupleHatR N xs - mu) * (tupleHatR N xs - mu)) := by
      intro M
      induction M with
      | nil =>
        simp only [List.filter_nil, List.length_nil, natToQ_zero, Q.zero_mul, List.map_nil, listQSum]
        exact q_le_refl 0
      | cons xs rest ih =>
        simp only [List.filter_cons, List.map_cons, listQSum]
        dec_cases hc : eps ≤ qAbs (tupleHatR N xs - mu)
        · rw [decide_eq_true hc, if_pos rfl, List.length_cons, natToQ_add, natToQ_one, Q.add_mul, Q.one_mul,
              Q.add_comm (natToQ _ * (eps * eps)) (eps * eps)]
          have hsq : eps * eps ≤ (tupleHatR N xs - mu) * (tupleHatR N xs - mu) := by
            rw [← qAbs_sq (tupleHatR N xs - mu)]
            have h1 := q_mul_le_mul_of_nonneg_left hc (q_le_of_lt heps)
            have h2 := q_mul_le_mul_of_nonneg_right hc (qAbs_nonneg (tupleHatR N xs - mu))
            exact q_le_trans h1 h2
          exact q_add_le_add hsq ih
        · rw [decide_eq_false hc, if_neg (by decide)]
          have h0 : 0 ≤ (tupleHatR N xs - mu) * (tupleHatR N xs - mu) := q_sq_nonneg _
          have hadd := q_add_le_add h0 ih
          rwa [Q.zero_add] at hadd
    exact hind L
  -- Identify `listQSum (L.map (R - mu)^2) / D^N = varGrid A B N`
  have hvar_sum :
      listQSum (L.map fun xs => (tupleHatR N xs - mu) * (tupleHatR N xs - mu)) =
      varGrid A B N * natToQ ((A * B) ^ N) := by
    have hpt : (L.map fun xs => (tupleHatR N xs - mu) * (tupleHatR N xs - mu)) =
        (L.map fun xs => (tupleHatR N xs * tupleHatR N xs + mu * mu) - (2 * mu) * tupleHatR N xs) := by
      apply List.map_congr_left
      intro xs _
      generalize tupleHatR N xs = R; rat_ring
    rw [hpt, listQSum_map_sub, listQSum_map_add, listQSum_map_const, hL_len, listQSum_map_mul_left]
    have hmean := meanR_eq_pGrid A B N (by omega) (by omega) hN
    have hmsq := meanSqR_eq_pGrid_sq_add_varGrid A B N (by omega) (by omega) hN
    have hs1 : listQSum (L.map (tupleHatR N)) = mu * natToQ ((A * B) ^ N) :=
      (Q.div_eq_iff hDN_ne).mp hmean
    have hs2 : listQSum (L.map fun xs => tupleHatR N xs * tupleHatR N xs) =
        (mu * mu + varGrid A B N) * natToQ ((A * B) ^ N) :=
      (Q.div_eq_iff hDN_ne).mp hmsq
    rw [hs1, hs2]
    generalize natToQ ((A * B) ^ N) = DN; generalize varGrid A B N = V; rat_ring
  rw [hvar_sum] at hmarkov
  have hle_var : tailFrac A B N eps ≤ varGrid A B N / (eps * eps) := by
    unfold tailFrac
    rw [q_le_div_iff heps2_pos, Q.div_def, Q.mul_assoc, Q.mul_comm (natToQ ((A * B) ^ N))⁻¹,
        ← Q.mul_assoc, ← Q.div_def, q_div_le_iff hDN_Qpos]
    exact hmarkov
  have hV_ub := varGrid_uniform_bounds A B N hA hB hN
  have hV_half : varGrid A B N ≤ 1 / (2 * natToQ N) := q_le_trans hV_ub.1 hV_ub.2
  have hle_half : tailFrac A B N eps ≤ 1 / (2 * natToQ N * (eps * eps)) := by
    have hstep := q_mul_le_mul_of_nonneg_right hV_half (q_le_of_lt (Q.inv_pos.mpr heps2_pos))
    have hdiv_eq : (1 / (2 * natToQ N)) * (eps * eps)⁻¹ = 1 / (2 * natToQ N * (eps * eps)) := by
      simp only [Q.div_def, Q.one_mul, Q.inv_mul_rev, Q.mul_comm]
    rw [← Q.div_def, hdiv_eq] at hstep
    exact q_le_trans hle_var hstep
  exact ⟨q_le_qMin_iff.mpr ⟨hle1, hle_var⟩, hle_half⟩

/-! ### `DER-15032` Part 4 — Tuple Pushforward Order Preservation vs Boosted-Grid Re-Sampling -/

/-- Distinct weakly null-coordinate-ordered event comparability in `(t, x)` coordinates
(`u = t - x`, `v = t + x`). -/
def eventWeakComparable (e1 e2 : Event) : Bool :=
  decide (e1 ≠ e2 ∧
    ((uCoord e1 ≤ uCoord e2 ∧ vCoord e1 ≤ vCoord e2) ∨
     (uCoord e2 ≤ uCoord e1 ∧ vCoord e2 ≤ vCoord e1)))

/-- Comparable unordered index pair count on an arbitrary list of events in `(t, x)` coordinates. -/
def eventTupleRelCount : List Event → Nat
  | [] => 0
  | e :: es => (es.filter (eventWeakComparable e)).length + eventTupleRelCount es

/-- Ordering fraction `\hat{R}_N` on a finite list of events in `(t, x)` coordinates. -/
def eventHatR (N : Nat) (es : List Event) : Q :=
  (2 : Q) * natToQ (eventTupleRelCount es) / (natToQ N * natToQ (N - 1))

private theorem boostEvent_inj {a b : Q} (hnorm : Normalized a b) {e1 e2 : Event}
    (h : boostEvent a b e1 = boostEvent a b e2) : e1 = e2 := by
  have hinv1 := boost_inverse hnorm e1.1 e1.2
  have hinv2 := boost_inverse hnorm e2.1 e2.2
  change boostEvent a (-b) (boostEvent a b e1) = e1 at hinv1
  change boostEvent a (-b) (boostEvent a b e2) = e2 at hinv2
  rw [← hinv1, ← hinv2, h]

private theorem boost_preserves_eventWeakComparable {a b : Q} (hnorm : Normalized a b)
    (hk : 0 < doppler a b) (e1 e2 : Event) :
    eventWeakComparable (boostEvent a b e1) (boostEvent a b e2) = eventWeakComparable e1 e2 := by
  have hinv_pos : 0 < (doppler a b)⁻¹ := Q.inv_pos.mpr hk
  have hu_iff : ∀ x y : Event,
      uCoord (boostEvent a b x) ≤ uCoord (boostEvent a b y) ↔ uCoord x ≤ uCoord y := by
    intro x y
    have hx := (iterBoost_lightcone hnorm x 1).1
    have hy := (iterBoost_lightcone hnorm y 1).1
    simp only [iterBoost, qPow_succ, qPow_zero, Q.mul_one] at hx hy
    rw [hx, hy]
    exact ⟨fun h => Q.le_of_mul_le_mul_left h hk, fun h => q_mul_le_mul_of_nonneg_left h (q_le_of_lt hk)⟩
  have hv_iff : ∀ x y : Event,
      vCoord (boostEvent a b x) ≤ vCoord (boostEvent a b y) ↔ vCoord x ≤ vCoord y := by
    intro x y
    have hx := (iterBoost_lightcone hnorm x 1).2
    have hy := (iterBoost_lightcone hnorm y 1).2
    simp only [iterBoost, qPow_succ, qPow_zero, Q.mul_one] at hx hy
    rw [hx, hy]
    exact ⟨fun h => Q.le_of_mul_le_mul_left h hinv_pos,
      fun h => q_mul_le_mul_of_nonneg_left h (q_le_of_lt hinv_pos)⟩
  have hne_iff : boostEvent a b e1 ≠ boostEvent a b e2 ↔ e1 ≠ e2 :=
    ⟨fun h heq => h (congrArg _ heq), fun h heq => h (boostEvent_inj hnorm heq)⟩
  unfold eventWeakComparable
  dec_cases h : e1 ≠ e2 ∧
      ((uCoord e1 ≤ uCoord e2 ∧ vCoord e1 ≤ vCoord e2) ∨
       (uCoord e2 ≤ uCoord e1 ∧ vCoord e2 ≤ vCoord e1))
  · have h' : boostEvent a b e1 ≠ boostEvent a b e2 ∧
        ((uCoord (boostEvent a b e1) ≤ uCoord (boostEvent a b e2) ∧
          vCoord (boostEvent a b e1) ≤ vCoord (boostEvent a b e2)) ∨
         (uCoord (boostEvent a b e2) ≤ uCoord (boostEvent a b e1) ∧
          vCoord (boostEvent a b e2) ≤ vCoord (boostEvent a b e1))) := by
      refine ⟨hne_iff.mpr h.1, ?_⟩
      rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(hu_iff e1 e2).mpr h1, (hv_iff e1 e2).mpr h2⟩
      · exact Or.inr ⟨(hu_iff e2 e1).mpr h1, (hv_iff e2 e1).mpr h2⟩
    rw [decide_eq_true h, decide_eq_true h']
  · have h' : ¬ (boostEvent a b e1 ≠ boostEvent a b e2 ∧
        ((uCoord (boostEvent a b e1) ≤ uCoord (boostEvent a b e2) ∧
          vCoord (boostEvent a b e1) ≤ vCoord (boostEvent a b e2)) ∨
         (uCoord (boostEvent a b e2) ≤ uCoord (boostEvent a b e1) ∧
          vCoord (boostEvent a b e2) ≤ vCoord (boostEvent a b e1)))) := by
      rintro ⟨hne, hord⟩
      apply h
      refine ⟨hne_iff.mp hne, ?_⟩
      rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(hu_iff e1 e2).mp h1, (hv_iff e1 e2).mp h2⟩
      · exact Or.inr ⟨(hu_iff e2 e1).mp h1, (hv_iff e2 e1).mp h2⟩
    rw [decide_eq_false h, decide_eq_false h']

/-- **`DER-15032` Part 4a (Tuple pushforward order preservation, explicit `(t, x)` coordinates):**
Pushing forward any sampled event tuple `es : List Event` by any normalized orthochronous boost
`(a, b)` (`0 < doppler a b`) preserves `eventTupleRelCount` and `eventHatR` identically tuple by tuple. -/
theorem boost_pushforward_preserves_tuple_hatR {a b : Q} (hnorm : Normalized a b)
    (hk : 0 < doppler a b) (N : Nat) (es : List Event) :
    eventTupleRelCount (es.map (boostEvent a b)) = eventTupleRelCount es ∧
    eventHatR N (es.map (boostEvent a b)) = eventHatR N es := by
  have hcnt : ∀ xs : List Event,
      eventTupleRelCount (xs.map (boostEvent a b)) = eventTupleRelCount xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons e rest ih =>
      simp only [List.map_cons, eventTupleRelCount, ih]
      congr 1
      rw [List.filter_map, List.length_map]
      congr 1
      apply List.filter_congr
      intro y _
      exact boost_preserves_eventWeakComparable hnorm hk e y
  have hc := hcnt es
  exact ⟨hc, by unfold eventHatR; rw [hc]⟩

/-- Boosted re-sampling grid dimensions `A = max(1, ⌊k M⌋₊)`, `B = max(1, ⌊M / k⌋₊)`. -/
def boostedA (M : Nat) (k : Q) : Nat := max 1 (qFloorNat (k * natToQ M))
def boostedB (M : Nat) (k : Q) : Nat := max 1 (qFloorNat (natToQ M / k))

/-- Deterministic full-grid ordering fraction on the `A × B` causal grid (`A * B ≥ 2`):
`r_{A,B} = K_1 / (A B (A B - 1)) = ((A + 1)(B + 1) - 4) / (2 (A B - 1))`. -/
def rectGridOrderFrac (A B : Nat) : Q :=
  natToQ ((gridSites A B).map (siteDeg (gridSites A B))).sum /
    (natToQ (A * B) * natToQ (A * B - 1))

/-- **`DER-15032` Part 4b (Boosted-grid re-sampling, `B = 2` comparison, `MyrheimMeyer` link, and `B = 1` collapse):**
1. On square grids `A = B = M ≥ 2`, `rectGridOrderFrac M M` agrees with `MyrheimMeyer.diamond_ordering_fraction`:
   `rectGridOrderFrac M M = (M + 3) / (2 * (M + 1))`.
2. At `B = 2` (`A ≥ 2`), i.i.d. `pGrid A 2 = 3/4 - 1 / (4 A)` vs deterministic full-grid
   `rectGridOrderFrac A 2 = 3/4 + 1 / (4 (2 A - 1))`.
3. For any `M ≥ 2` and `k ≥ M`, `boostedB M k = 1` (grid collapse along `v`), and at `B = 1`
   (`A ≥ 2`), `pGrid A 1 = 1 - 1 / A` while `rectGridOrderFrac A 1 = 1`. -/
theorem boosted_grid_resampling_and_collapse :
    (∀ M : Nat, 2 ≤ M →
      rectGridOrderFrac M M = natToQ (M + 3) / (2 * natToQ (M + 1)) ∧
      rectGridOrderFrac M M = natToQ (diamondStrictCount M) / natToQ (diamondTotalPairs M)) ∧
    (∀ A : Nat, 2 ≤ A →
      pGrid A 2 = 3 / 4 - 1 / (4 * natToQ A) ∧
      rectGridOrderFrac A 2 = 3 / 4 + 1 / (4 * (2 * natToQ A - 1))) ∧
    (∀ (M : Nat) (k : Q), 2 ≤ M → natToQ M ≤ k → boostedB M k = 1) ∧
    (∀ A : Nat, 2 ≤ A →
      pGrid A 1 = 1 - 1 / natToQ A ∧
      rectGridOrderFrac A 1 = 1) := by
  have hrect_closed : ∀ A B : Nat, 1 ≤ A → 1 ≤ B → 2 ≤ A * B →
      rectGridOrderFrac A B = (natToQ (A + 1) * natToQ (B + 1) - 4) / (2 * natToQ (A * B - 1)) := by
    intro A B hA hB hAB
    unfold rectGridOrderFrac
    have hK1 := grid_K1_closed A B hA hB
    have hge4 : 4 ≤ (A + 1) * (B + 1) :=
      Nat.mul_le_mul (show 2 ≤ A + 1 by omega) (show 2 ≤ B + 1 by omega)
    have hAB_ne : natToQ (A * B) ≠ 0 := natToQ_ne_zero (by omega)
    have hAB1_ne : natToQ (A * B - 1) ≠ 0 := natToQ_ne_zero (by omega)
    have hden1 : natToQ (A * B) * natToQ (A * B - 1) ≠ 0 := Q.mul_ne_zero hAB_ne hAB1_ne
    have hden2 : 2 * natToQ (A * B - 1) ≠ 0 := Q.mul_ne_zero two_ne_zero hAB1_ne
    rw [Q.div_eq_iff hden1]
    apply q_mul_cancel_left two_ne_zero
    have h2K1 : (2 : Q) * natToQ ((gridSites A B).map (siteDeg (gridSites A B))).sum =
        natToQ (A * B) * (natToQ (A + 1) * natToQ (B + 1) - 4) := by
      have c2 : (2 : Q) = natToQ 2 := rfl
      have c4 : (4 : Q) = natToQ 4 := rfl
      rw [c2, ← natToQ_mul, hK1, natToQ_mul, natToQ_sub hge4, natToQ_mul (A + 1) (B + 1), c4]
    rw [h2K1]
    calc natToQ (A * B) * (natToQ (A + 1) * natToQ (B + 1) - 4)
      _ = ((natToQ (A + 1) * natToQ (B + 1) - 4) / (2 * natToQ (A * B - 1)) * (2 * natToQ (A * B - 1))) *
            natToQ (A * B) := by
          rw [Q.div_mul_cancel hden2, Q.mul_comm]
      _ = 2 * ((natToQ (A + 1) * natToQ (B + 1) - 4) / (2 * natToQ (A * B - 1)) *
            (natToQ (A * B) * natToQ (A * B - 1))) := by
          generalize (natToQ (A + 1) * natToQ (B + 1) - 4) / (2 * natToQ (A * B - 1)) = R
          generalize natToQ (A * B) = D; generalize natToQ (A * B - 1) = D1; rat_ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M hM
    have hMM : 2 ≤ M * M := by
      have := Nat.mul_le_mul hM hM; omega
    have h1 := hrect_closed M M (by omega) (by omega) hMM
    have hclosed : rectGridOrderFrac M M = natToQ (M + 3) / (2 * natToQ (M + 1)) := by
      rw [h1]
      have hden1 : 2 * natToQ (M * M - 1) ≠ 0 := Q.mul_ne_zero two_ne_zero (natToQ_ne_zero (by omega))
      have hden2 : 2 * natToQ (M + 1) ≠ 0 := Q.mul_ne_zero two_ne_zero (natToQ_ne_zero (by omega))
      rw [Q.div_eq_iff hden1]
      have hMM1 : natToQ (M * M - 1) = (natToQ M - 1) * (natToQ M + 1) := by
        rw [natToQ_sub (by omega), natToQ_mul, natToQ_one]
        generalize natToQ M = QM; rat_ring
      have hM1 : natToQ (M + 1) = natToQ M + 1 := by rw [natToQ_add, natToQ_one]
      have hM3 : natToQ (M + 3) = natToQ M + 3 := by rw [natToQ_add]; rfl
      rw [hMM1]
      calc natToQ (M + 1) * natToQ (M + 1) - 4
        _ = (natToQ M - 1) * natToQ (M + 3) := by
            have c3 : (3 : Q) = 1 + 2 := by decide +kernel
            have c14 : (1 : Q) + -4 = -3 := by decide +kernel
            have c3m : (-3 : Q) = -1 + (-1 + -1) := by decide +kernel
            rw [hM1, hM3]
            generalize natToQ M = QM
            calc (QM + 1) * (QM + 1) - 4 = QM * QM + 2 * QM + (1 + -4) := by rat_ring
              _ = QM * QM + 2 * QM + -3 := by rw [c14]
              _ = (QM - 1) * (QM + (1 + 2)) := by
                  rw [c3m]; rat_ring
              _ = (QM - 1) * (QM + 3) := by rw [← c3]
        _ = (natToQ (M + 3) / (2 * natToQ (M + 1)) * (2 * natToQ (M + 1))) * (natToQ M - 1) := by
            rw [Q.div_mul_cancel hden2, Q.mul_comm]
        _ = natToQ (M + 3) / (2 * natToQ (M + 1)) * (2 * ((natToQ M - 1) * (natToQ M + 1))) := by
            rw [hM1]
            generalize natToQ (M + 3) / (2 * (natToQ M + 1)) = R
            generalize natToQ M = QM; rat_ring
    exact ⟨hclosed, by rw [hclosed, ← diamond_ordering_fraction M hM]⟩
  · intro A hA
    have hA_ne : natToQ A ≠ 0 := natToQ_ne_zero (by omega)
    have h4A_ne : 4 * natToQ A ≠ 0 := Q.mul_ne_zero (by decide) hA_ne
    have h2A1_pos : 0 < 2 * A - 1 := by omega
    have h2A1_Q : natToQ (2 * A - 1) = 2 * natToQ A - 1 := by
      rw [natToQ_sub (by omega), natToQ_mul, natToQ_two, natToQ_one]
    have h2A1_ne : 2 * natToQ A - 1 ≠ 0 := by
      rw [← h2A1_Q]; exact natToQ_ne_zero h2A1_pos
    have h42A1_ne : 4 * (2 * natToQ A - 1) ≠ 0 := Q.mul_ne_zero (by decide) h2A1_ne
    have c4_22 : (4 : Q) = 2 * 2 := by decide +kernel
    constructor
    · unfold pGrid
      have c2 : natToQ 2 = 2 := rfl
      have c3 : natToQ 3 = 3 := rfl
      rw [show 2 + 1 = 3 from rfl, c2, c3, natToQ_add, natToQ_one]
      have hden : (2 : Q) * natToQ A * 2 = 4 * natToQ A := by
        rw [c4_22]; generalize natToQ A = QA; rat_ring
      rw [hden, Q.div_eq_iff h4A_ne, Q.sub_mul, Q.div_mul_cancel h4A_ne]
      have h34 : (3 / 4 : Q) * (4 * natToQ A) = 3 * natToQ A := by
        have c : (3 / 4 : Q) * 4 = 3 := by decide +kernel
        calc (3 / 4 : Q) * (4 * natToQ A) = ((3 / 4 : Q) * 4) * natToQ A := (Q.mul_assoc _ _ _).symm
          _ = 3 * natToQ A := by rw [c]
      rw [h34]
      have c34 : (3 : Q) + -4 = -1 := by decide +kernel
      generalize natToQ A = QA
      calc (QA + 1) * 3 - 4 = QA * 3 + (3 + -4) := by rat_ring
        _ = QA * 3 + -1 := by rw [c34]
        _ = 3 * QA - 1 := by rat_ring
    · rw [hrect_closed A 2 (by omega) (by omega) (by omega)]
      have hA2 : A * 2 - 1 = 2 * A - 1 := by omega
      rw [hA2, h2A1_Q, show 2 + 1 = 3 from rfl]
      have c3 : natToQ 3 = 3 := rfl
      rw [c3, natToQ_add, natToQ_one, Q.div_eq_iff (Q.mul_ne_zero two_ne_zero h2A1_ne)]
      apply q_mul_cancel_left two_ne_zero
      have c6 : (6 : Q) = 2 * 3 := by decide +kernel
      have c234 : (2 : Q) * (3 + -4) = -2 := by decide +kernel
      have hl : (2 : Q) * ((natToQ A + 1) * 3 - 4) = 6 * natToQ A - 2 := by
        rw [c6]
        generalize natToQ A = QA
        calc 2 * ((QA + 1) * 3 - 4) = (2 * 3) * QA + 2 * (3 + -4) := by rat_ring
          _ = (2 * 3) * QA + -2 := by rw [c234]
          _ = (2 * 3) * QA - 2 := by rat_ring
      rw [hl, Q.add_mul, Q.mul_add]
      have hr1 : (2 : Q) * ((3 / 4 : Q) * (2 * (2 * natToQ A - 1))) = 3 * (2 * natToQ A - 1) := by
        have c : (2 : Q) * ((3 / 4 : Q) * 2) = 3 := by decide +kernel
        calc (2 : Q) * ((3 / 4 : Q) * (2 * (2 * natToQ A - 1)))
          _ = (2 * ((3 / 4 : Q) * 2)) * (2 * natToQ A - 1) := by
              generalize (3 / 4 : Q) = Q34; generalize 2 * natToQ A - 1 = X; rat_ring
          _ = 3 * (2 * natToQ A - 1) := by rw [c]
      have hr2 : (2 : Q) * (1 / (4 * (2 * natToQ A - 1)) * (2 * (2 * natToQ A - 1))) = 1 := by
        calc (2 : Q) * (1 / (4 * (2 * natToQ A - 1)) * (2 * (2 * natToQ A - 1)))
          _ = 1 / (4 * (2 * natToQ A - 1)) * (4 * (2 * natToQ A - 1)) := by
              generalize 1 / (4 * (2 * natToQ A - 1)) = I; generalize 2 * natToQ A - 1 = X
              rw [c4_22]; rat_ring
          _ = 1 := Q.div_mul_cancel h42A1_ne
      rw [hr1, hr2, c6]
      have c31 : (-3 : Q) + 1 = -2 := by decide +kernel
      generalize natToQ A = QA
      calc 2 * 3 * QA - 2 = 2 * 3 * QA + (-3 + 1) := by rw [c31]; rat_ring
        _ = 3 * (2 * QA - 1) + 1 := by rat_ring
  · intro M k hM hk
    unfold boostedB
    have hM_pos : (0 : Q) < natToQ M := natToQ_pos (by omega)
    have hk_pos : (0 : Q) < k := q_lt_of_lt_of_le hM_pos hk
    have h0 : (0 : Q) ≤ natToQ M / k := q_div_nonneg (q_le_of_lt hM_pos) hk_pos
    have h1 : natToQ M / k ≤ 1 := (q_div_le_iff hk_pos).mpr (by rw [Q.one_mul]; exact hk)
    have hfl : qFloorNat (natToQ M / k) ≤ 1 := qFloorNat_le_one h0 h1
    omega
  · intro A hA
    have hA_ne : natToQ A ≠ 0 := natToQ_ne_zero (by omega)
    have h2A_ne : 2 * natToQ A ≠ 0 := Q.mul_ne_zero two_ne_zero hA_ne
    have c114 : (1 : Q) + (1 + -4) = -2 := by decide +kernel
    have c11 : (-1 : Q) + -1 = -2 := by decide +kernel
    constructor
    · unfold pGrid
      have c1 : natToQ 1 = 1 := rfl
      have c2 : natToQ 2 = 2 := rfl
      rw [show 1 + 1 = 2 from rfl, c1, c2, natToQ_add, natToQ_one, Q.mul_one, Q.div_eq_iff h2A_ne,
          Q.sub_mul, Q.one_mul]
      have hdiv : 1 / natToQ A * (2 * natToQ A) = 2 := by
        calc 1 / natToQ A * (2 * natToQ A) = 2 * (1 / natToQ A * natToQ A) := by
              generalize 1 / natToQ A = I; generalize natToQ A = QA; rat_ring
          _ = 2 := by rw [Q.div_mul_cancel hA_ne, Q.mul_one]
      rw [hdiv]
      generalize natToQ A = QA
      calc (QA + 1) * 2 - 4 = 2 * QA + (1 + (1 + -4)) := by rat_ring
        _ = 2 * QA + -2 := by rw [c114]
        _ = 2 * QA - 2 := by rat_ring
    · rw [hrect_closed A 1 (by omega) (by omega) (by omega), Nat.mul_one]
      have hA1_ne : natToQ (A - 1) ≠ 0 := natToQ_ne_zero (by omega)
      have c2 : natToQ 2 = 2 := rfl
      rw [show 1 + 1 = 2 from rfl, c2, natToQ_add, natToQ_one,
          Q.div_eq_iff (Q.mul_ne_zero two_ne_zero hA1_ne), Q.one_mul,
          natToQ_sub (by omega : 1 ≤ A), natToQ_one]
      generalize natToQ A = QA
      calc (QA + 1) * 2 - 4 = 2 * QA + (1 + (1 + -4)) := by rat_ring
        _ = 2 * QA + -2 := by rw [c114]
        _ = 2 * QA + (-1 + -1) := by rw [← c11]
        _ = 2 * (QA - 1) := by rat_ring

/-! ## 4. `DER-15033` — Exact Finite Positive: Random 2D Order on Uniform `S_N × S_N`

**Explicit Continuum-Reading Separation:**
The theorems in this section are purely finite combinatorial identities over the finite carrier
`S_N × S_N` of size `(N!)^2` with equal weights `(N!)^(-2)` (zero floats, zero continuous measures).
Identifying uniform sprinkling in a continuous null-aligned causal diamond with two independent
uniform permutations `(σ, τ) ∈ S_N × S_N` requires a continuous product measure (zero tie
probability) and is therefore registered as a **stated physical reading on its declared terms**,
distinct from the finite counting theorems established below.
-/

/-- Constructive factorial on `Nat` (pure Lean core). -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

/-- Bijections (permutations) on `Fin N` in Lean 4.33.0 core. -/
structure Perm (N : Nat) where
  toFun : Fin N → Fin N
  invFun : Fin N → Fin N
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

namespace Perm

theorem ext {N : Nat} {p q : Perm N} (h : ∀ x, p.toFun x = q.toFun x) : p = q := by
  cases p with | mk tf1 if1 li1 ri1 =>
  cases q with | mk tf2 if2 li2 ri2 =>
  have htf : tf1 = tf2 := funext h
  subst htf
  have hif : if1 = if2 := by
    funext y
    have := congrArg if1 (ri2 y)
    rw [li1] at this
    exact this.symm
  subst hif
  rfl

theorem inj {N : Nat} (p : Perm N) {x y : Fin N} (h : p.toFun x = p.toFun y) : x = y := by
  have := congrArg p.invFun h
  rwa [p.left_inv, p.left_inv] at this

instance (N : Nat) : DecidableEq (Perm N) := fun p q =>
  if h : (List.finRange N).all (fun x => decide (p.toFun x = q.toFun x)) = true then
    isTrue (ext fun x => of_decide_eq_true (List.all_eq_true.mp h x (List.mem_finRange x)))
  else
    isFalse fun heq => by
      apply h
      rw [List.all_eq_true]
      intro x _
      rw [heq]; exact decide_eq_true rfl

def id (N : Nat) : Perm N where
  toFun := fun x => x
  invFun := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def comp {N : Nat} (p q : Perm N) : Perm N where
  toFun := fun x => p.toFun (q.toFun x)
  invFun := fun y => q.invFun (p.invFun y)
  left_inv := fun x => by rw [p.left_inv, q.left_inv]
  right_inv := fun y => by rw [q.right_inv, p.right_inv]

def symm {N : Nat} (p : Perm N) : Perm N where
  toFun := p.invFun
  invFun := p.toFun
  left_inv := p.right_inv
  right_inv := p.left_inv

theorem comp_assoc {N : Nat} (p q r : Perm N) : (p.comp q).comp r = p.comp (q.comp r) :=
  ext fun _ => rfl

theorem comp_id {N : Nat} (p : Perm N) : p.comp (id N) = p := ext fun _ => rfl
theorem id_comp {N : Nat} (p : Perm N) : (id N).comp p = p := ext fun _ => rfl
theorem comp_symm {N : Nat} (p : Perm N) : p.comp p.symm = id N := ext fun x => p.right_inv x
theorem symm_comp {N : Nat} (p : Perm N) : p.symm.comp p = id N := ext fun x => p.left_inv x

/-- Transposition swapping `a` and `b` on `Fin N` (involution). -/
def swapFun {N : Nat} (a b x : Fin N) : Fin N :=
  if x = a then b else if x = b then a else x

private theorem swapFun_invol {N : Nat} (a b x : Fin N) :
    swapFun a b (swapFun a b x) = x := by
  unfold swapFun
  dec_cases hxa : x = a
  · rw [if_pos hxa]
    dec_cases hba : b = a
    · rw [if_pos hba, hba, hxa]
    · rw [if_neg hba, if_pos rfl, hxa]
  · rw [if_neg hxa]
    dec_cases hxb : x = b
    · rw [if_pos hxb, if_pos rfl, hxb]
    · rw [if_neg hxb, if_neg hxa, if_neg hxb]

def swapFin {N : Nat} (a b : Fin N) : Perm N where
  toFun := swapFun a b
  invFun := swapFun a b
  left_inv := swapFun_invol a b
  right_inv := swapFun_invol a b

theorem swapFin_left {N : Nat} (a b : Fin N) : (swapFin a b).toFun a = b := by
  simp [swapFin, swapFun]

theorem swapFin_right {N : Nat} (a b : Fin N) : (swapFin a b).toFun b = a := by
  unfold swapFin swapFun
  dsimp only
  dec_cases hba : b = a
  · rw [if_pos hba, hba]
  · rw [if_neg hba, if_pos rfl]

theorem swapFin_other {N : Nat} {a b x : Fin N} (ha : x ≠ a) (hb : x ≠ b) :
    (swapFin a b).toFun x = x := by
  simp [swapFin, swapFun, ha, hb]

theorem swapFin_self_comp {N : Nat} (a b : Fin N) :
    (swapFin a b).comp (swapFin a b) = id N :=
  ext (swapFun_invol a b)

/-- Lift a permutation on `Fin N` to `Fin (N + 1)` fixing `Fin.last N`. -/
def liftPerm {N : Nat} (q : Perm N) : Perm (N + 1) where
  toFun := fun x =>
    if h : x.val < N then ⟨(q.toFun ⟨x.val, h⟩).val, Nat.lt_succ_of_lt (q.toFun ⟨x.val, h⟩).isLt⟩
    else Fin.last N
  invFun := fun y =>
    if h : y.val < N then ⟨(q.invFun ⟨y.val, h⟩).val, Nat.lt_succ_of_lt (q.invFun ⟨y.val, h⟩).isLt⟩
    else Fin.last N
  left_inv := fun x => by
    dec_cases h : x.val < N
    · rw [dif_pos h, dif_pos (q.toFun ⟨x.val, h⟩).isLt]
      apply Fin.ext
      have := congrArg Fin.val (q.left_inv ⟨x.val, h⟩)
      exact this
    · rw [dif_neg h]
      have hnot : ¬ ((Fin.last N).val < N) := by simp [Fin.last]
      rw [dif_neg hnot]
      apply Fin.ext; simp [Fin.last]; omega
  right_inv := fun y => by
    dec_cases h : y.val < N
    · rw [dif_pos h, dif_pos (q.invFun ⟨y.val, h⟩).isLt]
      apply Fin.ext
      have := congrArg Fin.val (q.right_inv ⟨y.val, h⟩)
      exact this
    · rw [dif_neg h]
      have hnot : ¬ ((Fin.last N).val < N) := by simp [Fin.last]
      rw [dif_neg hnot]
      apply Fin.ext; simp [Fin.last]; omega

theorem liftPerm_last {N : Nat} (q : Perm N) : (liftPerm q).toFun (Fin.last N) = Fin.last N := by
  have hnot : ¬ (N < N) := Nat.lt_irrefl N
  simp [liftPerm, Fin.last, hnot]

theorem liftPerm_inj {N : Nat} {q1 q2 : Perm N} (h : liftPerm q1 = liftPerm q2) : q1 = q2 := by
  apply ext
  intro x
  have hx := congrArg (fun p : Perm (N + 1) => (p.toFun ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val) h
  dsimp [liftPerm] at hx
  rw [dif_pos x.isLt, dif_pos x.isLt] at hx
  exact Fin.ext hx

/-- Unique factorization step `consPerm k q = swapFin (Fin.last N) k ∘ liftPerm q`. -/
def consPerm {N : Nat} (k : Fin (N + 1)) (q : Perm N) : Perm (N + 1) :=
  (swapFin (Fin.last N) k).comp (liftPerm q)

theorem consPerm_last {N : Nat} (k : Fin (N + 1)) (q : Perm N) :
    (consPerm k q).toFun (Fin.last N) = k := by
  dsimp [consPerm, comp]
  rw [liftPerm_last, swapFin_left]

theorem consPerm_inj {N : Nat} {k1 k2 : Fin (N + 1)} {q1 q2 : Perm N}
    (h : consPerm k1 q1 = consPerm k2 q2) : k1 = k2 ∧ q1 = q2 := by
  have hk : k1 = k2 := by
    have := congrArg (fun p : Perm (N + 1) => p.toFun (Fin.last N)) h
    rwa [consPerm_last, consPerm_last] at this
  subst hk
  have hlift : liftPerm q1 = liftPerm q2 := by
    have h1 := congrArg ((swapFin (Fin.last N) k1).comp ·) h
    dsimp [consPerm] at h1
    rw [← comp_assoc, ← comp_assoc, swapFin_self_comp, id_comp, id_comp] at h1
    exact h1
  exact ⟨rfl, liftPerm_inj hlift⟩

/-- Complete duplicate-free enumeration of `S_N` (`length = fact N`). -/
def allPerms : (N : Nat) → List (Perm N)
  | 0 => [Perm.id 0]
  | N + 1 => (List.finRange (N + 1)).flatMap fun k => (allPerms N).map fun q => consPerm k q

theorem allPerms_length : ∀ N : Nat, (allPerms N).length = fact N
  | 0 => rfl
  | N + 1 => by
    unfold allPerms fact
    rw [List.length_flatMap]
    have hm : ((List.finRange (N + 1)).map fun k =>
          ((allPerms N).map fun q => consPerm k q).length) =
        (List.finRange (N + 1)).map fun _ => fact N := by
      apply List.map_congr_left
      intro k _
      rw [List.length_map, allPerms_length N]
    rw [hm, listNatSum_map_const, List.length_finRange]

theorem mem_allPerms : ∀ {N : Nat} (p : Perm N), p ∈ allPerms N
  | 0, p => by
    have heq : p = Perm.id 0 := ext fun x => Fin.elim0 x
    rw [heq]; exact List.mem_cons_self
  | N + 1, p => by
    let k : Fin (N + 1) := p.toFun (Fin.last N)
    let r : Perm (N + 1) := (swapFin (Fin.last N) k).comp p
    have hr_last : r.toFun (Fin.last N) = Fin.last N := by
      dsimp [r, comp, k]; exact swapFin_right (Fin.last N) (p.toFun (Fin.last N))
    have hr_inv_last : r.invFun (Fin.last N) = Fin.last N := by
      have h1 := congrArg r.invFun hr_last
      rw [r.left_inv] at h1
      exact h1.symm
    have hr_lt : ∀ x : Fin N, (r.toFun ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val < N := by
      intro x
      have hne : r.toFun ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ≠ Fin.last N := by
        intro heq
        rw [← hr_last] at heq
        have hx := r.inj heq
        have hval := congrArg Fin.val hx
        simp [Fin.last] at hval
        omega
      have hlt := (r.toFun ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).isLt
      have hval_ne : (r.toFun ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val ≠ N := by
        intro hv; exact hne (Fin.ext hv)
      omega
    have hr_inv_lt : ∀ y : Fin N, (r.invFun ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩).val < N := by
      intro y
      have hne : r.invFun ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ ≠ Fin.last N := by
        intro heq
        rw [← hr_inv_last] at heq
        have hy := congrArg r.toFun heq
        rw [r.right_inv, r.right_inv] at hy
        have hval := congrArg Fin.val hy
        simp [Fin.last] at hval
        omega
      have hlt := (r.invFun ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩).isLt
      have hval_ne : (r.invFun ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩).val ≠ N := by
        intro hv; exact hne (Fin.ext hv)
      omega
    let q : Perm N := {
      toFun := fun x => ⟨(r.toFun ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val, hr_lt x⟩
      invFun := fun y => ⟨(r.invFun ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩).val, hr_inv_lt y⟩
      left_inv := fun x => by
        apply Fin.ext
        have := congrArg Fin.val (r.left_inv ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩)
        exact this
      right_inv := fun y => by
        apply Fin.ext
        have := congrArg Fin.val (r.right_inv ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩)
        exact this
    }
    have hlift : liftPerm q = r := by
      apply ext
      intro x
      dsimp [liftPerm, q]
      dec_cases hx : x.val < N
      · rw [if_pos hx]
      · rw [if_neg hx]
        have hxlast : x = Fin.last N := Fin.ext (by simp [Fin.last]; omega)
        rw [hxlast, hr_last]
    have hp : p = consPerm k q := by
      dsimp [consPerm]
      rw [hlift]
      dsimp [r]
      rw [← comp_assoc, swapFin_self_comp, id_comp]
    rw [hp]
    unfold allPerms
    exact List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_map.mpr ⟨q, mem_allPerms q, rfl⟩⟩

private theorem nodup_flatMap_of_inj {α β γ : Type} (la : List α) (lb : List β) (f : α → β → γ)
    (ha : la.Nodup) (hb : lb.Nodup)
    (hinj : ∀ a1 a2 b1 b2, f a1 b1 = f a2 b2 → a1 = a2 ∧ b1 = b2) :
    (la.flatMap fun a => lb.map fun b => f a b).Nodup := by
  induction la with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    have hcons := List.nodup_cons.mp ha
    rw [List.flatMap_cons]
    refine List.pairwise_append.mpr ⟨?_, ih hcons.2, ?_⟩
    · exact nodup_map_of_inj hb (fun b1 _ b2 _ heq => (hinj a a b1 b2 heq).2)
    · intro x hx y hy heq
      obtain ⟨b1, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨a2, ha2, hmy⟩ := List.mem_flatMap.mp hy
      obtain ⟨b2, _, rfl⟩ := List.mem_map.mp hmy
      have haeq := (hinj a a2 b1 b2 heq).1
      exact hcons.1 (haeq ▸ ha2)

theorem nodup_allPerms : ∀ N : Nat, (allPerms N).Nodup
  | 0 => List.pairwise_singleton _ _
  | N + 1 =>
    nodup_flatMap_of_inj (List.finRange (N + 1)) (allPerms N) consPerm
      (List.nodup_finRange (N + 1)) (nodup_allPerms N)
      (fun _ _ _ _ h => consPerm_inj h)

end Perm

/-- Complete duplicate-free enumeration of `S_N × S_N` (`length = (fact N)^2`). -/
def allPermPairs (N : Nat) : List (Perm N × Perm N) :=
  (Perm.allPerms N).flatMap fun σ => (Perm.allPerms N).map fun τ => (σ, τ)

theorem allPermPairs_length (N : Nat) : (allPermPairs N).length = fact N * fact N := by
  unfold allPermPairs
  rw [List.length_flatMap]
  have hm : ((Perm.allPerms N).map fun σ => ((Perm.allPerms N).map fun τ => (σ, τ)).length) =
      (Perm.allPerms N).map fun _ => fact N := by
    apply List.map_congr_left
    intro _ _
    rw [List.length_map, Perm.allPerms_length]
  rw [hm, listNatSum_map_const, Perm.allPerms_length]

theorem mem_allPermPairs {N : Nat} (p : Perm N × Perm N) : p ∈ allPermPairs N :=
  List.mem_flatMap.mpr ⟨p.1, Perm.mem_allPerms p.1, List.mem_map.mpr ⟨p.2, Perm.mem_allPerms p.2, rfl⟩⟩

theorem nodup_allPermPairs (N : Nat) : (allPermPairs N).Nodup :=
  Perm.nodup_flatMap_of_inj (Perm.allPerms N) (Perm.allPerms N) Prod.mk
    (Perm.nodup_allPerms N) (Perm.nodup_allPerms N)
    (fun _ _ _ _ h => Prod.mk.inj h)

/-! ### `DER-15033` Part 1 — Order-Preserving Boost Invariance on Rank Pairs -/

/-- Null-coordinate rank of point `i` among `pts : Fin N → Event` (in `(t, x)` coordinates):
number of points with strictly smaller `u = t - x` (resp. `v = t + x`). -/
def rankU {N : Nat} (pts : Fin N → Event) (i : Fin N) : Nat :=
  ((List.finRange N).filter fun j => decide (uCoord (pts j) < uCoord (pts i))).length

def rankV {N : Nat} (pts : Fin N → Event) (i : Fin N) : Nat :=
  ((List.finRange N).filter fun j => decide (vCoord (pts j) < vCoord (pts i))).length

/-- Null-coordinate rank on explicit `(u, v) : Q × Q` tuples. -/
def nullRankFirst {N : Nat} (pts : Fin N → Q × Q) (i : Fin N) : Nat :=
  ((List.finRange N).filter fun j => decide ((pts j).1 < (pts i).1)).length

def nullRankSecond {N : Nat} (pts : Fin N → Q × Q) (i : Fin N) : Nat :=
  ((List.finRange N).filter fun j => decide ((pts j).2 < (pts i).2)).length

/-- **`DER-15033` Part 1a (Boost invariance on rank pairs, explicit `(t, x)` coordinates):**
Any normalized orthochronous boost `(a, b)` (`0 < doppler a b`) leaves `(rankU, rankV)`
identically unchanged on every point configuration `pts : Fin N → Event`. -/
theorem boost_preserves_rank_pairs {N : Nat} {a b : Q} (hnorm : Normalized a b)
    (hk : 0 < doppler a b) (pts : Fin N → Event) :
    rankU (fun i => boostEvent a b (pts i)) = rankU pts ∧
    rankV (fun i => boostEvent a b (pts i)) = rankV pts := by
  have hinv_pos : 0 < (doppler a b)⁻¹ := Q.inv_pos.mpr hk
  constructor
  · funext i
    unfold rankU
    congr 1
    apply List.filter_congr
    intro j _
    have hj := (iterBoost_lightcone hnorm (pts j) 1).1
    have hi := (iterBoost_lightcone hnorm (pts i) 1).1
    simp only [iterBoost, qPow_succ, qPow_zero, Q.mul_one] at hj hi
    rw [hj, hi]
    dec_cases hlt : uCoord (pts j) < uCoord (pts i)
    · rw [decide_eq_true hlt, decide_eq_true (q_mul_lt_mul_of_pos_left hlt hk)]
    · have hnot : ¬ (doppler a b * uCoord (pts j) < doppler a b * uCoord (pts i)) :=
        fun hm => hlt (q_lt_of_mul_lt_mul_left hm hk)
      rw [decide_eq_false hlt, decide_eq_false hnot]
  · funext i
    unfold rankV
    congr 1
    apply List.filter_congr
    intro j _
    have hj := (iterBoost_lightcone hnorm (pts j) 1).2
    have hi := (iterBoost_lightcone hnorm (pts i) 1).2
    simp only [iterBoost, qPow_succ, qPow_zero, Q.mul_one] at hj hi
    rw [hj, hi]
    dec_cases hlt : vCoord (pts j) < vCoord (pts i)
    · rw [decide_eq_true hlt, decide_eq_true (q_mul_lt_mul_of_pos_left hlt hinv_pos)]
    · have hnot : ¬ ((doppler a b)⁻¹ * vCoord (pts j) < (doppler a b)⁻¹ * vCoord (pts i)) :=
        fun hm => hlt (q_lt_of_mul_lt_mul_left hm hinv_pos)
      rw [decide_eq_false hlt, decide_eq_false hnot]

/-- **`DER-15033` Part 1b (Null-coordinate rescaling invariance on rank pairs, explicit `(u, v)` coordinates):**
Any strictly positive rescaling `(u, v) ↦ (k * u, v / k)` (`0 < k`) preserves `(nullRankFirst, nullRankSecond)`
identically. -/
theorem nullRescale_preserves_rank_pairs {N : Nat} {k : Q} (hk : 0 < k) (pts : Fin N → Q × Q) :
    nullRankFirst (fun i => (k * (pts i).1, (pts i).2 / k)) = nullRankFirst pts ∧
    nullRankSecond (fun i => (k * (pts i).1, (pts i).2 / k)) = nullRankSecond pts := by
  have hinv_pos : 0 < k⁻¹ := Q.inv_pos.mpr hk
  constructor
  · funext i
    unfold nullRankFirst
    congr 1
    apply List.filter_congr
    intro j _
    dec_cases hlt : (pts j).1 < (pts i).1
    · rw [decide_eq_true hlt, decide_eq_true (q_mul_lt_mul_of_pos_left hlt hk)]
    · have hnot : ¬ (k * (pts j).1 < k * (pts i).1) :=
        fun hm => hlt (q_lt_of_mul_lt_mul_left hm hk)
      rw [decide_eq_false hlt, decide_eq_false hnot]
  · funext i
    unfold nullRankSecond
    congr 1
    apply List.filter_congr
    intro j _
    simp only [Q.div_def, Q.mul_comm _ k⁻¹]
    dec_cases hlt : (pts j).2 < (pts i).2
    · rw [decide_eq_true hlt, decide_eq_true (q_mul_lt_mul_of_pos_left hlt hinv_pos)]
    · have hnot : ¬ (k⁻¹ * (pts j).2 < k⁻¹ * (pts i).2) :=
        fun hm => hlt (q_lt_of_mul_lt_mul_left hm hinv_pos)
      rw [decide_eq_false hlt, decide_eq_false hnot]

/-! ### `DER-15033` Part 2 — Comparability Count & Point-Relabelling Invariance -/

/-- Comparability indicator for indices `i, j : Fin N` in the 2D order induced by `(σ, τ) ∈ S_N × S_N`. -/
def permPairComparable {N : Nat} (σ τ : Perm N) (i j : Fin N) : Bool :=
  decide (i ≠ j ∧
    ((σ.toFun i < σ.toFun j ∧ τ.toFun i < τ.toFun j) ∨
     (σ.toFun j < σ.toFun i ∧ τ.toFun j < τ.toFun i)))

private theorem permPairComparable_symm {N : Nat} (σ τ : Perm N) (i j : Fin N) :
    permPairComparable σ τ i j = permPairComparable σ τ j i := by
  unfold permPairComparable
  dec_cases h : i ≠ j ∧
      ((σ.toFun i < σ.toFun j ∧ τ.toFun i < τ.toFun j) ∨
       (σ.toFun j < σ.toFun i ∧ τ.toFun j < τ.toFun i))
  · rw [decide_eq_true h, decide_eq_true ⟨Ne.symm h.1, h.2.symm⟩]
  · have h' : ¬ (j ≠ i ∧
        ((σ.toFun j < σ.toFun i ∧ τ.toFun j < τ.toFun i) ∨
         (σ.toFun i < σ.toFun j ∧ τ.toFun i < τ.toFun j))) :=
      fun hx => h ⟨Ne.symm hx.1, hx.2.symm⟩
    rw [decide_eq_false h, decide_eq_false h']

/-- Unordered index pairs `(i, j)` with `i.val < j.val` in `Fin N`. -/
def pairsLt (N : Nat) : List (Fin N × Fin N) :=
  (List.finRange N).flatMap fun i =>
    ((List.finRange N).filter fun j => decide (i.val < j.val)).map fun j => (i, j)

private theorem mem_pairsLt_iff {N : Nat} (p : Fin N × Fin N) :
    p ∈ pairsLt N ↔ p.1.val < p.2.val := by
  unfold pairsLt
  constructor
  · intro h
    obtain ⟨i, _, hm⟩ := List.mem_flatMap.mp h
    obtain ⟨j, hjf, heq⟩ := List.mem_map.mp hm
    have hlt : i.val < j.val := of_decide_eq_true (List.mem_filter.mp hjf).2
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact hlt
  · intro hlt
    exact List.mem_flatMap.mpr ⟨p.1, List.mem_finRange p.1,
      List.mem_map.mpr ⟨p.2, List.mem_filter.mpr ⟨List.mem_finRange p.2, decide_eq_true hlt⟩, rfl⟩⟩

private theorem nodup_pairsLt (N : Nat) : (pairsLt N).Nodup := by
  unfold pairsLt
  have hrec : ∀ (l : List (Fin N)), l.Nodup →
      (l.flatMap fun i => ((List.finRange N).filter fun j => decide (i.val < j.val)).map fun j => (i, j)).Nodup := by
    intro l hl
    induction l with
    | nil => exact List.Pairwise.nil
    | cons i is ih =>
      have hcons := List.nodup_cons.mp hl
      rw [List.flatMap_cons]
      refine List.pairwise_append.mpr ⟨?_, ih hcons.2, ?_⟩
      · exact nodup_map_of_inj (List.Pairwise.filter _ (List.nodup_finRange N))
          (fun j1 _ j2 _ heq => (Prod.mk.inj heq).2)
      · intro x hx y hy heq
        obtain ⟨j1, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨i2, hi2, hmy⟩ := List.mem_flatMap.mp hy
        obtain ⟨j2, _, rfl⟩ := List.mem_map.mp hmy
        exact hcons.1 ((Prod.mk.inj heq).1 ▸ hi2)
  exact hrec (List.finRange N) (List.nodup_finRange N)

private theorem finRange_filter_gt_length (N : Nat) (i : Fin N) :
    ((List.finRange N).filter fun j => decide (i.val < j.val)).length = N - 1 - i.val := by
  -- Compare with `(List.range N).filter (fun x => decide (i.val < x))`
  have hmap : ((List.finRange N).map Fin.val) = List.range N := list_map_val_finRange N
  have hlen : ((List.finRange N).filter fun j => decide (i.val < j.val)).length =
      ((List.range N).filter fun x => decide (i.val < x)).length := by
    rw [← hmap, List.filter_map, List.length_map]
    rfl
  rw [hlen]
  have hcongr : ((List.range N).filter fun x => decide (i.val < x)) =
      ((List.range N).filter fun x => decide (i.val + 1 ≤ x)) := by
    apply List.filter_congr
    intro x _
    dec_cases h : i.val < x
    · rw [decide_eq_true h, decide_eq_true (by omega)]
    · rw [decide_eq_false h, decide_eq_false (by omega)]
  dec_cases hi : i.val + 1 < N
  · rw [hcongr, range_filter_ge_length N (i.val + 1) hi]; omega
  · have hnone : ((List.range N).filter fun x => decide (i.val < x)) = [] := by
      apply filter_eq_nil_of_forall
      intro x hx h'
      have hxlt := List.mem_range.mp hx
      have hgt := of_decide_eq_true h'
      omega
    rw [hnone]; simp; omega

theorem two_mul_pairsLt_length (N : Nat) : 2 * (pairsLt N).length = N * (N - 1) := by
  unfold pairsLt
  rw [List.length_flatMap]
  have hmap : ((List.finRange N).map fun i =>
        (((List.finRange N).filter fun j => decide (i.val < j.val)).map fun j => (i, j)).length) =
      (List.range N).map fun k => N - 1 - k := by
    rw [← list_map_val_finRange N, List.map_map]
    apply List.map_congr_left
    intro i _
    dsimp only [Function.comp_def]
    rw [List.length_map, finRange_filter_gt_length N i]
  rw [hmap]
  cases N with
  | zero => rfl
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have hsum : 2 * ((List.range (k + 1)).map fun u => k - u).sum = (k + 1) * k := by
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.sub_self, Nat.add_zero]
      rw [sum_range_rev k, Nat.mul_comm]
    exact hsum

/-- Number of comparable unordered pairs `C_N(σ, τ)` in the 2D order `(σ, τ) ∈ S_N × S_N`. -/
def permRelCount {N : Nat} (σ τ : Perm N) : Nat :=
  ((pairsLt N).filter fun p => permPairComparable σ τ p.1 p.2).length

private theorem two_mul_permRelCount {N : Nat} (σ τ : Perm N) :
    2 * permRelCount σ τ =
      ((List.finRange N).flatMap fun i =>
        (List.finRange N).map fun j => if permPairComparable σ τ i j then 1 else 0).sum := by
  unfold permRelCount
  rw [list_filter_length_eq_sum]
  -- Partition `Fin N × Fin N` into `i < j`, `j < i`, and `i = j` (where `permPairComparable = false`)
  have hsplit : ∀ i : Fin N,
      ((List.finRange N).map fun j => if permPairComparable σ τ i j then 1 else 0).sum =
      ((List.finRange N).map fun j => if decide (i.val < j.val) && permPairComparable σ τ i j then 1 else 0).sum +
      ((List.finRange N).map fun j => if decide (j.val < i.val) && permPairComparable σ τ i j then 1 else 0).sum := by
    intro i
    rw [← listNatSum_map_add]
    apply listNatSum_map_congr
    intro j _
    dec_cases h1 : i.val < j.val
    · have h2 : ¬ (j.val < i.val) := by omega
      rw [decide_eq_true h1, decide_eq_false h2]
      cases permPairComparable σ τ i j <;> simp
    · dec_cases h2 : j.val < i.val
      · rw [decide_eq_false h1, decide_eq_true h2]
        cases permPairComparable σ τ i j <;> simp
      · have heq : i = j := Fin.ext (by omega)
        subst heq
        have hfalse : permPairComparable σ τ i i = false := by
          unfold permPairComparable; simp
        rw [hfalse, Bool.and_false]; rfl
  rw [list_sum_flatMap, listNatSum_map_congr (fun i _ => hsplit i), listNatSum_map_add]
  have hpart1 :
      ((List.finRange N).map fun i =>
        ((List.finRange N).map fun j =>
          if decide (i.val < j.val) && permPairComparable σ τ i j then 1 else 0).sum).sum =
      ((pairsLt N).map fun p => if permPairComparable σ τ p.1 p.2 then 1 else 0).sum := by
    unfold pairsLt
    rw [listNatSum_flatMap]
    apply listNatSum_map_congr
    intro i _
    rw [List.map_map]
    -- `((l.filter p).map f).sum = (l.map fun x => if p x then f x else 0).sum`
    have hfilt : ∀ (l : List (Fin N)) (p q : Fin N → Bool),
        ((l.filter p).map fun x => if q x then 1 else 0).sum =
        (l.map fun x => if p x && q x then 1 else 0).sum := by
      intro l p q
      induction l with
      | nil => rfl
      | cons a as ih =>
        rw [List.filter_cons, List.map_cons, List.sum_cons]
        cases hp : p a with
        | false => simp [ih]
        | true => simp [ih]
    exact (hfilt (List.finRange N) (fun j => decide (i.val < j.val)) (fun j => permPairComparable σ τ i j)).symm
  have hpart2 :
      ((List.finRange N).map fun i =>
        ((List.finRange N).map fun j =>
          if decide (j.val < i.val) && permPairComparable σ τ i j then 1 else 0).sum).sum =
      ((pairsLt N).map fun p => if permPairComparable σ τ p.1 p.2 then 1 else 0).sum := by
    rw [listNatSum_swap]
    have hsym : ∀ j : Fin N,
        ((List.finRange N).map fun i =>
          if decide (j.val < i.val) && permPairComparable σ τ i j then 1 else 0).sum =
        ((List.finRange N).map fun i =>
          if decide (j.val < i.val) && permPairComparable σ τ j i then 1 else 0).sum := by
      intro j
      apply listNatSum_map_congr
      intro i _
      rw [permPairComparable_symm σ τ i j]
    rw [listNatSum_map_congr (fun j _ => hsym j)]
    exact hpart1
  rw [hpart1, hpart2]; omega

/-- Simultaneous point relabelling preserves `permRelCount` identically. -/
theorem permRelCount_relabel {N : Nat} (σ τ π : Perm N) :
    permRelCount (σ.comp π) (τ.comp π) = permRelCount σ τ := by
  have h2 := two_mul_permRelCount (σ.comp π) (τ.comp π)
  have h2' := two_mul_permRelCount σ τ
  have hbij : ∀ (f : Fin N → Nat),
      ((List.finRange N).map fun x => f (π.toFun x)).sum = ((List.finRange N).map f).sum :=
    fun f => sum_map_eq_of_bij (List.finRange N) (List.nodup_finRange N) List.mem_finRange
      π.toFun π.invFun π.right_inv π.left_inv f
  have hcomp_eq : ∀ i j : Fin N,
      permPairComparable (σ.comp π) (τ.comp π) i j = permPairComparable σ τ (π.toFun i) (π.toFun j) := by
    intro i j
    unfold permPairComparable Perm.comp
    dsimp only
    have hne : i ≠ j ↔ π.toFun i ≠ π.toFun j :=
      ⟨fun h heq => h (π.inj heq), fun h heq => h (congrArg _ heq)⟩
    dec_cases h : i ≠ j ∧
        ((σ.toFun (π.toFun i) < σ.toFun (π.toFun j) ∧ τ.toFun (π.toFun i) < τ.toFun (π.toFun j)) ∨
         (σ.toFun (π.toFun j) < σ.toFun (π.toFun i) ∧ τ.toFun (π.toFun j) < τ.toFun (π.toFun i)))
    · rw [decide_eq_true h, decide_eq_true ⟨hne.mp h.1, h.2⟩]
    · have h' : ¬ (π.toFun i ≠ π.toFun j ∧
          ((σ.toFun (π.toFun i) < σ.toFun (π.toFun j) ∧ τ.toFun (π.toFun i) < τ.toFun (π.toFun j)) ∨
           (σ.toFun (π.toFun j) < σ.toFun (π.toFun i) ∧ τ.toFun (π.toFun j) < τ.toFun (π.toFun i)))) :=
        fun hx => h ⟨hne.mpr hx.1, hx.2⟩
      rw [decide_eq_false h, decide_eq_false h']
  have hsum :
      ((List.finRange N).flatMap fun i =>
        (List.finRange N).map fun j => if permPairComparable (σ.comp π) (τ.comp π) i j then 1 else 0).sum =
      ((List.finRange N).flatMap fun i =>
        (List.finRange N).map fun j => if permPairComparable σ τ i j then 1 else 0).sum := by
    rw [list_sum_flatMap, list_sum_flatMap]
    have hinner : ∀ i : Fin N,
        ((List.finRange N).map fun j => if permPairComparable (σ.comp π) (τ.comp π) i j then 1 else 0).sum =
        ((List.finRange N).map fun j => if permPairComparable σ τ (π.toFun i) j then 1 else 0).sum := by
      intro i
      rw [listNatSum_map_congr (fun j _ => by rw [hcomp_eq i j])]
      exact hbij (fun j => if permPairComparable σ τ (π.toFun i) j then 1 else 0)
    rw [listNatSum_map_congr (fun i _ => hinner i)]
    exact hbij (fun i => ((List.finRange N).map fun j => if permPairComparable σ τ i j then 1 else 0).sum)
  omega

/-- **`DER-15033` Part 2 (Point-relabelling bijection & exact distribution invariance):**
Simultaneous relabelling `relabel π (σ, τ) = (σ ∘ π, τ ∘ π)` is a bijection on `S_N × S_N`
that preserves `permRelCount` identically and preserves the exact histogram count for every `c : Nat`. -/
theorem relabel_bijection_preserves_relCount_and_dist {N : Nat} (π : Perm N) :
    (∀ p : Perm N × Perm N,
      ((p.1.comp π).comp π.symm, (p.2.comp π).comp π.symm) = p ∧
      ((p.1.comp π.symm).comp π, (p.2.comp π.symm).comp π) = p) ∧
    (∀ σ τ : Perm N, permRelCount (σ.comp π) (τ.comp π) = permRelCount σ τ) ∧
    (∀ c : Nat,
      ((allPermPairs N).filter fun p => decide (permRelCount (p.1.comp π) (p.2.comp π) = c)).length =
      ((allPermPairs N).filter fun p => decide (permRelCount p.1 p.2 = c)).length) := by
  refine ⟨?_, fun σ τ => permRelCount_relabel σ τ π, ?_⟩
  · intro ⟨σ, τ⟩
    simp only [Perm.comp_assoc, Perm.comp_symm, Perm.symm_comp, Perm.comp_id, and_self]
  · intro c
    congr 1
    apply List.filter_congr
    intro p _
    rw [permRelCount_relabel p.1 p.2 π]

/-! ### `DER-15033` Parts 3 & 4 — Exact Pair `1/2`, Disjoint `1/4`, Triple `5/18`, Mean & Variance -/

private theorem permPairComparable_swap_second {N : Nat} (σ τ : Perm N) {i j : Fin N} (hij : i ≠ j) :
    permPairComparable σ (τ.comp (Perm.swapFin i j)) i j = !(permPairComparable σ τ i j) := by
  unfold permPairComparable Perm.comp
  dsimp only
  simp only [Perm.swapFin_left, Perm.swapFin_right]
  have hs_ne : σ.toFun i ≠ σ.toFun j := fun h => hij (σ.inj h)
  have ht_ne : τ.toFun i ≠ τ.toFun j := fun h => hij (τ.inj h)
  have hs_val : (σ.toFun i).val ≠ (σ.toFun j).val := fun h => hs_ne (Fin.ext h)
  have ht_val : (τ.toFun i).val ≠ (τ.toFun j).val := fun h => ht_ne (Fin.ext h)
  dec_cases hs : σ.toFun i < σ.toFun j
  · dec_cases ht : τ.toFun i < τ.toFun j
    · have h1 : i ≠ j ∧ ((σ.toFun i < σ.toFun j ∧ τ.toFun i < τ.toFun j) ∨
          (σ.toFun j < σ.toFun i ∧ τ.toFun j < τ.toFun i)) := ⟨hij, Or.inl ⟨hs, ht⟩⟩
      have h2 : ¬ (i ≠ j ∧ ((σ.toFun i < σ.toFun j ∧ τ.toFun j < τ.toFun i) ∨
          (σ.toFun j < σ.toFun i ∧ τ.toFun i < τ.toFun j))) := by
        rintro ⟨_, ⟨_, hlt⟩ | ⟨hlt, _⟩⟩ <;> (change _ < _ at hs ht hlt; omega)
      rw [decide_eq_true h1, decide_eq_false h2]; rfl
    · have ht' : τ.toFun j < τ.toFun i := by change ¬ ((τ.toFun i).val < (τ.toFun j).val) at ht; change (τ.toFun j).val < (τ.toFun i).val; omega
      have h1 : ¬ (i ≠ j ∧ ((σ.toFun i < σ.toFun j ∧ τ.toFun i < τ.toFun j) ∨
          (σ.toFun j < σ.toFun i ∧ τ.toFun j < τ.toFun i))) := by
        rintro ⟨_, ⟨_, hlt⟩ | ⟨hlt, _⟩⟩
        · exact ht hlt
        · change _ < _ at hs hlt; omega
      have h2 : i ≠ j ∧ ((σ.toFun i < σ.toFun j ∧ τ.toFun j < τ.toFun i) ∨
          (σ.toFun j < σ.toFun i ∧ τ.toFun i < τ.toFun j)) := ⟨hij, Or.inl ⟨hs, ht'⟩⟩
      rw [decide_eq_false h1, decide_eq_true h2]; rfl
  · have hs' : σ.toFun j < σ.toFun i := by change ¬ ((σ.toFun i).val < (σ.toFun j).val) at hs; change (σ.toFun j).val < (σ.toFun i).val; omega
    dec_cases ht : τ.toFun i < τ.toFun j
    · have h1 : ¬ (i ≠ j ∧ ((σ.toFun i < σ.toFun j ∧ τ.toFun i < τ.toFun j) ∨
          (σ.toFun j < σ.toFun i ∧ τ.toFun j < τ.toFun i))) := by
        rintro ⟨_, ⟨hlt, _⟩ | ⟨_, hlt⟩⟩
        · exact hs hlt
        · change _ < _ at ht hlt; omega
      have h2 : i ≠ j ∧ ((σ.toFun i < σ.toFun j ∧ τ.toFun j < τ.toFun i) ∨
          (σ.toFun j < σ.toFun i ∧ τ.toFun i < τ.toFun j)) := ⟨hij, Or.inr ⟨hs', ht⟩⟩
      rw [decide_eq_false h1, decide_eq_true h2]; rfl
    · have ht' : τ.toFun j < τ.toFun i := by change ¬ ((τ.toFun i).val < (τ.toFun j).val) at ht; change (τ.toFun j).val < (τ.toFun i).val; omega
      have h1 : i ≠ j ∧ ((σ.toFun i < σ.toFun j ∧ τ.toFun i < τ.toFun j) ∨
          (σ.toFun j < σ.toFun i ∧ τ.toFun j < τ.toFun i)) := ⟨hij, Or.inr ⟨hs', ht'⟩⟩
      have h2 : ¬ (i ≠ j ∧ ((σ.toFun i < σ.toFun j ∧ τ.toFun j < τ.toFun i) ∨
          (σ.toFun j < σ.toFun i ∧ τ.toFun i < τ.toFun j))) := by
        rintro ⟨_, ⟨hlt, _⟩ | ⟨_, hlt⟩⟩ <;> (change _ < _ at hs' ht' hlt; omega)
      rw [decide_eq_true h1, decide_eq_false h2]; rfl

/-- **`DER-15033` Part 3a (Exact pair comparability probability `1/2`):**
For every `N ≥ 2` and distinct `i ≠ j : Fin N`, exact half of `S_N × S_N` makes `{i, j}` comparable. -/
theorem perm_pair_comparability_half {N : Nat} {i j : Fin N} (hij : i ≠ j) :
    2 * ((allPermPairs N).filter fun p => permPairComparable p.1 p.2 i j).length =
      fact N * fact N := by
  let F : Perm N × Perm N → Perm N × Perm N := fun p => (p.1, p.2.comp (Perm.swapFin i j))
  have hFF : ∀ p, F (F p) = p := fun ⟨σ, τ⟩ => by
    dsimp [F]; rw [Perm.comp_assoc, Perm.swapFin_self_comp, Perm.comp_id]
  have hbij := sum_map_eq_of_bij (allPermPairs N) (nodup_allPermPairs N) mem_allPermPairs
    F F hFF hFF (fun p => if permPairComparable p.1 p.2 i j then 1 else 0)
  have hflip : ((allPermPairs N).map fun p => if permPairComparable (F p).1 (F p).2 i j then 1 else 0).sum =
      ((allPermPairs N).map fun p => if !(permPairComparable p.1 p.2 i j) then 1 else 0).sum := by
    apply listNatSum_map_congr
    intro p _
    dsimp [F]
    rw [permPairComparable_swap_second p.1 p.2 hij]
  have hsum_one :
      ((allPermPairs N).map fun p => if permPairComparable p.1 p.2 i j then 1 else 0).sum +
      ((allPermPairs N).map fun p => if !(permPairComparable p.1 p.2 i j) then 1 else 0).sum =
      fact N * fact N := by
    rw [← listNatSum_map_add]
    have h1 : ∀ p : Perm N × Perm N,
        (if permPairComparable p.1 p.2 i j then 1 else 0) +
        (if !(permPairComparable p.1 p.2 i j) then 1 else 0) = 1 := by
      intro p; cases permPairComparable p.1 p.2 i j <;> rfl
    rw [listNatSum_map_congr (fun p _ => h1 p), listNatSum_map_const, allPermPairs_length, Nat.mul_one]
  rw [list_filter_length_eq_sum]
  omega

/-- Disjoint pair comparability count: exact `1/4` of `S_N × S_N` (`4 * count = (N!)^2`). -/
private theorem perm_disjoint_pair_quarter {N : Nat} {i j k l : Fin N}
    (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    4 * ((allPermPairs N).map fun p =>
      if permPairComparable p.1 p.2 i j && permPairComparable p.1 p.2 k l then 1 else 0).sum =
    fact N * fact N := by
  let F : Perm N × Perm N → Perm N × Perm N := fun p => (p.1, p.2.comp (Perm.swapFin k l))
  have hFF : ∀ p, F (F p) = p := fun ⟨σ, τ⟩ => by
    dsimp [F]; rw [Perm.comp_assoc, Perm.swapFin_self_comp, Perm.comp_id]
  have hfix : ∀ p : Perm N × Perm N,
      permPairComparable (F p).1 (F p).2 i j = permPairComparable p.1 p.2 i j := by
    intro ⟨σ, τ⟩
    dsimp [F]
    unfold permPairComparable Perm.comp
    dsimp only
    simp only [Perm.swapFin_other hik hil, Perm.swapFin_other hjk hjl]
  have hbij := sum_map_eq_of_bij (allPermPairs N) (nodup_allPermPairs N) mem_allPermPairs
    F F hFF hFF (fun p => if permPairComparable p.1 p.2 i j && permPairComparable p.1 p.2 k l then 1 else 0)
  have hflip :
      ((allPermPairs N).map fun p =>
        if permPairComparable (F p).1 (F p).2 i j && permPairComparable (F p).1 (F p).2 k l then 1 else 0).sum =
      ((allPermPairs N).map fun p =>
        if permPairComparable p.1 p.2 i j && !(permPairComparable p.1 p.2 k l) then 1 else 0).sum := by
    apply listNatSum_map_congr
    intro p _
    rw [hfix p]
    dsimp [F]
    rw [permPairComparable_swap_second p.1 p.2 hkl]
  have hsum_ij :
      ((allPermPairs N).map fun p =>
        if permPairComparable p.1 p.2 i j && permPairComparable p.1 p.2 k l then 1 else 0).sum +
      ((allPermPairs N).map fun p =>
        if permPairComparable p.1 p.2 i j && !(permPairComparable p.1 p.2 k l) then 1 else 0).sum =
      ((allPermPairs N).map fun p => if permPairComparable p.1 p.2 i j then 1 else 0).sum := by
    rw [← listNatSum_map_add]
    apply listNatSum_map_congr
    intro p _
    cases permPairComparable p.1 p.2 i j <;> cases permPairComparable p.1 p.2 k l <;> rfl
  have hhalf := perm_pair_comparability_half hij
  rw [list_filter_length_eq_sum] at hhalf
  omega

/-- Single-overlap triple comparability count: exact `5/18` of `S_N × S_N` (`18 * count = 5 * (N!)^2`). -/
private theorem perm_triple_overlap_five_eighteenths {N : Nat} {s a b : Fin N}
    (hsa : s ≠ a) (hsb : s ≠ b) (hab : a ≠ b) :
    18 * ((allPermPairs N).map fun p =>
      if permPairComparable p.1 p.2 s a && permPairComparable p.1 p.2 s b then 1 else 0).sum =
    5 * (fact N * fact N) := by
  -- Define the 6 relative orderings of `(s, a, b)` on `Perm N`
  let p012 (σ : Perm N) : Bool := decide (σ.toFun s < σ.toFun a ∧ σ.toFun a < σ.toFun b)
  let p021 (σ : Perm N) : Bool := decide (σ.toFun s < σ.toFun b ∧ σ.toFun b < σ.toFun a)
  let p102 (σ : Perm N) : Bool := decide (σ.toFun a < σ.toFun s ∧ σ.toFun s < σ.toFun b)
  let p120 (σ : Perm N) : Bool := decide (σ.toFun a < σ.toFun b ∧ σ.toFun b < σ.toFun s)
  let p201 (σ : Perm N) : Bool := decide (σ.toFun b < σ.toFun s ∧ σ.toFun s < σ.toFun a)
  let p210 (σ : Perm N) : Bool := decide (σ.toFun b < σ.toFun a ∧ σ.toFun a < σ.toFun s)
  let cnt (P : Perm N → Bool) : Nat := ((Perm.allPerms N).map fun σ => if P σ then 1 else 0).sum
  -- Helper: right-composing by any permutation `ρ` preserves `cnt`
  have hcnt_comp : ∀ (ρ : Perm N) (P Q : Perm N → Bool),
      (∀ σ, P (σ.comp ρ) = Q σ) → cnt P = cnt Q := by
    intro ρ P Q heq
    have hbij := sum_map_eq_of_bij (Perm.allPerms N) (Perm.nodup_allPerms N) Perm.mem_allPerms
      (fun σ => σ.comp ρ) (fun σ => σ.comp ρ.symm)
      (fun σ => by rw [Perm.comp_assoc, Perm.symm_comp, Perm.comp_id])
      (fun σ => by rw [Perm.comp_assoc, Perm.comp_symm, Perm.comp_id])
      (fun σ => if P σ then 1 else 0)
    dsimp [cnt]
    rw [← hbij]
    exact listNatSum_map_congr (fun σ _ => by rw [heq σ])
  -- All 6 buckets have equal count `c = cnt p012`
  have h021 : cnt p012 = cnt p021 := hcnt_comp (Perm.swapFin a b) p012 p021 fun σ => by
    dsimp [p012, p021, Perm.comp]
    simp only [Perm.swapFin_other hsa hsb, Perm.swapFin_left, Perm.swapFin_right]
  have h102 : cnt p012 = cnt p102 := hcnt_comp (Perm.swapFin s a) p012 p102 fun σ => by
    dsimp [p012, p102, Perm.comp]
    simp only [Perm.swapFin_left, Perm.swapFin_right, Perm.swapFin_other (Ne.symm hsb) (Ne.symm hab)]
  have h210 : cnt p012 = cnt p210 := hcnt_comp (Perm.swapFin s b) p012 p210 fun σ => by
    dsimp [p012, p210, Perm.comp]
    simp only [Perm.swapFin_left, Perm.swapFin_other (Ne.symm hsa) hab, Perm.swapFin_right]
  have h120 : cnt p012 = cnt p120 :=
    hcnt_comp ((Perm.swapFin s a).comp (Perm.swapFin a b)) p012 p120 fun σ => by
      dsimp [p012, p120, Perm.comp]
      simp only [Perm.swapFin_other hsa hsb, Perm.swapFin_left,
          Perm.swapFin_other (Ne.symm hsb) (Ne.symm hab), Perm.swapFin_right]
  have h201 : cnt p012 = cnt p201 :=
    hcnt_comp ((Perm.swapFin a b).comp (Perm.swapFin s a)) p012 p201 fun σ => by
      dsimp [p012, p201, Perm.comp]
      simp only [Perm.swapFin_left, Perm.swapFin_right,
          Perm.swapFin_other hsa hsb, Perm.swapFin_other (Ne.symm hsb) (Ne.symm hab)]
  -- Partition `Perm.allPerms N` into the 6 buckets: `6 * cnt p012 = fact N`
  have hpart : ∀ σ : Perm N,
      (if p012 σ then 1 else 0) + (if p021 σ then 1 else 0) +
      (if p102 σ then 1 else 0) + (if p120 σ then 1 else 0) +
      (if p201 σ then 1 else 0) + (if p210 σ then 1 else 0) = 1 := by
    intro σ
    have h1 : (σ.toFun s).val ≠ (σ.toFun a).val := fun h => hsa (σ.inj (Fin.ext h))
    have h2 : (σ.toFun s).val ≠ (σ.toFun b).val := fun h => hsb (σ.inj (Fin.ext h))
    have h3 : (σ.toFun a).val ≠ (σ.toFun b).val := fun h => hab (σ.inj (Fin.ext h))
    dsimp [p012, p021, p102, p120, p201, p210]
    change (if decide ((σ.toFun s).val < (σ.toFun a).val ∧ (σ.toFun a).val < (σ.toFun b).val) then 1 else 0) +
      (if decide ((σ.toFun s).val < (σ.toFun b).val ∧ (σ.toFun b).val < (σ.toFun a).val) then 1 else 0) +
      (if decide ((σ.toFun a).val < (σ.toFun s).val ∧ (σ.toFun s).val < (σ.toFun b).val) then 1 else 0) +
      (if decide ((σ.toFun a).val < (σ.toFun b).val ∧ (σ.toFun b).val < (σ.toFun s).val) then 1 else 0) +
      (if decide ((σ.toFun b).val < (σ.toFun s).val ∧ (σ.toFun s).val < (σ.toFun a).val) then 1 else 0) +
      (if decide ((σ.toFun b).val < (σ.toFun a).val ∧ (σ.toFun a).val < (σ.toFun s).val) then 1 else 0) = 1
    generalize (σ.toFun s).val = xs at h1 h2 ⊢
    generalize (σ.toFun a).val = xa at h1 h3 ⊢
    generalize (σ.toFun b).val = xb at h2 h3 ⊢
    have h6ord : (xs < xa ∧ xa < xb) ∨ (xs < xb ∧ xb < xa) ∨ (xa < xs ∧ xs < xb) ∨
        (xa < xb ∧ xb < xs) ∨ (xb < xs ∧ xs < xa) ∨ (xb < xa ∧ xa < xs) := by
      dec_cases c1 : xs < xa
      · dec_cases c2 : xa < xb
        · exact Or.inl ⟨c1, c2⟩
        · dec_cases c3 : xs < xb
          · exact Or.inr (Or.inl ⟨c3, by omega⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, c1⟩))))
      · dec_cases c2 : xs < xb
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, c2⟩))
        · dec_cases c3 : xa < xb
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c3, by omega⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
    rcases h6ord with ⟨o1, o2⟩ | ⟨o1, o2⟩ | ⟨o1, o2⟩ | ⟨o1, o2⟩ | ⟨o1, o2⟩ | ⟨o1, o2⟩
    · rw [decide_eq_true ⟨o1, o2⟩, decide_eq_false (by omega), decide_eq_false (by omega),
          decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false (by omega), decide_eq_true ⟨o1, o2⟩, decide_eq_false (by omega),
          decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_true ⟨o1, o2⟩,
          decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega),
          decide_eq_true ⟨o1, o2⟩, decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega),
          decide_eq_false (by omega), decide_eq_true ⟨o1, o2⟩, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega),
          decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_true ⟨o1, o2⟩]; rfl
  have h6c : 6 * cnt p012 = fact N := by
    have hsum : cnt p012 + cnt p021 + cnt p102 + cnt p120 + cnt p201 + cnt p210 = fact N := by
      dsimp [cnt]
      rw [← listNatSum_map_add, ← listNatSum_map_add, ← listNatSum_map_add,
          ← listNatSum_map_add, ← listNatSum_map_add]
      rw [listNatSum_map_congr (fun σ _ => hpart σ), listNatSum_map_const,
          Perm.allPerms_length, Nat.mul_one]
    omega
  -- Define the 4 sign-pair buckets `(σ s < σ a, σ s < σ b)` on `Perm N`
  let qPP (σ : Perm N) : Bool := decide (σ.toFun s < σ.toFun a ∧ σ.toFun s < σ.toFun b)
  let qMM (σ : Perm N) : Bool := decide (σ.toFun a < σ.toFun s ∧ σ.toFun b < σ.toFun s)
  let qMP (σ : Perm N) : Bool := decide (σ.toFun a < σ.toFun s ∧ σ.toFun s < σ.toFun b)
  let qPM (σ : Perm N) : Bool := decide (σ.toFun b < σ.toFun s ∧ σ.toFun s < σ.toFun a)
  have hqPP : cnt qPP = 2 * cnt p012 := by
    have hpt : ∀ σ : Perm N, (if qPP σ then 1 else 0) = (if p012 σ then 1 else 0) + (if p021 σ then 1 else 0) := by
      intro σ
      have h3 : (σ.toFun a).val ≠ (σ.toFun b).val := fun h => hab (σ.inj (Fin.ext h))
      dsimp [qPP, p012, p021]
      change (if decide ((σ.toFun s).val < (σ.toFun a).val ∧ (σ.toFun s).val < (σ.toFun b).val) then 1 else 0) =
        (if decide ((σ.toFun s).val < (σ.toFun a).val ∧ (σ.toFun a).val < (σ.toFun b).val) then 1 else 0) +
        (if decide ((σ.toFun s).val < (σ.toFun b).val ∧ (σ.toFun b).val < (σ.toFun a).val) then 1 else 0)
      generalize (σ.toFun s).val = xs; generalize (σ.toFun a).val = xa at h3 ⊢
      generalize (σ.toFun b).val = xb at h3 ⊢
      dec_cases hq : xs < xa ∧ xs < xb
      · dec_cases h : xa < xb
        · rw [decide_eq_true hq, decide_eq_true ⟨hq.1, h⟩, decide_eq_false (fun ⟨_, h2⟩ => by omega)]; rfl
        · have h' : xb < xa := by omega
          rw [decide_eq_true hq, decide_eq_false (fun ⟨_, h2⟩ => by omega), decide_eq_true ⟨hq.2, h'⟩]; rfl
      · rw [decide_eq_false hq,
            decide_eq_false (fun ⟨h1, h2⟩ => hq ⟨h1, Nat.lt_trans h1 h2⟩),
            decide_eq_false (fun ⟨h1, h2⟩ => hq ⟨Nat.lt_trans h1 h2, h1⟩)]; rfl
    dsimp [cnt] at h021 ⊢
    rw [listNatSum_map_congr (fun σ _ => hpt σ), listNatSum_map_add]
    omega
  have hqMM : cnt qMM = 2 * cnt p012 := by
    have hpt : ∀ σ : Perm N, (if qMM σ then 1 else 0) = (if p120 σ then 1 else 0) + (if p210 σ then 1 else 0) := by
      intro σ
      have h3 : (σ.toFun a).val ≠ (σ.toFun b).val := fun h => hab (σ.inj (Fin.ext h))
      dsimp [qMM, p120, p210]
      change (if decide ((σ.toFun a).val < (σ.toFun s).val ∧ (σ.toFun b).val < (σ.toFun s).val) then 1 else 0) =
        (if decide ((σ.toFun a).val < (σ.toFun b).val ∧ (σ.toFun b).val < (σ.toFun s).val) then 1 else 0) +
        (if decide ((σ.toFun b).val < (σ.toFun a).val ∧ (σ.toFun a).val < (σ.toFun s).val) then 1 else 0)
      generalize (σ.toFun s).val = xs; generalize (σ.toFun a).val = xa at h3 ⊢
      generalize (σ.toFun b).val = xb at h3 ⊢
      dec_cases hq : xa < xs ∧ xb < xs
      · dec_cases h : xa < xb
        · rw [decide_eq_true hq, decide_eq_true ⟨h, hq.2⟩, decide_eq_false (fun ⟨h1, _⟩ => by omega)]; rfl
        · have h' : xb < xa := by omega
          rw [decide_eq_true hq, decide_eq_false (fun ⟨h1, _⟩ => by omega), decide_eq_true ⟨h', hq.1⟩]; rfl
      · rw [decide_eq_false hq,
            decide_eq_false (fun ⟨h1, h2⟩ => hq ⟨Nat.lt_trans h1 h2, h2⟩),
            decide_eq_false (fun ⟨h1, h2⟩ => hq ⟨h2, Nat.lt_trans h1 h2⟩)]; rfl
    dsimp [cnt] at h120 h210 ⊢
    rw [listNatSum_map_congr (fun σ _ => hpt σ), listNatSum_map_add]
    omega
  have hqMP : cnt qMP = cnt p012 := by
    have : cnt qMP = cnt p102 := rfl
    omega
  have hqPM : cnt qPM = cnt p012 := by
    have : cnt qPM = cnt p201 := rfl
    omega
  -- Pointwise decomposition on `(σ, τ)`: `I_{sa} ∧ I_{sb}` iff `σ` and `τ` fall in the same sign-pair bucket!
  have hpair_pt : ∀ σ τ : Perm N,
      (if permPairComparable σ τ s a && permPairComparable σ τ s b then 1 else 0) =
      (if qPP σ then 1 else 0) * (if qPP τ then 1 else 0) +
      (if qMM σ then 1 else 0) * (if qMM τ then 1 else 0) +
      (if qMP σ then 1 else 0) * (if qMP τ then 1 else 0) +
      (if qPM σ then 1 else 0) * (if qPM τ then 1 else 0) := by
    intro σ τ
    have hs1 : (σ.toFun s).val ≠ (σ.toFun a).val := fun h => hsa (σ.inj (Fin.ext h))
    have hs2 : (σ.toFun s).val ≠ (σ.toFun b).val := fun h => hsb (σ.inj (Fin.ext h))
    have ht1 : (τ.toFun s).val ≠ (τ.toFun a).val := fun h => hsa (τ.inj (Fin.ext h))
    have ht2 : (τ.toFun s).val ≠ (τ.toFun b).val := fun h => hsb (τ.inj (Fin.ext h))
    dsimp [permPairComparable, qPP, qMM, qMP, qPM]
    simp only [hsa, hsb, ne_eq, not_false_eq_true, true_and]
    change (if decide (((σ.toFun s).val < (σ.toFun a).val ∧ (τ.toFun s).val < (τ.toFun a).val) ∨
        ((σ.toFun a).val < (σ.toFun s).val ∧ (τ.toFun a).val < (τ.toFun s).val)) &&
      decide (((σ.toFun s).val < (σ.toFun b).val ∧ (τ.toFun s).val < (τ.toFun b).val) ∨
        ((σ.toFun b).val < (σ.toFun s).val ∧ (τ.toFun b).val < (τ.toFun s).val)) then 1 else 0) =
      (if decide ((σ.toFun s).val < (σ.toFun a).val ∧ (σ.toFun s).val < (σ.toFun b).val) then 1 else 0) *
      (if decide ((τ.toFun s).val < (τ.toFun a).val ∧ (τ.toFun s).val < (τ.toFun b).val) then 1 else 0) +
      (if decide ((σ.toFun a).val < (σ.toFun s).val ∧ (σ.toFun b).val < (σ.toFun s).val) then 1 else 0) *
      (if decide ((τ.toFun a).val < (τ.toFun s).val ∧ (τ.toFun b).val < (τ.toFun s).val) then 1 else 0) +
      (if decide ((σ.toFun a).val < (σ.toFun s).val ∧ (σ.toFun s).val < (σ.toFun b).val) then 1 else 0) *
      (if decide ((τ.toFun a).val < (τ.toFun s).val ∧ (τ.toFun s).val < (τ.toFun b).val) then 1 else 0) +
      (if decide ((σ.toFun b).val < (σ.toFun s).val ∧ (σ.toFun s).val < (σ.toFun a).val) then 1 else 0) *
      (if decide ((τ.toFun b).val < (τ.toFun s).val ∧ (τ.toFun s).val < (τ.toFun a).val) then 1 else 0)
    generalize (σ.toFun s).val = ss at hs1 hs2 ⊢
    generalize (σ.toFun a).val = sa at hs1 ⊢
    generalize (σ.toFun b).val = sb at hs2 ⊢
    generalize (τ.toFun s).val = ts at ht1 ht2 ⊢
    generalize (τ.toFun a).val = ta at ht1 ⊢
    generalize (τ.toFun b).val = tb at ht2 ⊢
    have hcomp_bool : ∀ (x y u v : Nat), x ≠ y → u ≠ v →
        decide ((x < y ∧ u < v) ∨ (y < x ∧ v < u)) = (decide (x < y) == decide (u < v)) := by
      intro x y u v hxy huv
      dec_cases h1 : x < y <;> dec_cases h2 : u < v
      · rw [decide_eq_true (Or.inl ⟨h1, h2⟩), decide_eq_true h1, decide_eq_true h2]; rfl
      · rw [decide_eq_false (by omega), decide_eq_true h1, decide_eq_false h2]; rfl
      · rw [decide_eq_false (by omega), decide_eq_false h1, decide_eq_true h2]; rfl
      · rw [decide_eq_true (Or.inr ⟨by omega, by omega⟩), decide_eq_false h1, decide_eq_false h2]; rfl
    have hand_bool : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
        decide (P ∧ Q) = (decide P && decide Q) := by
      intro P Q _ _
      dec_cases hp : P <;> dec_cases hq : Q
      · rw [decide_eq_true ⟨hp, hq⟩, decide_eq_true hp, decide_eq_true hq]; rfl
      · rw [decide_eq_false (fun h => hq h.2), decide_eq_true hp, decide_eq_false hq]; rfl
      · rw [decide_eq_false (fun h => hp h.1), decide_eq_false hp, decide_eq_true hq]; rfl
      · rw [decide_eq_false (fun h => hp h.1), decide_eq_false hp, decide_eq_false hq]; rfl
    have hflip_lt : ∀ (x y : Nat), x ≠ y → decide (y < x) = !(decide (x < y)) := by
      intro x y hxy
      dec_cases h : x < y
      · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
      · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl
    rw [hcomp_bool ss sa ts ta hs1 ht1, hcomp_bool ss sb ts tb hs2 ht2,
        hand_bool (ss < sa) (ss < sb), hand_bool (ts < ta) (ts < tb),
        hand_bool (sa < ss) (sb < ss), hand_bool (ta < ts) (tb < ts),
        hand_bool (sa < ss) (ss < sb), hand_bool (ta < ts) (ts < tb),
        hand_bool (sb < ss) (ss < sa), hand_bool (tb < ts) (ts < ta),
        hflip_lt ss sa hs1, hflip_lt ss sb hs2, hflip_lt ts ta ht1, hflip_lt ts tb ht2]
    generalize decide (ss < sa) = bs1
    generalize decide (ss < sb) = bs2
    generalize decide (ts < ta) = bt1
    generalize decide (ts < tb) = bt2
    cases bs1 <;> cases bs2 <;> cases bt1 <;> cases bt2 <;> rfl
  -- Sum over `allPermPairs N` -> `cnt qPP^2 + cnt qMM^2 + cnt qMP^2 + cnt qPM^2 = 10 * c^2`
  have hsum_all :
      ((allPermPairs N).map fun p =>
        if permPairComparable p.1 p.2 s a && permPairComparable p.1 p.2 s b then 1 else 0).sum =
      cnt qPP * cnt qPP + cnt qMM * cnt qMM + cnt qMP * cnt qMP + cnt qPM * cnt qPM := by
    unfold allPermPairs
    rw [listNatSum_flatMap]
    have hinner : ∀ σ : Perm N,
        (((Perm.allPerms N).map fun τ => (σ, τ)).map fun p =>
          if permPairComparable p.1 p.2 s a && permPairComparable p.1 p.2 s b then 1 else 0).sum =
        (if qPP σ then 1 else 0) * cnt qPP + (if qMM σ then 1 else 0) * cnt qMM +
        (if qMP σ then 1 else 0) * cnt qMP + (if qPM σ then 1 else 0) * cnt qPM := by
      intro σ
      rw [List.map_map]
      dsimp only [Function.comp_def]
      rw [listNatSum_map_congr (fun τ _ => hpair_pt σ τ),
          listNatSum_map_add, listNatSum_map_add, listNatSum_map_add,
          listNatSum_map_mul_left, listNatSum_map_mul_left,
          listNatSum_map_mul_left, listNatSum_map_mul_left]
    rw [listNatSum_map_congr (fun σ _ => hinner σ),
        listNatSum_map_add, listNatSum_map_add, listNatSum_map_add,
        listNatSum_map_mul_right, listNatSum_map_mul_right,
        listNatSum_map_mul_right, listNatSum_map_mul_right]
  rw [hsum_all, hqPP, hqMM, hqMP, hqPM]
  rw [← h6c]
  generalize cnt p012 = c
  have e2c : (2 * c) * (2 * c) = 4 * (c * c) := by
    have c4 : 2 * 2 = 4 := rfl
    calc (2 * c) * (2 * c) = (2 * 2) * (c * c) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = 4 * (c * c) := by rw [c4]
  have e6c : (6 * c) * (6 * c) = 36 * (c * c) := by
    have c36 : 6 * 6 = 36 := rfl
    calc (6 * c) * (6 * c) = (6 * 6) * (c * c) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = 36 * (c * c) := by rw [c36]
  rw [e2c, e6c]
  generalize c * c = cc
  omega

/-- Expected relation count `E[C_N]` over uniform `S_N × S_N`. -/
def meanPermRelCount (N : Nat) : Q :=
  natToQ ((allPermPairs N).map fun p => permRelCount p.1 p.2).sum /
    natToQ (fact N * fact N)

/-- Expected ordering fraction `E[R_N]` over uniform `S_N × S_N`. -/
def meanPermOrderingFrac (N : Nat) : Q :=
  (2 : Q) * meanPermRelCount N / (natToQ N * natToQ (N - 1))

/-- Second moment `E[C_N^2]` over uniform `S_N × S_N`. -/
def meanSqPermRelCount (N : Nat) : Q :=
  natToQ ((allPermPairs N).map fun p => permRelCount p.1 p.2 * permRelCount p.1 p.2).sum /
    natToQ (fact N * fact N)

/-- Exact variance `Var(C_N) = E[C_N^2] - E[C_N]^2` over uniform `S_N × S_N`. -/
def varPermRelCount (N : Nat) : Q :=
  meanSqPermRelCount N - meanPermRelCount N * meanPermRelCount N

/-- Exact variance `Var(R_N) = (2 / (N(N-1)))^2 * Var(C_N)` over uniform `S_N × S_N`. -/
def varPermOrderingFrac (N : Nat) : Q :=
  (4 : Q) * varPermRelCount N / ((natToQ N * natToQ (N - 1)) * (natToQ N * natToQ (N - 1)))

/-- **`DER-15033` Part 3b (Exact expected relation count `N(N - 1)/4` and ordering fraction `1/2`, zero grid bias):**
For every `N ≥ 2`, `E[C_N] = N(N - 1) / 4` and `E[R_N] = 1 / 2`. -/
theorem random2d_expected_relCount_and_frac (N : Nat) (hN : 2 ≤ N) :
    meanPermRelCount N = natToQ N * natToQ (N - 1) / 4 ∧
    meanPermOrderingFrac N = 1 / 2 := by
  have hsum : 4 * ((allPermPairs N).map fun p => permRelCount p.1 p.2).sum =
      N * (N - 1) * (fact N * fact N) := by
    have hswap : ((allPermPairs N).map fun p => permRelCount p.1 p.2).sum =
        ((pairsLt N).map fun ij =>
          ((allPermPairs N).filter fun p => permPairComparable p.1 p.2 ij.1 ij.2).length).sum := by
      have h1 : ∀ p : Perm N × Perm N,
          permRelCount p.1 p.2 =
          ((pairsLt N).map fun ij => if permPairComparable p.1 p.2 ij.1 ij.2 then 1 else 0).sum :=
        fun p => list_filter_length_eq_sum (pairsLt N) (fun ij => permPairComparable p.1 p.2 ij.1 ij.2)
      rw [listNatSum_map_congr (fun p _ => h1 p), listNatSum_swap]
      apply listNatSum_map_congr
      intro ij _
      exact (list_filter_length_eq_sum (allPermPairs N) (fun p => permPairComparable p.1 p.2 ij.1 ij.2)).symm
    rw [hswap]
    have h2 : 2 * ((pairsLt N).map fun ij =>
          ((allPermPairs N).filter fun p => permPairComparable p.1 p.2 ij.1 ij.2).length).sum =
        (pairsLt N).length * (fact N * fact N) := by
      rw [← listNatSum_map_mul_left]
      have heach : ∀ ij ∈ pairsLt N,
          2 * ((allPermPairs N).filter fun p => permPairComparable p.1 p.2 ij.1 ij.2).length =
          fact N * fact N := by
        intro ij hij
        have hlt : ij.1.val < ij.2.val := (mem_pairsLt_iff ij).mp hij
        have hne : ij.1 ≠ ij.2 := fun h => by have := congrArg Fin.val h; omega
        exact perm_pair_comparability_half hne
      rw [listNatSum_map_congr heach, listNatSum_map_const]
    calc 4 * ((pairsLt N).map fun ij =>
            ((allPermPairs N).filter fun p => permPairComparable p.1 p.2 ij.1 ij.2).length).sum
      _ = 2 * (2 * ((pairsLt N).map fun ij =>
            ((allPermPairs N).filter fun p => permPairComparable p.1 p.2 ij.1 ij.2).length).sum) := by
          omega
      _ = (2 * (pairsLt N).length) * (fact N * fact N) := by rw [h2, Nat.mul_assoc]
      _ = N * (N - 1) * (fact N * fact N) := by rw [two_mul_pairsLt_length]
  have hf_ne : natToQ (fact N * fact N) ≠ 0 :=
    natToQ_ne_zero (Nat.mul_pos (fact_pos N) (fact_pos N))
  have hN_ne : natToQ N ≠ 0 := natToQ_ne_zero (by omega)
  have hNm1_ne : natToQ (N - 1) ≠ 0 := natToQ_ne_zero (by omega)
  have hNN_ne : natToQ N * natToQ (N - 1) ≠ 0 := Q.mul_ne_zero hN_ne hNm1_ne
  have hmean : meanPermRelCount N = natToQ N * natToQ (N - 1) / 4 := by
    unfold meanPermRelCount
    rw [Q.div_eq_iff hf_ne]
    apply q_mul_cancel_left (by decide : (4 : Q) ≠ 0)
    have hq := congrArg natToQ hsum
    have c4 : natToQ 4 = 4 := rfl
    simp only [natToQ_mul, c4] at hq
    rw [hq]
    calc natToQ N * natToQ (N - 1) * (natToQ (fact N) * natToQ (fact N))
      _ = (natToQ N * natToQ (N - 1) / 4 * 4) * (natToQ (fact N) * natToQ (fact N)) := by
          rw [Q.div_mul_cancel (by decide : (4 : Q) ≠ 0)]
      _ = 4 * (natToQ N * natToQ (N - 1) / 4 * (natToQ (fact N) * natToQ (fact N))) := by
          generalize natToQ N * natToQ (N - 1) / 4 = M
          generalize natToQ (fact N) * natToQ (fact N) = F; rat_ring
  refine ⟨hmean, ?_⟩
  unfold meanPermOrderingFrac
  rw [hmean, Q.div_eq_iff hNN_ne]
  calc (2 : Q) * (natToQ N * natToQ (N - 1) / 4)
    _ = ((2 : Q) * (4 : Q)⁻¹) * (natToQ N * natToQ (N - 1)) := by
        rw [Q.div_def]; generalize natToQ N * natToQ (N - 1) = NN; generalize (4 : Q)⁻¹ = I4; rat_ring
    _ = (1 / 2 : Q) * (natToQ N * natToQ (N - 1)) := by
        have c : (2 : Q) * (4 : Q)⁻¹ = 1 / 2 := by decide +kernel
        rw [c]

/-! ### Counting overlapping vs disjoint pairs of `pairsLt N` and establishing exact `Var(C_N)` -/

private def mkOrderedPair {N : Nat} (a b : Fin N) : Fin N × Fin N :=
  if a.val < b.val then (a, b) else (b, a)

private theorem mkOrderedPair_mem {N : Nat} {a b : Fin N} (hab : a ≠ b) :
    mkOrderedPair a b ∈ pairsLt N := by
  rw [mem_pairsLt_iff]
  unfold mkOrderedPair
  have hval : a.val ≠ b.val := fun h => hab (Fin.ext h)
  dec_cases h : a.val < b.val
  · rw [if_pos h]; exact h
  · rw [if_neg h]; dsimp only; omega

private def pairOverlap {N : Nat} (p1 p2 : Fin N × Fin N) : Bool :=
  decide (p1 ≠ p2 ∧ (p1.1 = p2.1 ∨ p1.1 = p2.2 ∨ p1.2 = p2.1 ∨ p1.2 = p2.2))

private def pairDisjoint {N : Nat} (p1 p2 : Fin N × Fin N) : Bool :=
  decide (p1.1 ≠ p2.1 ∧ p1.1 ≠ p2.2 ∧ p1.2 ≠ p2.1 ∧ p1.2 ≠ p2.2)

private theorem count_overlap_for_fixed_pair {N : Nat} {p1 : Fin N × Fin N} (hp1 : p1 ∈ pairsLt N) :
    ((pairsLt N).filter (pairOverlap p1)).length = 2 * (N - 2) := by
  have hlt1 : p1.1.val < p1.2.val := (mem_pairsLt_iff p1).mp hp1
  have hne1 : p1.1 ≠ p1.2 := fun h => by have := congrArg Fin.val h; omega
  let others := (List.finRange N).filter fun m => decide (m ≠ p1.1 ∧ m ≠ p1.2)
  have hothers_nd : others.Nodup := List.Pairwise.filter _ (List.nodup_finRange N)
  have hothers_len : others.length = N - 2 := by
    have hsum : others.length +
        ((List.finRange N).filter fun m => decide (m = p1.1)).length +
        ((List.finRange N).filter fun m => decide (m = p1.2)).length = N := by
      rw [list_filter_length_eq_sum, list_filter_length_eq_sum, list_filter_length_eq_sum,
          ← listNatSum_map_add, ← listNatSum_map_add]
      have h1 : ∀ m : Fin N,
          (if decide (m ≠ p1.1 ∧ m ≠ p1.2) then 1 else 0) +
          (if decide (m = p1.1) then 1 else 0) +
          (if decide (m = p1.2) then 1 else 0) = 1 := by
        intro m
        dec_cases h1 : m = p1.1
        · subst h1; simp [hne1]
        · dec_cases h2 : m = p1.2
          · subst h2; simp [h1]
          · simp [h1, h2]
      rw [listNatSum_map_congr (fun m _ => h1 m), listNatSum_map_const,
          List.length_finRange, Nat.mul_one]
    have hsingleton : ∀ a : Fin N, ((List.finRange N).filter fun m => decide (m = a)).length = 1 := by
      intro a
      have hmap : ((List.finRange N).map Fin.val) = List.range N := list_map_val_finRange N
      have heq : ((List.finRange N).filter fun m => decide (m = a)).length =
          ((List.range N).filter fun x => decide (x = a.val)).length := by
        rw [← hmap, List.filter_map, List.length_map]
        apply congrArg List.length
        apply List.filter_congr
        intro m _
        dsimp only [Function.comp_def]
        dec_cases hm : m = a
        · rw [decide_eq_true hm, hm, decide_eq_true rfl]
        · have hv : m.val ≠ a.val := fun h => hm (Fin.ext h)
          rw [decide_eq_false hm, decide_eq_false hv]
      rw [heq, range_filter_eq_length N a.val a.isLt]
    rw [hsingleton p1.1, hsingleton p1.2] at hsum
    omega
  -- Explicit duplicate-free image `L_ov := (others.map (mkOrderedPair p1.1)) ++ (others.map (mkOrderedPair p1.2))`
  let L1 := others.map fun m => mkOrderedPair p1.1 m
  let L2 := others.map fun m => mkOrderedPair p1.2 m
  have hmk_inj : ∀ (u : Fin N) {m1 m2 : Fin N}, m1 ≠ u → m2 ≠ u →
      mkOrderedPair u m1 = mkOrderedPair u m2 → m1 = m2 := by
    intro u m1 m2 hm1 hm2 heq
    unfold mkOrderedPair at heq
    dec_cases c1 : u.val < m1.val <;> dec_cases c2 : u.val < m2.val
    · rw [if_pos c1, if_pos c2] at heq; exact (Prod.mk.inj heq).2
    · rw [if_pos c1, if_neg c2] at heq
      have h := Prod.mk.inj heq; exact absurd h.1.symm hm2
    · rw [if_neg c1, if_pos c2] at heq
      have h := Prod.mk.inj heq; exact absurd h.1 hm1
    · rw [if_neg c1, if_neg c2] at heq; exact (Prod.mk.inj heq).1
  have hL_nd : (L1 ++ L2).Nodup := by
    refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
    · exact nodup_map_of_inj hothers_nd fun m1 hm1 m2 hm2 heq =>
        hmk_inj p1.1 (of_decide_eq_true (List.mem_filter.mp hm1).2).1
          (of_decide_eq_true (List.mem_filter.mp hm2).2).1 heq
    · exact nodup_map_of_inj hothers_nd fun m1 hm1 m2 hm2 heq =>
        hmk_inj p1.2 (of_decide_eq_true (List.mem_filter.mp hm1).2).2
          (of_decide_eq_true (List.mem_filter.mp hm2).2).2 heq
    · intro x hx y hy heq
      obtain ⟨m1, hm1, rfl⟩ := List.mem_map.mp hx
      obtain ⟨m2, hm2, rfl⟩ := List.mem_map.mp hy
      have h1 := of_decide_eq_true (List.mem_filter.mp hm1).2
      have h2 := of_decide_eq_true (List.mem_filter.mp hm2).2
      unfold mkOrderedPair at heq
      dec_cases c1 : p1.1.val < m1.val <;> dec_cases c2 : p1.2.val < m2.val
      · rw [if_pos c1, if_pos c2] at heq; exact hne1 (Prod.mk.inj heq).1
      · rw [if_pos c1, if_neg c2] at heq; exact h2.1 (Prod.mk.inj heq).1.symm
      · rw [if_neg c1, if_pos c2] at heq; exact h1.2 (Prod.mk.inj heq).1
      · rw [if_neg c1, if_neg c2] at heq; exact hne1 (Prod.mk.inj heq).2
  have hiff : ∀ p2, p2 ∈ (pairsLt N).filter (pairOverlap p1) ↔ p2 ∈ L1 ++ L2 := by
    intro p2
    constructor
    · intro hp2
      have hmem := (List.mem_filter.mp hp2).1
      have hov := of_decide_eq_true (List.mem_filter.mp hp2).2
      have hlt2 : p2.1.val < p2.2.val := (mem_pairsLt_iff p2).mp hmem
      have hne2 : p2.1 ≠ p2.2 := fun h => by have := congrArg Fin.val h; omega
      rcases hov.2 with h | h | h | h
      · -- `p1.1 = p2.1`, so `p2.2 ≠ p1.1` and `p2.2 ≠ p1.2` (else `p1 = p2`)
        have hm2_1 : p2.2 ≠ p1.1 := by rw [h]; exact Ne.symm hne2
        have hm2_2 : p2.2 ≠ p1.2 := fun heq => hov.1 (Prod.ext h heq.symm)
        have hmo : p2.2 ∈ others :=
          List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ⟨hm2_1, hm2_2⟩⟩
        have hmk : mkOrderedPair p1.1 p2.2 = p2 := by
          unfold mkOrderedPair; rw [h, if_pos hlt2]
        exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨p2.2, hmo, hmk⟩))
      · -- `p1.1 = p2.2`, so `p2.1 < p1.1 < p1.2`
        have hm1_1 : p2.1 ≠ p1.1 := by rw [h]; exact hne2
        have hm1_2 : p2.1 ≠ p1.2 := fun heq => by have := congrArg Fin.val heq; rw [h] at hlt1; omega
        have hmo : p2.1 ∈ others :=
          List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ⟨hm1_1, hm1_2⟩⟩
        have hmk : mkOrderedPair p1.1 p2.1 = p2 := by
          unfold mkOrderedPair; rw [h, if_neg (by omega)]
        exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨p2.1, hmo, hmk⟩))
      · -- `p1.2 = p2.1`, so `p1.1 < p1.2 < p2.2`
        have hm2_1 : p2.2 ≠ p1.1 := fun heq => by have := congrArg Fin.val heq; rw [h] at hlt1; omega
        have hm2_2 : p2.2 ≠ p1.2 := by rw [h]; exact Ne.symm hne2
        have hmo : p2.2 ∈ others :=
          List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ⟨hm2_1, hm2_2⟩⟩
        have hmk : mkOrderedPair p1.2 p2.2 = p2 := by
          unfold mkOrderedPair; rw [h, if_pos hlt2]
        exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨p2.2, hmo, hmk⟩))
      · -- `p1.2 = p2.2`, so `p2.1 ≠ p1.2` and `p2.1 ≠ p1.1` (else `p1 = p2`)
        have hm1_1 : p2.1 ≠ p1.1 := fun heq => hov.1 (Prod.ext heq.symm h)
        have hm1_2 : p2.1 ≠ p1.2 := by rw [h]; exact hne2
        have hmo : p2.1 ∈ others :=
          List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ⟨hm1_1, hm1_2⟩⟩
        have hmk : mkOrderedPair p1.2 p2.1 = p2 := by
          unfold mkOrderedPair; rw [h, if_neg (by omega)]
        exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨p2.1, hmo, hmk⟩))
    · intro hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h1
        have hmo := of_decide_eq_true (List.mem_filter.mp hm).2
        refine List.mem_filter.mpr ⟨mkOrderedPair_mem (Ne.symm hmo.1), decide_eq_true ⟨?_, ?_⟩⟩
        · intro heq
          unfold mkOrderedPair at heq
          dec_cases c : p1.1.val < m.val
          · rw [if_pos c] at heq; exact hmo.2 (Prod.mk.inj heq).2.symm
          · rw [if_neg c] at heq; exact hmo.1 (Prod.mk.inj heq).1.symm
        · unfold mkOrderedPair
          dec_cases c : p1.1.val < m.val
          · rw [if_pos c]; exact Or.inl rfl
          · rw [if_neg c]; exact Or.inr (Or.inl rfl)
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h2
        have hmo := of_decide_eq_true (List.mem_filter.mp hm).2
        refine List.mem_filter.mpr ⟨mkOrderedPair_mem (Ne.symm hmo.2), decide_eq_true ⟨?_, ?_⟩⟩
        · intro heq
          unfold mkOrderedPair at heq
          dec_cases c : p1.2.val < m.val
          · rw [if_pos c] at heq; exact hne1 (Prod.mk.inj heq).1
          · rw [if_neg c] at heq; exact hmo.1 (Prod.mk.inj heq).1.symm
        · unfold mkOrderedPair
          dec_cases c : p1.2.val < m.val
          · rw [if_pos c]; exact Or.inr (Or.inr (Or.inl rfl))
          · rw [if_neg c]; exact Or.inr (Or.inr (Or.inr rfl))
  have hsum := sum_eq_of_nodup_mem_iff (fun _ => 1)
    ((pairsLt N).filter (pairOverlap p1)) (L1 ++ L2)
    (List.Pairwise.filter _ (nodup_pairsLt N)) hL_nd hiff
  dsimp only [L1, L2] at hsum
  simp only [listNatSum_map_const, Nat.mul_one, List.length_append, List.length_map, hothers_len] at hsum
  omega

/-- **`DER-15033` Part 4 (Exact variance of relation count & ordering fraction over uniform `S_N × S_N`):**
For every `N ≥ 2`:
- `Var(C_N) = N * (N - 1) * (2 * N + 5) / 72`, and
- `Var(R_N) = (2 * N + 5) / (18 * N * (N - 1))` (matching the `M → ∞` limit of `DER-15032`). -/
theorem random2d_exact_variance (N : Nat) (hN : 2 ≤ N) :
    varPermRelCount N = natToQ N * natToQ (N - 1) * (2 * natToQ N + 5) / 72 ∧
    varPermOrderingFrac N = (2 * natToQ N + 5) / (18 * natToQ N * natToQ (N - 1)) := by
  -- Compute `36 * ∑_{(σ,τ)} C_N(σ,τ)^2` cleanly by double sum over `p1, p2 ∈ pairsLt N`!
  have hsq_expand : ∀ p : Perm N × Perm N,
      permRelCount p.1 p.2 * permRelCount p.1 p.2 =
      ((pairsLt N).map fun p1 =>
        ((pairsLt N).map fun p2 =>
          if permPairComparable p.1 p.2 p1.1 p1.2 && permPairComparable p.1 p.2 p2.1 p2.2
          then 1 else 0).sum).sum := by
    intro p
    have hc : permRelCount p.1 p.2 =
        ((pairsLt N).map fun q => if permPairComparable p.1 p.2 q.1 q.2 then 1 else 0).sum :=
      list_filter_length_eq_sum (pairsLt N) (fun q => permPairComparable p.1 p.2 q.1 q.2)
    rw [hc]
    have hmul : ∀ (l1 l2 : List (Fin N × Fin N)) (f g : Fin N × Fin N → Bool),
        (l1.map fun a => if f a then 1 else 0).sum * (l2.map fun b => if g b then 1 else 0).sum =
        (l1.map fun a => (l2.map fun b => if f a && g b then 1 else 0).sum).sum := by
      intro l1 l2 f g
      rw [← listNatSum_map_mul_right]
      apply listNatSum_map_congr
      intro a _
      cases f a with
      | false =>
        simp only [Bool.false_and, ↓reduceIte, Nat.zero_mul]
        symm; simpa [Nat.mul_zero] using listNatSum_map_const 0 l2
      | true =>
        simp only [Bool.true_and, ↓reduceIte, Nat.one_mul]
    exact hmul (pairsLt N) (pairsLt N)
      (fun q => permPairComparable p.1 p.2 q.1 q.2)
      (fun q => permPairComparable p.1 p.2 q.1 q.2)
  have hdouble_swap :
      ((allPermPairs N).map fun p => permRelCount p.1 p.2 * permRelCount p.1 p.2).sum =
      ((pairsLt N).map fun p1 =>
        ((pairsLt N).map fun p2 =>
          ((allPermPairs N).map fun p =>
            if permPairComparable p.1 p.2 p1.1 p1.2 && permPairComparable p.1 p.2 p2.1 p2.2
            then 1 else 0).sum).sum).sum := by
    rw [listNatSum_map_congr (fun p _ => hsq_expand p), listNatSum_swap]
    apply listNatSum_map_congr
    intro p1 _
    exact listNatSum_swap (allPermPairs N) (pairsLt N) _
  -- Evaluate `36 * inner(p1)` for each fixed `p1 ∈ pairsLt N`!
  -- Each `p2 ∈ pairsLt N` is in exactly one of: `p2 = p1` (value `18 F`), `pairOverlap p1 p2` (value `10 F`),
  -- or `pairDisjoint p1 p2` (value `9 F`), where `F = fact N * fact N`.
  have hinner_36 : ∀ p1 ∈ pairsLt N,
      36 * ((pairsLt N).map fun p2 =>
        ((allPermPairs N).map fun p =>
          if permPairComparable p.1 p.2 p1.1 p1.2 && permPairComparable p.1 p.2 p2.1 p2.2
          then 1 else 0).sum).sum =
      (18 * 1 + 10 * (2 * (N - 2)) + 9 * ((pairsLt N).length - 1 - 2 * (N - 2))) *
        (fact N * fact N) := by
    intro p1 hp1
    have hlt1 : p1.1.val < p1.2.val := (mem_pairsLt_iff p1).mp hp1
    have hne1 : p1.1 ≠ p1.2 := fun h => by have := congrArg Fin.val h; omega
    -- Pointwise value of `36 * pairSum(p1, p2)`
    have hpt36 : ∀ p2 ∈ pairsLt N,
        36 * ((allPermPairs N).map fun p =>
          if permPairComparable p.1 p.2 p1.1 p1.2 && permPairComparable p.1 p.2 p2.1 p2.2
          then 1 else 0).sum =
        ((if decide (p2 = p1) then 18 else 0) +
         (if pairOverlap p1 p2 then 10 else 0) +
         (if pairDisjoint p1 p2 then 9 else 0)) * (fact N * fact N) := by
      intro p2 hp2
      have hlt2 : p2.1.val < p2.2.val := (mem_pairsLt_iff p2).mp hp2
      have hne2 : p2.1 ≠ p2.2 := fun h => by have := congrArg Fin.val h; omega
      dec_cases heq : p2 = p1
      · subst heq
        have hov : pairOverlap p2 p2 = false := by unfold pairOverlap; simp
        have hdj : pairDisjoint p2 p2 = false := by unfold pairDisjoint; simp
        rw [decide_eq_true rfl, hov, hdj]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hand : ∀ p : Perm N × Perm N,
            (if permPairComparable p.1 p.2 p2.1 p2.2 && permPairComparable p.1 p.2 p2.1 p2.2 then 1 else 0) =
            (if permPairComparable p.1 p.2 p2.1 p2.2 then 1 else 0) := by
          intro p; cases permPairComparable p.1 p.2 p2.1 p2.2 <;> rfl
        rw [listNatSum_map_congr (fun p _ => hand p)]
        have hhalf := perm_pair_comparability_half hne1
        rw [list_filter_length_eq_sum] at hhalf
        omega
      · dec_cases hov : p1.1 = p2.1 ∨ p1.1 = p2.2 ∨ p1.2 = p2.1 ∨ p1.2 = p2.2
        · have hovT : pairOverlap p1 p2 = true := decide_eq_true ⟨Ne.symm heq, hov⟩
          have hdjF : pairDisjoint p1 p2 = false := by
            unfold pairDisjoint
            apply decide_eq_false
            rintro ⟨a, b, c, d⟩
            rcases hov with h | h | h | h
            · exact a h
            · exact b h
            · exact c h
            · exact d h
          rw [decide_eq_false heq, hovT, hdjF]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero]
          -- All 4 overlap orientations reduce to `perm_triple_overlap_five_eighteenths`!
          have h18 : 18 * ((allPermPairs N).map fun p =>
              if permPairComparable p.1 p.2 p1.1 p1.2 && permPairComparable p.1 p.2 p2.1 p2.2
              then 1 else 0).sum = 5 * (fact N * fact N) := by
            rcases hov with h | h | h | h
            · rw [← h]
              have hab : p1.2 ≠ p2.2 := fun e => heq (Prod.ext h.symm e.symm)
              exact perm_triple_overlap_five_eighteenths hne1 (h ▸ hne2) hab
            · have hab : p1.2 ≠ p2.1 := fun e => by have := congrArg Fin.val e; rw [h] at hlt1; omega
              have hsym : ∀ p : Perm N × Perm N,
                  permPairComparable p.1 p.2 p2.1 p2.2 = permPairComparable p.1 p.2 p1.1 p2.1 := by
                intro p; rw [← h, permPairComparable_symm]
              rw [listNatSum_map_congr (fun p _ => by rw [hsym p])]
              exact perm_triple_overlap_five_eighteenths hne1 (h ▸ Ne.symm hne2) hab
            · have hab : p1.1 ≠ p2.2 := fun e => by have := congrArg Fin.val e; rw [h] at hlt1; omega
              have hsym : ∀ p : Perm N × Perm N,
                  permPairComparable p.1 p.2 p1.1 p1.2 = permPairComparable p.1 p.2 p1.2 p1.1 :=
                fun p => permPairComparable_symm p.1 p.2 p1.1 p1.2
              rw [listNatSum_map_congr (fun p _ => by rw [hsym p, h])]
              exact perm_triple_overlap_five_eighteenths (h ▸ Ne.symm hne1) hne2 hab
            · have hab : p1.1 ≠ p2.1 := fun e => heq (Prod.ext e.symm h.symm)
              have hsym : ∀ p : Perm N × Perm N,
                  permPairComparable p.1 p.2 p1.1 p1.2 = permPairComparable p.1 p.2 p1.2 p1.1 ∧
                  permPairComparable p.1 p.2 p2.1 p2.2 = permPairComparable p.1 p.2 p1.2 p2.1 := by
                intro p; exact ⟨permPairComparable_symm _ _ _ _, by rw [← h, permPairComparable_symm]⟩
              rw [listNatSum_map_congr (fun p _ => by rw [(hsym p).1, (hsym p).2])]
              exact perm_triple_overlap_five_eighteenths (Ne.symm hne1) (h ▸ Ne.symm hne2) hab
          omega
        · have hdj : p1.1 ≠ p2.1 ∧ p1.1 ≠ p2.2 ∧ p1.2 ≠ p2.1 ∧ p1.2 ≠ p2.2 := by
            refine ⟨fun h => hov (Or.inl h), fun h => hov (Or.inr (Or.inl h)),
              fun h => hov (Or.inr (Or.inr (Or.inl h))), fun h => hov (Or.inr (Or.inr (Or.inr h)))⟩
          have hovF : pairOverlap p1 p2 = false := by
            unfold pairOverlap; apply decide_eq_false; rintro ⟨_, h⟩; exact hov h
          have hdjT : pairDisjoint p1 p2 = true := decide_eq_true hdj
          rw [decide_eq_false heq, hovF, hdjT]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          have h4 := perm_disjoint_pair_quarter hne1 hne2 hdj.1 hdj.2.1 hdj.2.2.1 hdj.2.2.2
          omega
    rw [← listNatSum_map_mul_left, listNatSum_map_congr hpt36, listNatSum_map_mul_right]
    congr 1
    rw [listNatSum_map_add, listNatSum_map_add]
    -- Count `= p1` (is 1), `overlap` (is `2(N-2)`), `disjoint` (is `len - 1 - 2(N-2)`)
    have hc_eq : ((pairsLt N).map fun p2 => if decide (p2 = p1) then 1 else 0).sum = 1 := by
      have hiff : ∀ p2, p2 ∈ (pairsLt N).filter (fun p2 => decide (p2 = p1)) ↔ p2 ∈ [p1] := by
        intro p2
        constructor
        · intro hm; have := of_decide_eq_true (List.mem_filter.mp hm).2; subst this; exact List.mem_cons_self
        · intro hm; rcases List.mem_cons.mp hm with rfl | hnil
          · exact List.mem_filter.mpr ⟨hp1, decide_eq_true rfl⟩
          · cases hnil
      rw [← list_filter_length_eq_sum]
      have h1 := sum_eq_of_nodup_mem_iff (fun _ => 1)
        ((pairsLt N).filter fun p2 => decide (p2 = p1)) [p1]
        (List.Pairwise.filter _ (nodup_pairsLt N)) (List.pairwise_singleton _ _) hiff
      simp only [listNatSum_map_const, Nat.mul_one, List.length_singleton] at h1
      exact h1
    have hc_ov : ((pairsLt N).map fun p2 => if pairOverlap p1 p2 then 1 else 0).sum = 2 * (N - 2) := by
      rw [← list_filter_length_eq_sum]
      exact count_overlap_for_fixed_pair hp1
    have hc_part :
        ((pairsLt N).map fun p2 => if decide (p2 = p1) then 1 else 0).sum +
        ((pairsLt N).map fun p2 => if pairOverlap p1 p2 then 1 else 0).sum +
        ((pairsLt N).map fun p2 => if pairDisjoint p1 p2 then 1 else 0).sum = (pairsLt N).length := by
      rw [← listNatSum_map_add, ← listNatSum_map_add]
      have h1 : ∀ p2 : Fin N × Fin N,
          (if decide (p2 = p1) then 1 else 0) +
          (if pairOverlap p1 p2 then 1 else 0) +
          (if pairDisjoint p1 p2 then 1 else 0) = 1 := by
        intro p2
        unfold pairOverlap pairDisjoint
        dec_cases heq : p2 = p1
        · subst heq; simp
        · dec_cases hov : p1.1 = p2.1 ∨ p1.1 = p2.2 ∨ p1.2 = p2.1 ∨ p1.2 = p2.2
          · have h1 : decide (p1 ≠ p2 ∧ (p1.1 = p2.1 ∨ p1.1 = p2.2 ∨ p1.2 = p2.1 ∨ p1.2 = p2.2)) = true :=
              decide_eq_true ⟨Ne.symm heq, hov⟩
            have h2 : decide (p1.1 ≠ p2.1 ∧ p1.1 ≠ p2.2 ∧ p1.2 ≠ p2.1 ∧ p1.2 ≠ p2.2) = false := by
              apply decide_eq_false; rintro ⟨a, b, c, d⟩; rcases hov with h | h | h | h <;> contradiction
            rw [decide_eq_false heq, h1, h2]; rfl
          · have h1 : decide (p1 ≠ p2 ∧ (p1.1 = p2.1 ∨ p1.1 = p2.2 ∨ p1.2 = p2.1 ∨ p1.2 = p2.2)) = false := by
              apply decide_eq_false; rintro ⟨_, h⟩; exact hov h
            have h2 : decide (p1.1 ≠ p2.1 ∧ p1.1 ≠ p2.2 ∧ p1.2 ≠ p2.1 ∧ p1.2 ≠ p2.2) = true :=
              decide_eq_true ⟨fun h => hov (Or.inl h), fun h => hov (Or.inr (Or.inl h)),
                fun h => hov (Or.inr (Or.inr (Or.inl h))), fun h => hov (Or.inr (Or.inr (Or.inr h)))⟩
            rw [decide_eq_false heq, h1, h2]; rfl
      rw [listNatSum_map_congr (fun p2 _ => h1 p2), listNatSum_map_const, Nat.mul_one]
    have hc_dj : ((pairsLt N).map fun p2 => if pairDisjoint p1 p2 then 1 else 0).sum =
        (pairsLt N).length - 1 - 2 * (N - 2) := by omega
    have hmul_c : ∀ (c : Nat) (P : Fin N × Fin N → Bool),
        ((pairsLt N).map fun p2 => if P p2 then c else 0).sum =
        c * ((pairsLt N).map fun p2 => if P p2 then 1 else 0).sum := by
      intro c P
      rw [← listNatSum_map_mul_left]
      apply listNatSum_map_congr
      intro p2 _; cases P p2 <;> simp
    rw [hmul_c 18, hmul_c 10, hmul_c 9, hc_eq, hc_ov, hc_dj]
  -- Now sum `36 * inner(p1)` over `p1 ∈ pairsLt N` and clear the factor `2` in `(pairsLt N).length = N(N-1)/2`!
  have h144 :
      144 * ((allPermPairs N).map fun p => permRelCount p.1 p.2 * permRelCount p.1 p.2).sum =
      (9 * (N * (N - 1)) * (N * (N - 1)) + 2 * N * (N - 1) * (2 * N + 5)) * (fact N * fact N) := by
    have h36 :
        36 * ((allPermPairs N).map fun p => permRelCount p.1 p.2 * permRelCount p.1 p.2).sum =
        (pairsLt N).length * (18 * 1 + 10 * (2 * (N - 2)) + 9 * ((pairsLt N).length - 1 - 2 * (N - 2))) *
          (fact N * fact N) := by
      rw [hdouble_swap, ← listNatSum_map_mul_left, listNatSum_map_congr hinner_36,
          listNatSum_map_const, Nat.mul_assoc]
    have hplen := two_mul_pairsLt_length N
    have hle_sub : 1 + 2 * (N - 2) ≤ (pairsLt N).length := by
      have : 2 * (1 + 2 * (N - 2)) ≤ 2 * (pairsLt N).length := by
        rw [hplen]
        obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
        simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 from by omega]
        have hk : k ≤ k * k := by
          cases k with
          | zero => omega
          | succ j => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos j)
        have hprod : (k + 2) * (k + 1) = k * k + 3 * k + 2 := by
          simp only [Nat.add_mul, Nat.mul_add]; omega
        omega
      omega
    have h144_step :
        144 * ((allPermPairs N).map fun p => permRelCount p.1 p.2 * permRelCount p.1 p.2).sum =
        (2 * (pairsLt N).length) *
          (2 * (18 * 1 + 10 * (2 * (N - 2)) + 9 * ((pairsLt N).length - 1 - 2 * (N - 2)))) *
          (fact N * fact N) := by
      calc 144 * ((allPermPairs N).map fun p => permRelCount p.1 p.2 * permRelCount p.1 p.2).sum
        _ = 4 * (36 * ((allPermPairs N).map fun p => permRelCount p.1 p.2 * permRelCount p.1 p.2).sum) := by omega
        _ = 4 * ((pairsLt N).length * (18 * 1 + 10 * (2 * (N - 2)) +
              9 * ((pairsLt N).length - 1 - 2 * (N - 2))) * (fact N * fact N)) := by rw [h36]
        _ = _ := by
            generalize (pairsLt N).length = P
            generalize (18 * 1 + 10 * (2 * (N - 2)) + 9 * (P - 1 - 2 * (N - 2))) = Q'
            generalize fact N * fact N = F
            have c4 : 4 = 2 * 2 := rfl
            rw [c4]
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [h144_step]
    congr 1
    have hinner2 :
        2 * (18 * 1 + 10 * (2 * (N - 2)) + 9 * ((pairsLt N).length - 1 - 2 * (N - 2))) =
        9 * (N * (N - 1)) + 2 * (2 * N + 5) := by
      omega
    rw [hplen, hinner2, Nat.mul_add, Nat.mul_assoc 2 N (N - 1)]
    generalize N * (N - 1) = NN
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  -- Convert to `Q` and compute `Var(C_N)` and `Var(R_N)`!
  have hf_ne : natToQ (fact N * fact N) ≠ 0 :=
    natToQ_ne_zero (Nat.mul_pos (fact_pos N) (fact_pos N))
  have hN_ne : natToQ N ≠ 0 := natToQ_ne_zero (by omega)
  have hNm1_ne : natToQ (N - 1) ≠ 0 := natToQ_ne_zero (by omega)
  have hNN_ne : natToQ N * natToQ (N - 1) ≠ 0 := Q.mul_ne_zero hN_ne hNm1_ne
  have hNN2_ne : (natToQ N * natToQ (N - 1)) * (natToQ N * natToQ (N - 1)) ≠ 0 :=
    Q.mul_ne_zero hNN_ne hNN_ne
  have hmean := (random2d_expected_relCount_and_frac N hN).1
  have hmsq : meanSqPermRelCount N =
      (natToQ N * natToQ (N - 1) / 4) * (natToQ N * natToQ (N - 1) / 4) +
      natToQ N * natToQ (N - 1) * (2 * natToQ N + 5) / 72 := by
    unfold meanSqPermRelCount
    rw [Q.div_eq_iff hf_ne]
    apply q_mul_cancel_left (by decide : (144 : Q) ≠ 0)
    have hq := congrArg natToQ h144
    have c144 : natToQ 144 = 144 := rfl
    have c9 : natToQ 9 = 9 := rfl
    have c2 : natToQ 2 = 2 := rfl
    have c5 : natToQ 5 = 5 := rfl
    simp only [natToQ_add, natToQ_mul, c144, c9, c2, c5] at hq
    rw [hq]
    have h144_4 : (144 : Q) * ((natToQ N * natToQ (N - 1) / 4) * (natToQ N * natToQ (N - 1) / 4)) =
        9 * (natToQ N * natToQ (N - 1)) * (natToQ N * natToQ (N - 1)) := by
      have c : (144 : Q) = 9 * (4 * 4) := rfl
      rw [c]
      calc 9 * (4 * 4) * (natToQ N * natToQ (N - 1) / 4 * (natToQ N * natToQ (N - 1) / 4))
        _ = 9 * ((natToQ N * natToQ (N - 1) / 4 * 4) * (natToQ N * natToQ (N - 1) / 4 * 4)) := by
            generalize natToQ N * natToQ (N - 1) / 4 = M; rat_ring
        _ = 9 * (natToQ N * natToQ (N - 1)) * (natToQ N * natToQ (N - 1)) := by
            rw [Q.div_mul_cancel (by decide : (4 : Q) ≠ 0)]; rat_ring
    have h144_72 : (144 : Q) * (natToQ N * natToQ (N - 1) * (2 * natToQ N + 5) / 72) =
        2 * natToQ N * natToQ (N - 1) * (2 * natToQ N + 5) := by
      have c : (144 : Q) = 2 * 72 := rfl
      rw [c, Q.mul_assoc, Q.mul_div_cancel (by decide : (72 : Q) ≠ 0)]
      generalize natToQ N = QN; generalize natToQ (N - 1) = QN1; rat_ring
    calc (9 * (natToQ N * natToQ (N - 1)) * (natToQ N * natToQ (N - 1)) +
          2 * natToQ N * natToQ (N - 1) * (2 * natToQ N + 5)) * (natToQ (fact N) * natToQ (fact N))
      _ = (144 * ((natToQ N * natToQ (N - 1) / 4) * (natToQ N * natToQ (N - 1) / 4)) +
           144 * (natToQ N * natToQ (N - 1) * (2 * natToQ N + 5) / 72)) *
          (natToQ (fact N) * natToQ (fact N)) := by
          rw [h144_4, h144_72]
      _ = 144 * (((natToQ N * natToQ (N - 1) / 4) * (natToQ N * natToQ (N - 1) / 4) +
          natToQ N * natToQ (N - 1) * (2 * natToQ N + 5) / 72) *
          (natToQ (fact N) * natToQ (fact N))) := by
          generalize (natToQ N * natToQ (N - 1) / 4) * (natToQ N * natToQ (N - 1) / 4) = A
          generalize natToQ N * natToQ (N - 1) * (2 * natToQ N + 5) / 72 = B
          generalize natToQ (fact N) * natToQ (fact N) = F; rat_ring
  have hvarC : varPermRelCount N = natToQ N * natToQ (N - 1) * (2 * natToQ N + 5) / 72 := by
    unfold varPermRelCount
    rw [hmsq, hmean]
    generalize natToQ N * natToQ (N - 1) / 4 = M
    generalize natToQ N * natToQ (N - 1) * (2 * natToQ N + 5) / 72 = V
    rat_ring
  refine ⟨hvarC, ?_⟩
  unfold varPermOrderingFrac
  rw [hvarC, Q.div_eq_iff hNN2_ne]
  have h18_ne : (18 : Q) * natToQ N * natToQ (N - 1) ≠ 0 :=
    Q.mul_ne_zero (Q.mul_ne_zero (by decide) hN_ne) hNm1_ne
  apply q_mul_cancel_left (by decide : (18 : Q) ≠ 0)
  have hl : (18 : Q) * (4 * (natToQ N * natToQ (N - 1) * (2 * natToQ N + 5) / 72)) =
      natToQ N * natToQ (N - 1) * (2 * natToQ N + 5) := by
    have c : (18 : Q) * 4 = 72 := rfl
    rw [← Q.mul_assoc, c, Q.mul_div_cancel (by decide : (72 : Q) ≠ 0)]
  rw [hl]
  calc natToQ N * natToQ (N - 1) * (2 * natToQ N + 5)
    _ = ((2 * natToQ N + 5) / (18 * natToQ N * natToQ (N - 1)) * (18 * natToQ N * natToQ (N - 1))) *
          (natToQ N * natToQ (N - 1)) := by
        rw [Q.div_mul_cancel h18_ne, Q.mul_comm]
    _ = 18 * ((2 * natToQ N + 5) / (18 * natToQ N * natToQ (N - 1)) *
          (natToQ N * natToQ (N - 1) * (natToQ N * natToQ (N - 1)))) := by
        generalize (2 * natToQ N + 5) / (18 * natToQ N * natToQ (N - 1)) = W
        generalize natToQ N = QN; generalize natToQ (N - 1) = QN1; rat_ring

/-! ## 5. Dependency Audit (`#print axioms`) -/

#print axioms finite_boost_closed_subset_origin
#print axioms expanding_u_ray_box_escape
#print axioms inverse_boost_v_ray_box_escape
#print axioms contracting_null_ray_countermodel
#print axioms lattice_one_step_not_integer_multiple
#print axioms threeFifths_iter_unit_timelike_exact
#print axioms meanR_eq_pGrid
#print axioms grid_moments_concrete_witnesses
#print axioms pGrid_square_bias_bound
#print axioms meanSqR_eq_pGrid_sq_add_varGrid
#print axioms varGrid_uniform_bounds
#print axioms varGrid_sharp_at_N2
#print axioms tailFrac_chebyshev_bound
#print axioms boost_pushforward_preserves_tuple_hatR
#print axioms boosted_grid_resampling_and_collapse
#print axioms boost_preserves_rank_pairs
#print axioms nullRescale_preserves_rank_pairs
#print axioms relabel_bijection_preserves_relCount_and_dist
#print axioms perm_pair_comparability_half
#print axioms random2d_expected_relCount_and_frac
#print axioms random2d_exact_variance

end WitnessedDifference.LorentzSprinklingObstruction
