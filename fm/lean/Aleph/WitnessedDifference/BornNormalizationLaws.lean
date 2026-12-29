import WitnessedDifference.ConditionalCoordinateLift
import Aleph.«1.1.0.0.161.ShadowPhaseBlindDescent»

/-!
# Born normalization laws, the finite l1 defect, Hadamard mixing and the trace form

Sources (read only, reconstructed here, not copied):
* TFQM `dag/derivations/08_l1_to_l2/sources/qm_020_born_normalization_and_conditional_hilbert_lift.md`:
  Theorem 1 (the "Lean also proves" laws: support, order, unit interval, idempotence, scaling),
  Theorem 2a (local and global l1 additivity defect, natural-power identity, witness-root strict
  step for `p >= 2`), Theorem 7 (parametric `x y != 0` Hadamard witness: imbalance, flip distance,
  branch distances summing to one) and the 2026-10-20 supplement (Frobenius trace form on
  `Herm_2(Q(i))`, rank-one Born pairing).
* TFQM `lean4/BornRedundancy.lean` (`normalize_*`, `D1_*`) and
  `lean4/U1ChebyshevCauchyBridge.lean` (`HermitianMat2Qi`), which use Mathlib; this file is core
  Lean only. The module `PaperQF002.L010_01_BornRedundancy` cited by the paper was not found.

Reuse: the unit-sum law is `ConditionalCoordinateLift.normalized_total` (DER-9154); finite sums
are `ShadowPhaseBlindDescent.lsum` (DER-263); rationals are the constructive quotient `Q`.

Carriers: Theorem 1 and the representation theorem work over `Q`. Theorem 2a, Theorem 7 and the
rank-one identity work over `Int`, with denominators cleared: each rational identity `a/b = c/d`
appears as `a * d = c * b` together with positivity of the denominators.

Scope fence: these are finite bookkeeping identities. Nothing here derives the Born rule, the
Hilbert lift, unitary dynamics, real `p > 1` norms (Theorem 2b) or a Gleason-type uniqueness.
AuthorityEffect: None.
-/

namespace WitnessedDifference.BornNormalizationLaws

open WitnessedDifference.FiniteHermitianization
open WitnessedDifference.ConditionalCoordinateLift (sectorTotal normalized_total)
open WitnessedDifference.ShadowPhaseBlindDescent (lsum)

/-! ## Theorem 1: direct normalization of finite rational sector weights -/

/-- Direct normalization `w_i / sum_j w_j` over a declared finite index list. -/
def normalizedWeight {I : Type} (indices : List I) (w : I → Q) (i : I) : Q :=
  w i / sectorTotal indices w

/-- The total over the empty list is zero. -/
theorem total_nil {I : Type} (w : I → Q) : sectorTotal ([] : List I) w = 0 := rfl

/-- The total over `i :: L` is `w i` plus the total over `L`. -/
theorem total_cons {I : Type} (i : I) (L : List I) (w : I → Q) :
    sectorTotal (i :: L) w = w i + sectorTotal L w := rfl

/-- The normalized weights have total one whenever the raw total is nonzero. -/
theorem normalized_unit_sum {I : Type} (indices : List I) (w : I → Q)
    (nonzero : sectorTotal indices w ≠ 0) :
    sectorTotal indices (normalizedWeight indices w) = 1 :=
  normalized_total indices w nonzero

/-- Normalizing an already normalized profile changes nothing. -/
theorem normalize_idempotent {I : Type} (indices : List I) (w : I → Q)
    (nonzero : sectorTotal indices w ≠ 0) (i : I) :
    normalizedWeight indices (normalizedWeight indices w) i = normalizedWeight indices w i := by
  show normalizedWeight indices w i / sectorTotal indices (normalizedWeight indices w) = _
  rw [normalized_unit_sum indices w nonzero, Q.div_one]

/-- Scaling every weight by `a` scales the total by `a`. -/
theorem total_scale {I : Type} (indices : List I) (w : I → Q) (a : Q) :
    sectorTotal indices (fun j => a * w j) = a * sectorTotal indices w := by
  induction indices with
  | nil => exact (Q.mul_zero a).symm
  | cons i L ih => rw [total_cons, total_cons, ih, Q.mul_add]

/-- Multiplying every weight by the same nonzero rational leaves the normalized profile unchanged. -/
theorem normalize_scale_invariant {I : Type} (indices : List I) (w : I → Q) (a : Q)
    (ha : a ≠ 0) (nonzero : sectorTotal indices w ≠ 0) (i : I) :
    normalizedWeight indices (fun j => a * w j) i = normalizedWeight indices w i := by
  unfold normalizedWeight
  rw [total_scale, Q.div_eq_iff (Q.mul_ne_zero ha nonzero)]
  calc a * w i = a * (w i / sectorTotal indices w * sectorTotal indices w) := by
          rw [Q.div_mul_cancel nonzero]
    _ = w i / sectorTotal indices w * (a * sectorTotal indices w) := by rat_ring

/-- With a nonzero total, a sector has normalized weight zero exactly when its raw weight is zero. -/
theorem normalize_zero_iff {I : Type} (indices : List I) (w : I → Q)
    (nonzero : sectorTotal indices w ≠ 0) (i : I) :
    normalizedWeight indices w i = 0 ↔ w i = 0 := by
  unfold normalizedWeight
  rw [Q.div_eq_iff nonzero, Q.zero_mul]

/-- On `Q`, `a < b` exactly when not `b <= a`. -/
theorem lt_iff_not_le (a b : Q) : a < b ↔ ¬ b ≤ a := by
  induction a using Quotient.ind
  induction b using Quotient.ind
  rename_i a b
  change a.num * b.den < b.num * a.den ↔ ¬ b.num * a.den ≤ a.num * b.den
  exact Int.not_le.symm

/-- Multiplying both sides by a positive rational preserves and reflects `<=`. -/
theorem mul_le_mul_right_pos {a b c : Q} (hc : 0 < c) : a * c ≤ b * c ↔ a ≤ b := by
  constructor
  · intro h; exact Q.le_of_mul_le_mul_right h hc
  · intro h
    rw [Q.le_iff_sub_nonneg] at h ⊢
    rw [← Q.sub_mul]
    exact Q.mul_nonneg h (Q.le_iff_sub_nonneg 0 c |>.mpr (by
      rw [Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]; exact (lt_iff_not_le 0 c).mp hc |> fun hn =>
        match ConstructiveRationalHost.le_total 0 c with
        | .inl h0 => h0
        | .inr h1 => absurd h1 hn))

/-- With a positive total, normalization preserves the weak order between any two sectors. -/
theorem normalize_le_iff {I : Type} (indices : List I) (w : I → Q)
    (positive : 0 < sectorTotal indices w) (i j : I) :
    normalizedWeight indices w i ≤ normalizedWeight indices w j ↔ w i ≤ w j := by
  unfold normalizedWeight
  rw [Q.div_def, Q.div_def]
  exact mul_le_mul_right_pos (Q.inv_pos.mpr positive)

/-- With a positive total, normalization preserves strict order between any two sectors. -/
theorem normalize_lt_iff {I : Type} (indices : List I) (w : I → Q)
    (positive : 0 < sectorTotal indices w) (i j : I) :
    normalizedWeight indices w i < normalizedWeight indices w j ↔ w i < w j := by
  rw [lt_iff_not_le, lt_iff_not_le, normalize_le_iff indices w positive]

/-- With a positive total, two sectors tie after normalization exactly when their raw weights tie. -/
theorem normalize_eq_iff {I : Type} (indices : List I) (w : I → Q)
    (positive : 0 < sectorTotal indices w) (i j : I) :
    normalizedWeight indices w i = normalizedWeight indices w j ↔ w i = w j := by
  constructor
  · intro h
    exact ConstructiveRationalHost.le_antisymm
      ((normalize_le_iff indices w positive i j).mp (h ▸ ConstructiveRationalHost.le_refl _))
      ((normalize_le_iff indices w positive j i).mp (h ▸ ConstructiveRationalHost.le_refl _))
  · intro h; unfold normalizedWeight; rw [h]


/-- With a positive total, a sector has positive normalized weight exactly when its raw weight is positive. -/
theorem normalize_pos_iff {I : Type} (indices : List I) (w : I → Q)
    (positive : 0 < sectorTotal indices w) (i : I) :
    0 < normalizedWeight indices w i ↔ 0 < w i := by
  unfold normalizedWeight
  rw [Q.div_def, lt_iff_not_le, lt_iff_not_le]
  have h := mul_le_mul_right_pos (a := w i) (b := 0) (Q.inv_pos.mpr positive)
  rw [Q.zero_mul] at h
  rw [h]

/-- Adding a nonnegative rational on the left does not decrease a value. -/
theorem le_add_of_nonneg_left {a b : Q} (ha : 0 ≤ a) : b ≤ a + b := by
  rw [Q.le_iff_sub_nonneg]
  have he : a + b - b = a := by rat_ring
  rw [he]; exact ha

/-- Nonnegative weights have a nonnegative total. -/
theorem total_nonneg {I : Type} (indices : List I) (w : I → Q)
    (nonneg : ∀ j ∈ indices, 0 ≤ w j) : 0 ≤ sectorTotal indices w := by
  induction indices with
  | nil => exact ConstructiveRationalHost.le_refl 0
  | cons j L ih =>
    rw [total_cons]
    exact Q.add_nonneg (nonneg j List.mem_cons_self)
      (ih (fun k hk => nonneg k (List.mem_cons_of_mem j hk)))

/-- For nonnegative weights, each listed weight is at most the total. -/
theorem weight_le_total {I : Type} (indices : List I) (w : I → Q)
    (nonneg : ∀ j ∈ indices, 0 ≤ w j) {i : I} (mem : i ∈ indices) :
    w i ≤ sectorTotal indices w := by
  induction indices with
  | nil => cases mem
  | cons j L ih =>
    rw [total_cons]
    have tail := fun k (hk : k ∈ L) => nonneg k (List.mem_cons_of_mem j hk)
    cases mem with
    | head =>
      rw [Q.add_comm]
      exact le_add_of_nonneg_left (total_nonneg L w tail)
    | tail _ hL =>
      exact ConstructiveRationalHost.le_trans (ih tail hL)
        (le_add_of_nonneg_left (nonneg j List.mem_cons_self))

/-- For nonnegative weights with positive total, every listed sector has normalized weight in `[0, 1]`. -/
theorem normalize_unit_interval {I : Type} (indices : List I) (w : I → Q)
    (nonneg : ∀ j ∈ indices, 0 ≤ w j) (positive : 0 < sectorTotal indices w)
    {i : I} (mem : i ∈ indices) :
    0 ≤ normalizedWeight indices w i ∧ normalizedWeight indices w i ≤ 1 := by
  have hinv := Q.inv_pos.mpr positive
  unfold normalizedWeight
  rw [Q.div_def]
  constructor
  · have h := (mul_le_mul_right_pos (a := 0) (b := w i) hinv).mpr (nonneg i mem)
    rw [Q.zero_mul] at h; exact h
  · have h := (mul_le_mul_right_pos (b := sectorTotal indices w) hinv).mpr
      (weight_le_total indices w nonneg mem)
    rw [Q.mul_inv_cancel _ (Q.ne_of_gt positive)] at h; exact h


/-! ## Theorem 2a: the finite l1 additivity defect over integer coordinates -/

/-- Integer absolute value, by cases on the sign. -/
def iabs (x : Int) : Int := if x < 0 then -x else x

/-- The integer absolute value is nonnegative. -/
theorem iabs_nonneg (x : Int) : 0 ≤ iabs x := by
  unfold iabs; split <;> omega

/-- Coordinate `i` as the pair `(x_i, y_i)`. Its local l1 defect is `|x_i| + |y_i| - |x_i + y_i|`. -/
def coordDefect (p : Int × Int) : Int := iabs p.1 + iabs p.2 - iabs (p.1 + p.2)

/-- The coordinate has strictly opposite signs: one entry negative and the other positive. -/
def OppositeSigns (p : Int × Int) : Prop := (p.1 < 0 ∧ 0 < p.2) ∨ (0 < p.1 ∧ p.2 < 0)

/-- The global l1 defect `||x||_1 + ||y||_1 - ||x + y||_1` of a finite list of coordinates. -/
def l1Defect (L : List (Int × Int)) : Int :=
  lsum L (fun p => iabs p.1) + lsum L (fun p => iabs p.2) - lsum L (fun p => iabs (p.1 + p.2))

/-- Each local l1 defect is nonnegative. -/
theorem coordDefect_nonneg (p : Int × Int) : 0 ≤ coordDefect p := by
  unfold coordDefect iabs; split <;> split <;> split <;> omega

/-- A local l1 defect is zero exactly when the two entries do not have opposite signs. -/
theorem coordDefect_eq_zero_iff (p : Int × Int) : coordDefect p = 0 ↔ ¬ OppositeSigns p := by
  unfold coordDefect OppositeSigns iabs
  constructor
  · intro h hs; split at h <;> split at h <;> split at h <;> omega
  · intro hs
    have h1 : p.1 < 0 → p.2 ≤ 0 := fun a =>
      (Int.lt_or_le 0 p.2).elim (fun b => absurd (Or.inl ⟨a, b⟩) hs) id
    have h2 : 0 < p.1 → 0 ≤ p.2 := fun a =>
      (Int.lt_or_le p.2 0).elim (fun b => absurd (Or.inr ⟨a, b⟩) hs) id
    rcases Int.lt_or_le p.1 0 with a | a
    · have := h1 a; (repeat' split) <;> omega
    · rcases Int.lt_or_le 0 p.1 with b | b
      · have := h2 b; (repeat' split) <;> omega
      · (repeat' split) <;> omega

/-- A local l1 defect is positive exactly when the two entries have opposite signs. -/
theorem coordDefect_pos_iff (p : Int × Int) : 0 < coordDefect p ↔ OppositeSigns p := by
  unfold coordDefect OppositeSigns iabs
  constructor
  · intro h
    split at h <;> split at h <;> split at h
    all_goals first
      | (exact Or.inl ⟨by omega, by omega⟩)
      | (exact Or.inr ⟨by omega, by omega⟩)
      | omega
  · intro hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (repeat' split) <;> omega

/-- Opposite signs is the same as a negative coordinate product. -/
theorem oppositeSigns_iff_mul_neg (p : Int × Int) : OppositeSigns p ↔ p.1 * p.2 < 0 := by
  unfold OppositeSigns
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Int.mul_neg_of_neg_of_pos h1 h2
    · exact Int.mul_neg_of_pos_of_neg h1 h2
  · intro h
    rcases Int.lt_trichotomy p.1 0 with h1 | h1 | h1
    · rcases Int.lt_trichotomy p.2 0 with h2 | h2 | h2
      · have := Int.mul_pos_of_neg_of_neg h1 h2; omega
      · rw [h2, Int.mul_zero] at h; omega
      · exact Or.inl ⟨h1, h2⟩
    · rw [h1, Int.zero_mul] at h; omega
    · rcases Int.lt_trichotomy p.2 0 with h2 | h2 | h2
      · exact Or.inr ⟨h1, h2⟩
      · rw [h2, Int.mul_zero] at h; omega
      · have := Int.mul_pos h1 h2; omega

/-- The product form of the local certificate: zero local defect exactly when `x_i * y_i >= 0`. -/
theorem coordDefect_eq_zero_iff_mul_nonneg (p : Int × Int) :
    coordDefect p = 0 ↔ 0 ≤ p.1 * p.2 := by
  rw [coordDefect_eq_zero_iff, oppositeSigns_iff_mul_neg, Int.not_lt]

/-- The global l1 defect is the sum of the local coordinate defects. -/
theorem l1Defect_eq_sum (L : List (Int × Int)) : l1Defect L = lsum L coordDefect := by
  unfold l1Defect
  induction L with
  | nil => rfl
  | cons p L ih => simp only [lsum, coordDefect]; omega

/-- The global l1 defect is nonnegative (the finite l1 triangle inequality). -/
theorem l1Defect_nonneg (L : List (Int × Int)) : 0 ≤ l1Defect L := by
  rw [l1Defect_eq_sum]
  induction L with
  | nil => exact Int.le_refl 0
  | cons p L ih => simp only [lsum]; have := coordDefect_nonneg p; omega

/-- The global l1 defect is zero exactly when no coordinate has opposite signs. -/
theorem l1Defect_eq_zero_iff (L : List (Int × Int)) :
    l1Defect L = 0 ↔ ∀ p ∈ L, ¬ OppositeSigns p := by
  rw [l1Defect_eq_sum]
  induction L with
  | nil => exact ⟨fun _ p hp => (nomatch hp), fun _ => rfl⟩
  | cons p L ih =>
    simp only [lsum]
    have hp := coordDefect_nonneg p
    have hL : 0 ≤ lsum L coordDefect := by
      have := l1Defect_nonneg L; rwa [l1Defect_eq_sum] at this
    constructor
    · intro h q hq
      cases hq with
      | head => exact (coordDefect_eq_zero_iff p).mp (by omega)
      | tail _ hq => exact ih.mp (by omega) q hq
    · intro h
      have h1 := (coordDefect_eq_zero_iff p).mpr (h p List.mem_cons_self)
      have h2 := ih.mpr (fun q hq => h q (List.mem_cons_of_mem p hq))
      omega

/-- The global l1 defect is positive exactly when some coordinate has opposite signs. -/
theorem l1Defect_pos_iff (L : List (Int × Int)) :
    0 < l1Defect L ↔ ∃ p ∈ L, OppositeSigns p := by
  rw [l1Defect_eq_sum]
  induction L with
  | nil => exact ⟨fun h => absurd h (Int.lt_irrefl 0), fun ⟨_, hp, _⟩ => (nomatch hp)⟩
  | cons p L ih =>
    simp only [lsum]
    have hp := coordDefect_nonneg p
    have hL : 0 ≤ lsum L coordDefect := by
      have := l1Defect_nonneg L; rwa [l1Defect_eq_sum] at this
    constructor
    · intro h
      by_cases hq : 0 < coordDefect p
      · exact ⟨p, List.mem_cons_self, (coordDefect_pos_iff p).mp hq⟩
      · obtain ⟨q, hq, hs⟩ := ih.mp (by omega)
        exact ⟨q, List.mem_cons_of_mem p hq, hs⟩
    · rintro ⟨q, hq, hs⟩
      cases hq with
      | head => have := (coordDefect_pos_iff p).mpr hs; omega
      | tail _ hq => have := ih.mpr ⟨q, hq, hs⟩; omega

/-- Product form of the global certificate: zero l1 defect exactly when `x_i * y_i >= 0` everywhere. -/
theorem l1Defect_eq_zero_iff_mul_nonneg (L : List (Int × Int)) :
    l1Defect L = 0 ↔ ∀ p ∈ L, 0 ≤ p.1 * p.2 := by
  rw [l1Defect_eq_zero_iff]
  exact ⟨fun h p hp => (coordDefect_eq_zero_iff_mul_nonneg p).mp ((coordDefect_eq_zero_iff p).mpr (h p hp)),
    fun h p hp => (coordDefect_eq_zero_iff p).mp ((coordDefect_eq_zero_iff_mul_nonneg p).mpr (h p hp))⟩

/-- Disjoint support: in every coordinate at least one of the two entries is zero. -/
def DisjointSupport (L : List (Int × Int)) : Prop := ∀ p ∈ L, p.1 = 0 ∨ p.2 = 0

/-- Positive natural-power additivity on disjoint support:
`sum |x_i + y_i|^n = sum |x_i|^n + sum |y_i|^n` for `n > 0`. -/
theorem power_sum_disjoint (L : List (Int × Int)) (disjoint : DisjointSupport L)
    (n : Nat) (positive : 0 < n) :
    lsum L (fun p => iabs (p.1 + p.2) ^ n) =
      lsum L (fun p => iabs p.1 ^ n) + lsum L (fun p => iabs p.2 ^ n) := by
  rw [← ShadowPhaseBlindDescent.lsum_add]
  apply ShadowPhaseBlindDescent.lsum_congr
  intro p hp
  have z : iabs 0 ^ n = 0 := by
    show (if (0 : Int) < 0 then -0 else 0) ^ n = 0
    rw [if_neg (Int.lt_irrefl 0)]; exact Int.zero_pow (by omega)
  rcases disjoint p hp with h | h
  · rw [h, Int.zero_add, z, Int.zero_add]
  · rw [h, Int.add_zero, z, Int.add_zero]

/-- For `0 <= a <= c`, `a^n <= c^n`. -/
theorem pow_le_pow_left {a c : Int} (ha : 0 ≤ a) (hac : a ≤ c) (n : Nat) : a ^ n ≤ c ^ n := by
  induction n with
  | zero => rw [Int.pow_zero, Int.pow_zero]; exact Int.le_refl 1
  | succ n ih =>
    rw [Int.pow_succ, Int.pow_succ]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right ih ha)
      (Int.mul_le_mul_of_nonneg_left hac (Int.pow_nonneg (Int.le_trans ha hac)))

/-- For `0 <= a < c` and `n > 0`, `a^n < c^n`. -/
theorem pow_lt_pow_left {a c : Int} (ha : 0 ≤ a) (hac : a < c) (n : Nat) (hn : 0 < n) :
    a ^ n < c ^ n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Int.pow_succ, Int.pow_succ]
    have hc : 0 < c := by omega
    exact Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right (pow_le_pow_left ha (Int.le_of_lt hac) n) ha)
      (Int.mul_lt_mul_of_pos_left hac (Int.pow_pos hc))

/-- For positive integers `a, b` and an exponent `p >= 2`, `a^p + b^p < (a + b)^p`. -/
theorem pow_add_strict {a b : Int} (ha : 0 < a) (hb : 0 < b) (p : Nat) (hp : 2 ≤ p) :
    a ^ p + b ^ p < (a + b) ^ p := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.mul_add]
  have h1 : a ^ n < (a + b) ^ n := pow_lt_pow_left (Int.le_of_lt ha) (by omega) n (by omega)
  have h2 : b ^ n ≤ (a + b) ^ n := pow_le_pow_left (Int.le_of_lt hb) (by omega) n
  exact Int.add_lt_add_of_lt_of_le (Int.mul_lt_mul_of_pos_right h1 ha)
    (Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hb))

/-- Witness-root strict step: for `p >= 2`, positive integer witnesses with `a^p = sum |x_i|^p` and
`b^p = sum |y_i|^p`, and disjoint support, `sum |x_i + y_i|^p < (a + b)^p`. -/
theorem witness_root_strict_step (L : List (Int × Int)) (disjoint : DisjointSupport L)
    (p : Nat) (hp : 2 ≤ p) (a b : Int) (ha : 0 < a) (hb : 0 < b)
    (hxa : a ^ p = lsum L (fun q => iabs q.1 ^ p))
    (hyb : b ^ p = lsum L (fun q => iabs q.2 ^ p)) :
    lsum L (fun q => iabs (q.1 + q.2) ^ p) < (a + b) ^ p := by
  rw [power_sum_disjoint L disjoint p (by omega), ← hxa, ← hyb]
  exact pow_add_strict ha hb p hp


/-! ## Theorem 7: Hadamard mixing of a two-sector lift, with denominators cleared

For a two-sector lift `(x, y)` write `S = x^2 + y^2` for the local squared mass and
`A = (x + y)^2`, `B = (x - y)^2` for the mixed output weights, with total `T = A + B`.
The direct normalizations are `N_mix = (A/T, B/T)` and `N_loc = (x^2/S, y^2/S)`. Every
statement below is the cross-multiplied form of the corresponding rational identity. -/

def localMass (x y : Int) : Int := x * x + y * y
def mixPlus (x y : Int) : Int := (x + y) * (x + y)
def mixMinus (x y : Int) : Int := (x - y) * (x - y)
def mixTotal (x y : Int) : Int := mixPlus x y + mixMinus x y

/-- Doubling as a sum, for the linear arithmetic step. -/
theorem int_two_mul (t : Int) : 2 * t = t + t := by omega
/-- Eightfold multiple as a sum, for the linear arithmetic step. -/
theorem int_eight_mul (t : Int) : 8 * t = t + t + t + t + t + t + t + t := by omega
/-- Thirty-two as four eightfold multiples, for the linear arithmetic step. -/
theorem int_thirtytwo_mul (t : Int) : 32 * t = 8 * t + 8 * t + 8 * t + 8 * t := by omega

/-- The first mixed weight is `S + 2xy`. -/
theorem mixPlus_eq (x y : Int) : mixPlus x y = localMass x y + (x * y + x * y) := by
  unfold mixPlus localMass; int_ring

/-- The second mixed weight is `S - 2xy`. -/
theorem mixMinus_eq (x y : Int) : mixMinus x y = localMass x y - (x * y + x * y) := by
  unfold mixMinus localMass; int_ring

/-- The mixed total is twice the local squared mass. -/
theorem mixTotal_eq (x y : Int) : mixTotal x y = 2 * localMass x y := by
  unfold mixTotal; rw [mixPlus_eq, mixMinus_eq]; omega

/-- Sign flip `y -> -y` preserves the local squared mass. -/
theorem localMass_neg (x y : Int) : localMass x (-y) = localMass x y := by
  unfold localMass; rw [Int.neg_mul_neg]

/-- Sign flip on the right negates the cross term. -/
theorem mul_neg_right (x y : Int) : x * (-y) = -(x * y) := Int.mul_neg x y

/-- A nonzero cross term forces a positive local mass (so every denominator is nonzero). -/
theorem localMass_pos {x y : Int} (hxy : x * y ≠ 0) : 0 < localMass x y := by
  have hx : x ≠ 0 := fun h => hxy (by rw [h, Int.zero_mul])
  have := int_sq_pos hx
  have := int_sq_nonneg y
  unfold localMass; omega

/-- Sign flip `y -> -y` swaps the two mixed output weights. -/
theorem mix_sign_flip_swap (x y : Int) :
    mixPlus x (-y) = mixMinus x y ∧ mixMinus x (-y) = mixPlus x y := by
  rw [mixPlus_eq, mixMinus_eq, mixPlus_eq, mixMinus_eq, localMass_neg, mul_neg_right]
  constructor <;> omega

/-- Normalized imbalance: `(A - B)/T = 2xy/(x^2 + y^2)`, cleared as `(A - B) * S = 2xy * T`. -/
theorem mix_imbalance (x y : Int) :
    (mixPlus x y - mixMinus x y) * localMass x y = 2 * (x * y) * mixTotal x y := by
  rw [mixTotal_eq, mixPlus_eq, mixMinus_eq]
  generalize localMass x y = s
  generalize x * y = c
  rw [int_two_mul, int_two_mul]; int_ring

/-- Sign flip negates the normalized imbalance. -/
theorem mix_imbalance_sign_flip (x y : Int) :
    mixPlus x (-y) - mixMinus x (-y) = -(mixPlus x y - mixMinus x y) := by
  rw [(mix_sign_flip_swap x y).1, (mix_sign_flip_swap x y).2]; omega

/-- Squared distance between `N_mix(x, y)` and `N_mix(x, -y)`, over the common denominator `T^2`. -/
def flipDistanceNum (x y : Int) : Int :=
  (mixPlus x y - mixPlus x (-y)) * (mixPlus x y - mixPlus x (-y)) +
    (mixMinus x y - mixMinus x (-y)) * (mixMinus x y - mixMinus x (-y))

/-- The sign-flip distance numerator is `32 (x y)^2`. -/
theorem flipDistanceNum_eq (x y : Int) :
    flipDistanceNum x y = 32 * ((x * y) * (x * y)) := by
  unfold flipDistanceNum
  rw [(mix_sign_flip_swap x y).1, (mix_sign_flip_swap x y).2, mixPlus_eq, mixMinus_eq]
  generalize localMass x y = s
  generalize x * y = c
  have h : (s + (c + c) - (s - (c + c))) = (c + c) + (c + c) := by omega
  have h' : (s - (c + c) - (s + (c + c))) = -((c + c) + (c + c)) := by omega
  rw [h, h', Int.neg_mul_neg]
  simp only [int_thirtytwo_mul, int_eight_mul]
  int_ring

/-- The flip distance is `8 x^2 y^2 / (x^2 + y^2)^2`: cleared, `num * S^2 = 8 x^2 y^2 * T^2`. -/
theorem flip_distance_formula (x y : Int) :
    flipDistanceNum x y * (localMass x y * localMass x y) =
      8 * ((x * x) * (y * y)) * (mixTotal x y * mixTotal x y) := by
  rw [flipDistanceNum_eq, mixTotal_eq, show (x * x) * (y * y) = (x * y) * (x * y) by int_ring]
  generalize localMass x y = s
  generalize (x * y) * (x * y) = c
  simp only [int_two_mul, int_thirtytwo_mul, int_eight_mul]
  int_ring

/-- With `x y != 0` the flip distance is strictly positive; it vanishes exactly when `x y = 0`. -/
theorem flip_distance_pos_iff (x y : Int) : 0 < flipDistanceNum x y ↔ x * y ≠ 0 := by
  rw [flipDistanceNum_eq]
  constructor
  · intro h hz; rw [hz, Int.zero_mul, Int.mul_zero] at h; exact Int.lt_irrefl 0 h
  · intro h; have := int_sq_pos h; omega

/-- Squared distance from the mixed output `N_mix(x, y)` to the local output `N_loc(x, y)`,
over the common denominator `(T S)^2`. -/
def branchDistanceNum (x y : Int) : Int :=
  (mixPlus x y * localMass x y - x * x * mixTotal x y) *
      (mixPlus x y * localMass x y - x * x * mixTotal x y) +
    (mixMinus x y * localMass x y - y * y * mixTotal x y) *
      (mixMinus x y * localMass x y - y * y * mixTotal x y)

/-- The branch numerator factors as `2 S^2 k^2` with `k = x^2 - y^2 - 2xy`. -/
theorem branchDistanceNum_eq (x y : Int) :
    branchDistanceNum x y =
      2 * ((localMass x y * localMass x y) *
        ((x * x - y * y - 2 * (x * y)) * (x * x - y * y - 2 * (x * y)))) := by
  unfold branchDistanceNum
  rw [mixTotal_eq, mixPlus_eq, mixMinus_eq]
  unfold localMass
  generalize x * x = u
  generalize y * y = v
  generalize x * y = c
  have e1 : (u + v + (c + c)) * (u + v) - u * (2 * (u + v)) = (u + v) * -(u - v - 2 * c) := by
    simp only [int_two_mul]; int_ring
  have e2 : (u + v - (c + c)) * (u + v) - v * (2 * (u + v)) = (u + v) * (u - v - 2 * c) := by
    simp only [int_two_mul]; int_ring
  rw [e1, e2]
  generalize u + v = s
  generalize u - v - 2 * c = k
  simp only [int_two_mul]
  int_ring

/-- One-branch distance `(x^2 - y^2 - 2xy)^2 / (2 (x^2 + y^2)^2)`, cleared. -/
theorem branch_distance_formula (x y : Int) :
    branchDistanceNum x y * (2 * (localMass x y * localMass x y)) =
      ((x * x - y * y - 2 * (x * y)) * (x * x - y * y - 2 * (x * y))) *
        ((mixTotal x y * localMass x y) * (mixTotal x y * localMass x y)) := by
  rw [branchDistanceNum_eq, mixTotal_eq]
  generalize localMass x y = s
  generalize x * x - y * y - 2 * (x * y) = k
  simp only [int_two_mul]
  int_ring

/-- The two sign-related branch distances sum to one: cleared, the numerators add to `(T S)^2`. -/
theorem branch_distances_sum_to_one (x y : Int) :
    branchDistanceNum x y + branchDistanceNum x (-y) =
      (mixTotal x y * localMass x y) * (mixTotal x y * localMass x y) := by
  rw [branchDistanceNum_eq, branchDistanceNum_eq, localMass_neg, mixTotal_eq,
    show (-y) * (-y) = y * y from Int.neg_mul_neg y y, show x * (-y) = -(x * y) from Int.mul_neg x y]
  have key : (x * x - y * y - 2 * (x * y)) * (x * x - y * y - 2 * (x * y)) +
      (x * x - y * y - 2 * -(x * y)) * (x * x - y * y - 2 * -(x * y)) =
      2 * (localMass x y * localMass x y) := by
    have hc : (x * y) * (x * y) = (x * x) * (y * y) := by int_ring
    unfold localMass
    rw [Int.mul_neg]
    generalize x * x = u at hc ⊢
    generalize y * y = v at hc ⊢
    generalize x * y = c at hc ⊢
    simp only [int_two_mul]
    int_ring
  generalize localMass x y = s at key ⊢
  generalize (x * x - y * y - 2 * (x * y)) * (x * x - y * y - 2 * (x * y)) = k1 at key ⊢
  generalize (x * x - y * y - 2 * -(x * y)) * (x * x - y * y - 2 * -(x * y)) = k2 at key ⊢
  have hk : k2 = 2 * (s * s) - k1 := by omega
  rw [hk]
  simp only [int_two_mul]
  int_ring


/-- Theorem 7 package for a two-sector lift with `x y != 0`: both denominators are positive, the
imbalance is `2xy/(x^2+y^2)`, the sign-flip distance is `8x^2y^2/(x^2+y^2)^2 > 0`, and the two
branch distances from the local output sum to one (all cross-multiplied). -/
theorem hadamard_mixing_certificate {x y : Int} (hxy : x * y ≠ 0) :
    0 < localMass x y ∧ 0 < mixTotal x y ∧
    (mixPlus x y - mixMinus x y) * localMass x y = 2 * (x * y) * mixTotal x y ∧
    flipDistanceNum x y * (localMass x y * localMass x y) =
      8 * ((x * x) * (y * y)) * (mixTotal x y * mixTotal x y) ∧
    0 < flipDistanceNum x y ∧
    branchDistanceNum x y + branchDistanceNum x (-y) =
      mixTotal x y * localMass x y * (mixTotal x y * localMass x y) := by
  have hs := localMass_pos hxy
  refine ⟨hs, ?_, mix_imbalance x y, flip_distance_formula x y,
    (flip_distance_pos_iff x y).mpr hxy, branch_distances_sum_to_one x y⟩
  rw [mixTotal_eq]; omega

/-! ## Supplement (2026-10-20): effect-linear functionals on `Herm_2` over Gaussian rationals

A `2 x 2` Hermitian matrix `[[d1, br - i bi], [br + i bi, d2]]` is stored by its four real
coordinates. The carrier is generic so that the same definitions serve `Q` (for the representation
theorem) and `Int` (for the rank-one identity with denominators cleared). -/

/-- A `2 x 2` Hermitian matrix with diagonal `d1, d2` and lower off-diagonal entry `br + i bi`. -/
structure Herm2 (F : Type) where
  d1 : F
  d2 : F
  br : F
  bi : F

/-- The Frobenius pairing `tr(W H) = w1 h1 + w2 h2 + 2 (wr hr + wi hi)`. -/
def frob {F : Type} [Add F] [Mul F] (W H : Herm2 F) : F :=
  W.d1 * H.d1 + W.d2 * H.d2 + (W.br * H.br + W.br * H.br) + (W.bi * H.bi + W.bi * H.bi)

/-- Real part of the trace of the complex matrix product `W H`, computed entry by entry. -/
def traceProductRe (W H : Herm2 Int) : Int :=
  W.d1 * H.d1 + (W.br * H.br - (-W.bi) * H.bi) + (H.br * W.br - (-H.bi) * W.bi) + W.d2 * H.d2

/-- Imaginary part of the trace of the complex matrix product `W H`, computed entry by entry. -/
def traceProductIm (W H : Herm2 Int) : Int :=
  (W.br * H.bi + (-W.bi) * H.br) + (W.bi * H.br + W.br * (-H.bi))

/-- The Frobenius pairing is the trace of the matrix product: real part `frob W H`, imaginary part 0. -/
theorem frob_is_trace (W H : Herm2 Int) :
    traceProductRe W H = frob W H ∧ traceProductIm W H = 0 := by
  unfold traceProductRe traceProductIm frob
  constructor <;> int_ring

namespace Herm2

def add (A B : Herm2 Q) : Herm2 Q := ⟨A.d1 + B.d1, A.d2 + B.d2, A.br + B.br, A.bi + B.bi⟩
def smul (c : Q) (A : Herm2 Q) : Herm2 Q := ⟨c * A.d1, c * A.d2, c * A.br, c * A.bi⟩

/-- `|0><0|`. -/
def e11 {F : Type} [OfNat F 0] [OfNat F 1] : Herm2 F := ⟨1, 0, 0, 0⟩
/-- `|1><1|`. -/
def e22 {F : Type} [OfNat F 0] [OfNat F 1] : Herm2 F := ⟨0, 1, 0, 0⟩
/-- Pauli `X`. -/
def sigmaX {F : Type} [OfNat F 0] [OfNat F 1] : Herm2 F := ⟨0, 0, 1, 0⟩
/-- Pauli `Y`, the imaginary coherence direction. -/
def sigmaY {F : Type} [OfNat F 0] [OfNat F 1] : Herm2 F := ⟨0, 0, 0, 1⟩

/-- Two Hermitian matrices with equal coordinates are equal. -/
theorem ext_of_parts {A B : Herm2 Q} (h1 : A.d1 = B.d1) (h2 : A.d2 = B.d2) (h3 : A.br = B.br)
    (h4 : A.bi = B.bi) : A = B := by
  cases A; cases B; simp only at h1 h2 h3 h4; rw [h1, h2, h3, h4]

/-- Every Hermitian matrix is `d1 E11 + d2 E22 + br X + bi Y`. -/
theorem basis_decomposition (H : Herm2 Q) :
    H = add (add (smul H.d1 e11) (smul H.d2 e22)) (add (smul H.br sigmaX) (smul H.bi sigmaY)) := by
  apply ext_of_parts <;> simp only [add, smul, e11, e22, sigmaX, sigmaY] <;> rat_ring

/-- Two halves make a whole in `Q`. -/
theorem half_add_half (a : Q) : a / 2 + a / 2 = a := by
  rw [Q.add_div, Q.div_eq_iff (by decide), Q.mul_two]

/-- In `Q`, `a + a = b + b` forces `a = b`. -/
theorem cancel_double {a b : Q} (h : a + a = b + b) : a = b := by
  have h2 : (a + a) / 2 = (b + b) / 2 := by rw [h]
  rw [← Q.add_div, ← Q.add_div, half_add_half, half_add_half] at h2
  exact h2

end Herm2

open Herm2 in
/-- Every effect-linear functional `f : Herm_2(Q(i)) -> Q` (additive and `Q`-homogeneous) is a
Frobenius trace `f(H) = tr(W_f H)` with `W_f = (f E11, f E22, f(X)/2, f(Y)/2)`. -/
theorem linear_functional_is_frob (f : Herm2 Q → Q)
    (h_add : ∀ A B, f (add A B) = f A + f B) (h_smul : ∀ (c : Q) A, f (smul c A) = c * f A)
    (H : Herm2 Q) :
    f H = frob ⟨f e11, f e22, f sigmaX / 2, f sigmaY / 2⟩ H := by
  conv => lhs; rw [basis_decomposition H]
  rw [h_add, h_add, h_add, h_smul, h_smul, h_smul, h_smul]
  unfold frob
  simp only
  rw [← Q.add_mul (f sigmaX / 2), half_add_half, ← Q.add_mul (f sigmaY / 2), half_add_half]
  rat_ring

open Herm2 in
/-- The representing weight is unique: equal Frobenius pairings with the four basis matrices force
equal weights. -/
theorem frob_weight_unique (W1 W2 : Herm2 Q)
    (h11 : frob W1 e11 = frob W2 e11) (h22 : frob W1 e22 = frob W2 e22)
    (hX : frob W1 sigmaX = frob W2 sigmaX) (hY : frob W1 sigmaY = frob W2 sigmaY) :
    W1 = W2 := by
  simp only [frob, e11, e22, sigmaX, sigmaY] at h11 h22 hX hY
  apply ext_of_parts
  · simpa only [Q.mul_one, Q.mul_zero, Q.add_zero] using h11
  · simpa only [Q.mul_one, Q.mul_zero, Q.add_zero, Q.zero_add] using h22
  · apply cancel_double; simpa only [Q.mul_one, Q.mul_zero, Q.add_zero, Q.zero_add] using hX
  · apply cancel_double; simpa only [Q.mul_one, Q.mul_zero, Q.add_zero, Q.zero_add] using hY

/-- The rank-one projector `|psi><psi|` of the Gaussian-integer ket `psi = (x1 + i y1, x2 + i y2)`. -/
def rankOne (x1 y1 x2 y2 : Int) : Herm2 Int :=
  ⟨x1 * x1 + y1 * y1, x2 * x2 + y2 * y2, x1 * x2 + y1 * y2, x1 * y2 - y1 * x2⟩

/-- The determinant `d1 d2 - (br^2 + bi^2)`. -/
def det (H : Herm2 Int) : Int := H.d1 * H.d2 - (H.br * H.br + H.bi * H.bi)

/-- A rank-one projector has determinant zero. -/
theorem rankOne_det_zero (x1 y1 x2 y2 : Int) : det (rankOne x1 y1 x2 y2) = 0 := by
  unfold det rankOne; int_ring

/-- Born pairing: `tr(|psi><psi| |phi><phi|) = |<psi|phi>|^2`, with
`<psi|phi> = (x1 u1 + y1 v1 + x2 u2 + y2 v2) + i (x1 v1 - y1 u1 + x2 v2 - y2 u2)`. -/
theorem frob_rankOne_eq_inner_mod_sq (x1 y1 x2 y2 u1 v1 u2 v2 : Int) :
    frob (rankOne x1 y1 x2 y2) (rankOne u1 v1 u2 v2) =
      (x1 * u1 + y1 * v1 + x2 * u2 + y2 * v2) * (x1 * u1 + y1 * v1 + x2 * u2 + y2 * v2) +
        (x1 * v1 - y1 * u1 + x2 * v2 - y2 * u2) * (x1 * v1 - y1 * u1 + x2 * v2 - y2 * u2) := by
  unfold frob rankOne; int_ring

/-- The basis kets give the basis projectors: `|0><0| = E11` and `|1><1| = E22`. -/
theorem rankOne_basis : rankOne 1 0 0 0 = Herm2.e11 ∧ rankOne 0 0 1 0 = Herm2.e22 := by
  constructor <;> rfl

/-- For a rank-one weight `W = |psi><psi|`, `tr(W |k><k|) = |<k|psi>|^2` for each basis ket `k`. -/
theorem frob_rankOne_basis (x1 y1 x2 y2 : Int) :
    frob (rankOne x1 y1 x2 y2) Herm2.e11 = x1 * x1 + y1 * y1 ∧
    frob (rankOne x1 y1 x2 y2) Herm2.e22 = x2 * x2 + y2 * y2 := by
  rw [← rankOne_basis.1, ← rankOne_basis.2, frob_rankOne_eq_inner_mod_sq,
    frob_rankOne_eq_inner_mod_sq]
  constructor <;> int_ring

end WitnessedDifference.BornNormalizationLaws
