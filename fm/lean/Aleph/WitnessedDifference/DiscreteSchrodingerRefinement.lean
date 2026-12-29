import WitnessedDifference.ConstructiveRationalHost
import WitnessedDifference.ConstructiveOrderedField

/-!
# DiscreteSchrodingerRefinement: Cayley time/space refinement, normalized dense modular steps, and explicit-gap cancellation (DER-15000, DER-15001, DER-15002)

Core-only Lean 4.33.0 formalization (`S0_lean_core_host`, zero Mathlib, zero `Classical.choice`,
dependencies strictly within `{propext, Quot.sound}`).

Scope and layer separation:
- **`DER-15000`** (formal finite dyadic refinement bounds and algebraic identities over `Q` and
  `GaussianRat`): constructive Gauss-Jordan resolvent `(I + i tau H_N / 2)^{-1}` on periodic
  grids (`L > 0`, `T >= 0`, `N >= 4`, `M >= 1`), exact norm preservation `E_N(U_{N,M} psi) = E_N(psi)`,
  fixed-chord midpoint stationarity, one-step Taylor squared remainder `<= tau^6 E_N(H_N^3 psi) / 16`,
  time-doubling bound `E_N(U_{N,M}^M psi - U_{N,2M}^{2M} psi) <= T^6 B_3 / (256 M^4)` with `B_3`
  independent of `M`, spatial stencil identity `H_N R - R H_{2N} = -(L/N)^2 R H_{2N}^2 / 8` and
  restriction norm `E_N(R f) <= 2 E_{2N}(f)` yielding spatial doubling
  `E_N(U_{N,M}^M R f - R U_{2N,M}^M f) <= T^2 L^4 B_2 / (32 N^4)` with `B_2` independent of `N`,
  and the 1-mode Cayley substep bound `16 * gnorm (c a * c b - c (a + b)) <= (a * b * (a + b))^2`.
  `OWE-120` remains explicitly open: this establishes finite dyadic time/space Cauchy consistency
  and rational spectral Taylor enclosures, not continuum real-line wavepacket identification.
- **`DER-15001`** (normalized dense `Z/p` action step `V = K * conj G / p` vs Cayley scaling):
  `N = 4, a = 1, z = i` degeneracy (annihilates odd modes, non-unitary, no scalar positive power);
  exact cyclotomic quotient carrier `Q[w] / Phi_{4p}(w)` (`i = w^p`, `z = w^4`, `conj w = -w^{2p-1}`)
  for odd primes `p >= 5` with `G * conj G = p`, `V chi_k = z^{-(4a)^{-1} k^2} chi_k`, `V^p = I`
  (zero square roots); rough site-mass negative on `delta_0` (`L = 1, tau = 1/(4 p^2)` giving
  discrepancy `>= 113 / 160` uniformly in `p >= 5`); smooth two-mode comparison (`psi = (3 chi_0 + 4 chi_1)/5`,
  `w = (4 chi_0 - 3 chi_1)/5`, `T = 1/64, M = p^2`, uniform regularity `E_p(H_p^3 psi) <= (16/25) 64^6`)
  separating one-slice `0 <= P(V psi) - P(U psi) <= 18432 / (625 p^2)` from fixed-time
  `P(V^{p^2} psi) = 0` vs `P(U^{p^2} psi) >= 9 / 640000` (with concrete constructive inhabitation
  at `p = 5` over `Q(sqrt 5)(sqrt((5 + sqrt 5)/8))`); and odd-grid out-of-band sampling negative
  (`1/50` vs `49/50`, sample-only error `>= 12/25`).
- **`DER-15002`** (explicit-gap cancellation vs first-quadrant `N = 4K, d = 1` countermodel):
  `(q - 1) D = z^{S(0)} (q^K - 1)` and `|(q - 1) D|^2 + |q^K + 1|^2 = 4`, giving
  `|D / K|^2 <= 4 / (g K^2)` under rational gap `0 < g <= |z^d - 1|^2`, paired with the
  first-quadrant `N = 4K, d = 1` countermodel (`|D / K|^2 >= 1/2` and `|z - 1|^2 <= 4 / K^2`,
  concretely inhabited at `K = 1` over `Q` and `K = 2` over `Q(sqrt 2)`).

Read-only reference provenance (`theory_of_finite_quantum_mechanics@8938928218`, adapted to Lean 4.33.0
core with zero Mathlib and zero banned phrases): Cayley vs Euler algebraic structure from
`PathSumCayleyEulerStep.lean` and `U1QuadraticTowerAndCayleyStone.lean`.

Terms used: `S0_lean_core_host`.
AuthorityEffect: None.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace WitnessedDifference.DiscreteSchrodingerRefinement

open WitnessedDifference.FiniteHermitianization
open WitnessedDifference.ConstructiveRationalHost

section ConstructiveRingTactics
open Lean.Grind

theorem f_add_left_comm {R : Type} [CommRing R] (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← Semiring.add_assoc, Semiring.add_comm a b, Semiring.add_assoc]

theorem f_mul_left_comm {R : Type} [CommRing R] (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← Semiring.mul_assoc, CommRing.mul_comm a b, Semiring.mul_assoc]

theorem f_add_neg_cancel_left {R : Type} [CommRing R] (a b : R) : a + (-a + b) = b := by
  rw [← Semiring.add_assoc, AddCommGroup.add_neg_cancel, AddCommMonoid.zero_add]

theorem f_neg_add_cancel_left {R : Type} [CommRing R] (a b : R) : -a + (a + b) = b := by
  rw [← Semiring.add_assoc, AddCommGroup.neg_add_cancel, AddCommMonoid.zero_add]

theorem f_cancel_1 {R : Type} [CommRing R] (a b : R) : a + (b + -a) = b := by
  rw [f_add_left_comm, AddCommGroup.add_neg_cancel, Semiring.add_zero]
theorem f_cancel_1b {R : Type} [CommRing R] (a b c : R) : a + (b + (-a + c)) = b + c := by
  rw [f_add_left_comm, f_add_neg_cancel_left]
theorem f_cancel_2 {R : Type} [CommRing R] (a b c : R) : a + (b + (c + -a)) = b + c := by
  rw [f_add_left_comm, f_cancel_1]
theorem f_cancel_2b {R : Type} [CommRing R] (a b c d : R) : a + (b + (c + (-a + d))) = b + (c + d) := by
  rw [f_add_left_comm, f_cancel_1b]
theorem f_cancel_3 {R : Type} [CommRing R] (a b c d : R) : a + (b + (c + (d + -a))) = b + (c + d) := by
  rw [f_add_left_comm, f_cancel_2]
theorem f_cancel_3b {R : Type} [CommRing R] (a b c d e : R) : a + (b + (c + (d + (-a + e)))) = b + (c + (d + e)) := by
  rw [f_add_left_comm, f_cancel_2b]
theorem f_cancel_4 {R : Type} [CommRing R] (a b c d e : R) : a + (b + (c + (d + (e + -a)))) = b + (c + (d + e)) := by
  rw [f_add_left_comm, f_cancel_3]
theorem f_cancel_4b {R : Type} [CommRing R] (a b c d e f : R) : a + (b + (c + (d + (e + (-a + f))))) = b + (c + (d + (e + f))) := by
  rw [f_add_left_comm, f_cancel_3b]
theorem f_cancel_5 {R : Type} [CommRing R] (a b c d e f : R) : a + (b + (c + (d + (e + (f + -a))))) = b + (c + (d + (e + f))) := by
  rw [f_add_left_comm, f_cancel_4]
theorem f_cancel_5b {R : Type} [CommRing R] (a b c d e f g : R) : a + (b + (c + (d + (e + (f + (-a + g)))))) = b + (c + (d + (e + (f + g)))) := by
  rw [f_add_left_comm, f_cancel_4b]
theorem f_cancel_6 {R : Type} [CommRing R] (a b c d e f g : R) : a + (b + (c + (d + (e + (f + (g + -a)))))) = b + (c + (d + (e + (f + g)))) := by
  rw [f_add_left_comm, f_cancel_5]
theorem f_cancel_6b {R : Type} [CommRing R] (a b c d e f g h : R) : a + (b + (c + (d + (e + (f + (g + (-a + h))))))) = b + (c + (d + (e + (f + (g + h))))) := by
  rw [f_add_left_comm, f_cancel_5b]

theorem f_ncancel_1 {R : Type} [CommRing R] (a b : R) : -a + (b + a) = b := by
  rw [f_add_left_comm, AddCommGroup.neg_add_cancel, Semiring.add_zero]
theorem f_ncancel_1b {R : Type} [CommRing R] (a b c : R) : -a + (b + (a + c)) = b + c := by
  rw [f_add_left_comm, f_neg_add_cancel_left]
theorem f_ncancel_2 {R : Type} [CommRing R] (a b c : R) : -a + (b + (c + a)) = b + c := by
  rw [f_add_left_comm, f_ncancel_1]
theorem f_ncancel_2b {R : Type} [CommRing R] (a b c d : R) : -a + (b + (c + (a + d))) = b + (c + d) := by
  rw [f_add_left_comm, f_ncancel_1b]
theorem f_ncancel_3 {R : Type} [CommRing R] (a b c d : R) : -a + (b + (c + (d + a))) = b + (c + d) := by
  rw [f_add_left_comm, f_ncancel_2]
theorem f_ncancel_3b {R : Type} [CommRing R] (a b c d e : R) : -a + (b + (c + (d + (a + e)))) = b + (c + (d + e)) := by
  rw [f_add_left_comm, f_ncancel_2b]
theorem f_ncancel_4 {R : Type} [CommRing R] (a b c d e : R) : -a + (b + (c + (d + (e + a)))) = b + (c + (d + e)) := by
  rw [f_add_left_comm, f_ncancel_3]
theorem f_ncancel_4b {R : Type} [CommRing R] (a b c d e f : R) : -a + (b + (c + (d + (e + (a + f))))) = b + (c + (d + (e + f))) := by
  rw [f_add_left_comm, f_ncancel_3b]
theorem f_ncancel_5 {R : Type} [CommRing R] (a b c d e f : R) : -a + (b + (c + (d + (e + (f + a))))) = b + (c + (d + (e + f))) := by
  rw [f_add_left_comm, f_ncancel_4]
theorem f_ncancel_5b {R : Type} [CommRing R] (a b c d e f g : R) : -a + (b + (c + (d + (e + (f + (a + g)))))) = b + (c + (d + (e + (f + g)))) := by
  rw [f_add_left_comm, f_ncancel_4b]
theorem f_ncancel_6 {R : Type} [CommRing R] (a b c d e f g : R) : -a + (b + (c + (d + (e + (f + (g + a)))))) = b + (c + (d + (e + (f + g)))) := by
  rw [f_add_left_comm, f_ncancel_5]
theorem f_ncancel_6b {R : Type} [CommRing R] (a b c d e f g h : R) : -a + (b + (c + (d + (e + (f + (g + (a + h))))))) = b + (c + (d + (e + (f + (g + h))))) := by
  rw [f_add_left_comm, f_ncancel_5b]

theorem f_two_mul {R : Type} [CommRing R] (a : R) : (2 : R) * a = a + a := by
  have h2 : (2 : R) = 1 + 1 := Semiring.ofNat_succ 1
  rw [h2, Semiring.right_distrib, Semiring.one_mul]

theorem f_mul_two {R : Type} [CommRing R] (a : R) : a * (2 : R) = a + a := by
  rw [CommRing.mul_comm, f_two_mul]

theorem f_eq_of_sub_eq_zero {R : Type} [CommRing R] {a b : R} (h : a - b = 0) : a = b := by
  have h1 : a - b + b = 0 + b := congrArg (· + b) h
  rw [Ring.sub_eq_add_neg, Semiring.add_assoc, AddCommGroup.neg_add_cancel, Semiring.add_zero, AddCommMonoid.zero_add] at h1
  exact h1

theorem q_ncancel_1 (a b : Q) : -a + (b + a) = b := f_ncancel_1 a b
theorem q_ncancel_1b (a b c : Q) : -a + (b + (a + c)) = b + c := f_ncancel_1b a b c
theorem q_ncancel_2 (a b c : Q) : -a + (b + (c + a)) = b + c := f_ncancel_2 a b c
theorem q_ncancel_2b (a b c d : Q) : -a + (b + (c + (a + d))) = b + (c + d) := f_ncancel_2b a b c d
theorem q_ncancel_3 (a b c d : Q) : -a + (b + (c + (d + a))) = b + (c + d) := f_ncancel_3 a b c d
theorem q_ncancel_3b (a b c d e : Q) : -a + (b + (c + (d + (a + e)))) = b + (c + (d + e)) := f_ncancel_3b a b c d e
theorem q_ncancel_4 (a b c d e : Q) : -a + (b + (c + (d + (e + a)))) = b + (c + (d + e)) := f_ncancel_4 a b c d e
theorem q_ncancel_4b (a b c d e f : Q) : -a + (b + (c + (d + (e + (a + f))))) = b + (c + (d + (e + f))) := f_ncancel_4b a b c d e f
theorem q_ncancel_5 (a b c d e f : Q) : -a + (b + (c + (d + (e + (f + a))))) = b + (c + (d + (e + f))) := f_ncancel_5 a b c d e f
theorem q_ncancel_5b (a b c d e f g : Q) : -a + (b + (c + (d + (e + (f + (a + g)))))) = b + (c + (d + (e + (f + g)))) := f_ncancel_5b a b c d e f g
theorem q_ncancel_6 (a b c d e f g : Q) : -a + (b + (c + (d + (e + (f + (g + a)))))) = b + (c + (d + (e + (f + g)))) := f_ncancel_6 a b c d e f g
theorem q_ncancel_6b (a b c d e f g h : Q) : -a + (b + (c + (d + (e + (f + (g + (a + h))))))) = b + (c + (d + (e + (f + (g + h))))) := f_ncancel_6b a b c d e f g h

instance qAddAssocInst : Std.Associative (fun a b : Q => a + b) := ⟨Q.add_assoc⟩
instance qAddCommInst : Std.Commutative (fun a b : Q => a + b) := ⟨Q.add_comm⟩
instance qMulAssocInst : Std.Associative (fun a b : Q => a * b) := ⟨Q.mul_assoc⟩
instance qMulCommInst : Std.Commutative (fun a b : Q => a * b) := ⟨Q.mul_comm⟩

instance commRingAddAssocInst {R : Type} [CommRing R] : Std.Associative (fun a b : R => a + b) := ⟨Semiring.add_assoc⟩
instance commRingAddCommInst {R : Type} [CommRing R] : Std.Commutative (fun a b : R => a + b) := ⟨Semiring.add_comm⟩
instance commRingMulAssocInst {R : Type} [CommRing R] : Std.Associative (fun a b : R => a * b) := ⟨Semiring.mul_assoc⟩
instance commRingMulCommInst {R : Type} [CommRing R] : Std.Commutative (fun a b : R => a * b) := ⟨CommRing.mul_comm⟩

theorem f_eq_of_add_right {R : Type} [CommRing R] {a b : R} (c : R) (h : a + c = b + c) : a = b := by
  have h1 := congrArg (· + -c) h
  rw [Semiring.add_assoc, Semiring.add_assoc, AddCommGroup.add_neg_cancel, Semiring.add_zero, Semiring.add_zero] at h1
  exact h1

theorem q_eq_of_add_right {a b : Q} (c : Q) (h : a + c = b + c) : a = b :=
  f_eq_of_add_right c h

theorem f_ofNat_add {R : Type} [CommRing R] (m n : Nat) :
    (OfNat.ofNat m : R) + OfNat.ofNat n = OfNat.ofNat (m + n) := by
  induction n with
  | zero =>
    rw [Nat.add_zero]
    exact Semiring.add_zero (OfNat.ofNat m : R)
  | succ k ih =>
    rw [Semiring.ofNat_succ k, ← Semiring.add_assoc, ih, ← Semiring.ofNat_succ (m + k)]
    rfl

theorem f_ofNat_mul {R : Type} [CommRing R] (m n : Nat) :
    (OfNat.ofNat m : R) * OfNat.ofNat n = OfNat.ofNat (m * n) := by
  induction n with
  | zero =>
    rw [Nat.mul_zero]
    exact Semiring.mul_zero (OfNat.ofNat m : R)
  | succ k ih =>
    rw [Semiring.ofNat_succ k, Semiring.left_distrib, Semiring.mul_one, ih, f_ofNat_add, Nat.mul_succ]

macro "q_expand" : tactic =>
  `(tactic| (
    try simp only [
      Q.div_def, Q.inv_mul_rev, Q.sub_eq_add_neg,
      Q.mul_add, Q.add_mul, Q.mul_sub, Q.sub_mul,
      Q.mul_neg, Q.neg_mul,
      Q.neg_add, Q.neg_neg, Q.neg_zero,
      Q.one_mul, Q.mul_one, Q.zero_mul, Q.mul_zero,
      Q.add_zero, Q.zero_add]))

macro "q_fast" : tactic =>
  `(tactic| (
    q_expand;
    first
    | done
    | ac_rfl
    | (try simp only [Q.two_mul, Q.mul_two, Q.mul_add, Q.add_mul, Q.mul_neg, Q.neg_mul, Q.neg_add, Q.neg_neg];
       first
       | done
       | ac_rfl
       | (try simp only [Q.mul_assoc, Q.mul_comm, Q.mul_left_comm];
          try simp only [
            Q.add_assoc, Q.add_comm, Q.add_left_comm,
            Q.add_neg_cancel, Q.neg_add_cancel,
            Q.add_neg_cancel_left, Q.neg_add_cancel_left,
            Q.cancel_1, Q.cancel_1b, Q.cancel_2, Q.cancel_2b,
            q_ncancel_1, q_ncancel_1b, q_ncancel_2, q_ncancel_2b,
            Q.add_zero, Q.zero_add];
          done))))

macro "f_expand" : tactic =>
  `(tactic| (
    try simp only [
      Field.div_eq_mul_inv, Ring.sub_eq_add_neg,
      Semiring.left_distrib, Semiring.right_distrib,
      Ring.mul_neg, Ring.neg_mul,
      AddCommGroup.neg_add, AddCommGroup.neg_neg, AddCommGroup.neg_zero,
      Semiring.one_mul, Semiring.mul_one, Semiring.zero_mul, Semiring.mul_zero,
      Semiring.add_zero, AddCommMonoid.zero_add]))

macro "f_fast" : tactic =>
  `(tactic| (
    f_expand;
    first
    | done
    | ac_rfl
    | (try simp only [f_two_mul, f_mul_two, Semiring.left_distrib, Semiring.right_distrib, Ring.mul_neg, Ring.neg_mul, AddCommGroup.neg_add, AddCommGroup.neg_neg];
       first
       | done
       | ac_rfl
       | (try simp only [Semiring.mul_assoc, CommRing.mul_comm, f_mul_left_comm];
          try simp only [
            Semiring.add_assoc, Semiring.add_comm, f_add_left_comm,
            AddCommGroup.add_neg_cancel, AddCommGroup.neg_add_cancel,
            f_add_neg_cancel_left, f_neg_add_cancel_left,
            f_cancel_1, f_cancel_1b, f_cancel_2, f_cancel_2b,
            f_ncancel_1, f_ncancel_1b, f_ncancel_2, f_ncancel_2b,
            Semiring.add_zero, AddCommMonoid.zero_add];
          done))))

macro "q_ac" : tactic =>
  `(tactic| (
    q_expand;
    try simp only [Q.mul_assoc, Q.mul_comm, Q.mul_left_comm];
    try simp only [Q.add_assoc, Q.add_comm, Q.add_left_comm]))

macro "f_ac" : tactic =>
  `(tactic| (
    f_expand;
    try simp only [Lean.Grind.Semiring.mul_assoc, Lean.Grind.CommRing.mul_comm, f_mul_left_comm];
    try simp only [Lean.Grind.Semiring.add_assoc, Lean.Grind.Semiring.add_comm, f_add_left_comm]))

macro "nat_ring_core" : tactic =>
  `(tactic| (
    try simp only [
      Nat.mul_add, Nat.add_mul,
      Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.mul_zero,
      Nat.add_zero, Nat.zero_add,
      Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm];
    first | done | omega))

macro "cring" : tactic =>
  `(tactic| (
    first
    | q_fast
    | f_fast
    | nat_ring_core
    | (int_ring; done)))

end ConstructiveRingTactics

/-! ## Section 1: Constructive Rational Helpers, `GaussianRat` Field, and Finite Sums -/

def natToQ (n : Nat) : Q := Q.ofInt (Int.ofNat n)

def powQ (r : Q) : Nat → Q
  | 0 => 1
  | n + 1 => powQ r n * r

theorem natToQ_zero : natToQ 0 = 0 := rfl
theorem natToQ_one : natToQ 1 = 1 := rfl
theorem natToQ_two : natToQ 2 = 2 := rfl

theorem natToQ_add (m n : Nat) : natToQ (m + n) = natToQ m + natToQ n := by
  change Q.ofInt (↑(m + n) : Int) = Q.ofInt (↑m : Int) + Q.ofInt (↑n : Int)
  rw [Int.natCast_add, ConstructiveRationalHost.ofInt_add]

theorem natToQ_succ (n : Nat) : natToQ (n + 1) = natToQ n + 1 :=
  natToQ_add n 1

theorem natToQ_mul (m n : Nat) : natToQ (m * n) = natToQ m * natToQ n := by
  change Q.ofInt (Int.ofNat (m * n)) = Q.ofInt (Int.ofNat m) * Q.ofInt (Int.ofNat n)
  apply Quotient.sound
  change RawRat.equiv (RawRat.ofInt (Int.ofNat (m * n)))
    (RawRat.mul (RawRat.ofInt (Int.ofNat m)) (RawRat.ofInt (Int.ofNat n)))
  dsimp [RawRat.equiv, RawRat.ofInt, RawRat.mul]

theorem natToQ_pos {n : Nat} (hn : 0 < n) : (0 : Q) < natToQ n := by
  change (0 : Int) * 1 < (↑n : Int) * 1
  rw [Int.zero_mul, Int.mul_one]
  exact Int.natCast_pos.mpr hn

theorem natToQ_nonneg (n : Nat) : (0 : Q) ≤ natToQ n := by
  change (0 : Int) * 1 ≤ Int.ofNat n * 1
  rw [Int.zero_mul, Int.mul_one]
  exact Int.natCast_nonneg n

theorem natToQ_ne_zero {n : Nat} (hn : 0 < n) : natToQ n ≠ 0 :=
  Q.ne_of_gt (natToQ_pos hn)

theorem natToQ_le_natToQ {m n : Nat} (h : m ≤ n) : natToQ m ≤ natToQ n := by
  change Int.ofNat m * 1 ≤ Int.ofNat n * 1
  rw [Int.mul_one, Int.mul_one]
  exact Int.ofNat_le.mpr h

theorem q_le_of_lt {a b : Q} (h : a < b) : a ≤ b :=
  ((ConstructiveRationalHost.lawfulLT.lt_iff a b).mp h).1

theorem q_lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  have h1' := (ConstructiveRationalHost.lawfulLT.lt_iff a b).mp h1
  apply (ConstructiveRationalHost.lawfulLT.lt_iff a c).mpr
  refine ⟨ConstructiveRationalHost.le_trans h1'.1 h2, ?_⟩
  intro hca
  exact h1'.2 (ConstructiveRationalHost.le_trans h2 hca)

theorem q_add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  rw [Q.le_iff_sub_nonneg] at h1 h2 ⊢
  have hid : (b + d) - (a + c) = (b - a) + (d - c) := by cring
  rw [hid]
  exact Q.add_nonneg h1 h2

theorem q_mul_le_mul_of_nonneg_left {a b c : Q} (hc : 0 ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b := by
  rw [Q.le_iff_sub_nonneg] at hab ⊢
  have hid : c * b - c * a = c * (b - a) := by cring
  rw [hid]
  exact Q.mul_nonneg hc hab

theorem q_mul_le_mul_of_nonneg_right {a b c : Q} (hc : 0 ≤ c) (hab : a ≤ b) :
    a * c ≤ b * c := by
  rw [Q.mul_comm a c, Q.mul_comm b c]
  exact q_mul_le_mul_of_nonneg_left hc hab

theorem q_div_le_div_of_pos_right {a b c : Q} (hc : 0 < c) (hab : a ≤ b) :
    a / c ≤ b / c := by
  rw [Q.div_def, Q.div_def]
  exact q_mul_le_mul_of_nonneg_right (q_le_of_lt (Q.inv_pos.mpr hc)) hab

theorem q_div_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Q.div_def]
  exact Q.mul_nonneg ha (q_le_of_lt (Q.inv_pos.mpr hb))

theorem q_le_of_two_mul_le {a b : Q} (h : 2 * a ≤ 2 * b) : a ≤ b :=
  Q.le_of_mul_le_mul_left h (by decide : (0 : Q) < 2)

theorem powQ_nonneg {r : Q} (hr : 0 ≤ r) (n : Nat) : 0 ≤ powQ r n := by
  induction n with
  | zero => exact (by decide : (0 : Q) ≤ 1)
  | succ n ih => exact Q.mul_nonneg ih hr

theorem powQ_pos {r : Q} (hr : 0 < r) (n : Nat) : 0 < powQ r n := by
  induction n with
  | zero => exact (by decide : (0 : Q) < 1)
  | succ n ih => exact Q.mul_pos ih hr

theorem powQ_div (r s : Q) (n : Nat) : powQ (r / s) n = powQ r n / powQ s n := by
  induction n with
  | zero => simp only [powQ, Q.div_one]
  | succ n ih => simp only [powQ, ih, Q.div_mul_div]

/-! ### Constructive `GaussianRat` Field Operations -/

def gOfQ (q : Q) : GaussianRat := ⟨q, 0⟩
def gsub (z w : GaussianRat) : GaussianRat := ⟨z.re - w.re, z.im - w.im⟩
def gscale (q : Q) (z : GaussianRat) : GaussianRat := ⟨q * z.re, q * z.im⟩
def ginv (z : GaussianRat) : GaussianRat := ⟨z.re / gnorm z, -z.im / gnorm z⟩
def gdiv (z w : GaussianRat) : GaussianRat := gmul z (ginv w)

def gpow (z : GaussianRat) : Nat → GaussianRat
  | 0 => gone
  | n + 1 => gmul (gpow z n) z

theorem gadd_comm (z w : GaussianRat) : gadd z w = gadd w z := by
  cases z; cases w; apply gaussian_ext <;> simp only [gadd] <;> cring

theorem gadd_assoc (a b c : GaussianRat) : gadd (gadd a b) c = gadd a (gadd b c) := by
  cases a; cases b; cases c; apply gaussian_ext <;> simp only [gadd] <;> cring

theorem gzero_add (z : GaussianRat) : gadd gzero z = z := by
  cases z; apply gaussian_ext <;> simp only [gadd, gzero] <;> cring

theorem gadd_zero (z : GaussianRat) : gadd z gzero = z := by
  cases z; apply gaussian_ext <;> simp only [gadd, gzero] <;> cring

theorem gadd_neg_cancel (z : GaussianRat) : gadd z (gneg z) = gzero := by
  cases z; apply gaussian_ext <;> simp only [gadd, gneg, gzero] <;> cring

theorem gsub_eq_add_neg (z w : GaussianRat) : gsub z w = gadd z (gneg w) := by
  cases z; cases w; apply gaussian_ext <;> simp only [gsub, gadd, gneg] <;> cring

theorem gsub_self (z : GaussianRat) : gsub z z = gzero := by
  cases z; apply gaussian_ext <;> simp only [gsub, gzero] <;> cring

theorem gmul_comm (z w : GaussianRat) : gmul z w = gmul w z := by
  cases z; cases w; apply gaussian_ext <;> simp only [gmul] <;> cring

theorem gmul_zero (z : GaussianRat) : gmul z gzero = gzero := by
  cases z; apply gaussian_ext <;> simp only [gmul, gzero] <;> cring

theorem gzero_mul (z : GaussianRat) : gmul gzero z = gzero := by
  cases z; apply gaussian_ext <;> simp only [gmul, gzero] <;> cring

theorem gmul_add (a b c : GaussianRat) : gmul a (gadd b c) = gadd (gmul a b) (gmul a c) := by
  cases a; cases b; cases c; apply gaussian_ext <;> simp only [gmul, gadd] <;> cring

theorem gadd_mul (a b c : GaussianRat) : gmul (gadd a b) c = gadd (gmul a c) (gmul b c) := by
  cases a; cases b; cases c; apply gaussian_ext <;> simp only [gmul, gadd] <;> cring

theorem gmul_sub (a b c : GaussianRat) : gmul a (gsub b c) = gsub (gmul a b) (gmul a c) := by
  cases a; cases b; cases c; apply gaussian_ext <;> simp only [gmul, gsub] <;> cring

theorem gsub_mul (a b c : GaussianRat) : gmul (gsub a b) c = gsub (gmul a c) (gmul b c) := by
  cases a; cases b; cases c; apply gaussian_ext <;> simp only [gmul, gsub] <;> cring

theorem gneg_neg (a : GaussianRat) : gneg (gneg a) = a := by
  cases a; apply gaussian_ext <;> simp only [gneg] <;> cring

theorem gscale_eq_gmul (q : Q) (z : GaussianRat) : gscale q z = gmul (gOfQ q) z := by
  cases z; apply gaussian_ext <;> simp only [gscale, gmul, gOfQ] <;> cring

theorem gnorm_gscale (q : Q) (z : GaussianRat) : gnorm (gscale q z) = (q * q) * gnorm z := by
  cases z; simp only [gnorm, gscale]; cring

theorem gnorm_gone : gnorm gone = 1 := by decide

theorem gnorm_pos_of_ne_zero {z : GaussianRat} (hz : z ≠ gzero) : 0 < gnorm z :=
  Q.pos_of_nonneg_of_ne_zero (gnorm_nonnegative z) (fun h => hz ((gnorm_eq_zero_iff z).mp h))

theorem gmul_ginv_cancel {z : GaussianRat} (hz : z ≠ gzero) : gmul z (ginv z) = gone := by
  have hn : gnorm z ≠ 0 := Q.ne_of_gt (gnorm_pos_of_ne_zero hz)
  rcases z with ⟨a, b⟩
  dsimp [gnorm] at hn
  apply gaussian_ext
  · change a * (a / (a * a + b * b)) - b * (-b / (a * a + b * b)) = 1
    have h1 : a * (a / (a * a + b * b)) - b * (-b / (a * a + b * b)) = (a * a + b * b) * (a * a + b * b)⁻¹ := by cring
    rw [h1, Q.mul_inv_cancel _ hn]
  · change a * (-b / (a * a + b * b)) + b * (a / (a * a + b * b)) = 0
    cring

theorem ginv_gmul_cancel {z : GaussianRat} (hz : z ≠ gzero) : gmul (ginv z) z = gone := by
  rw [gmul_comm, gmul_ginv_cancel hz]

theorem gnorm_ginv {z : GaussianRat} (hz : z ≠ gzero) : gnorm (ginv z) = (gnorm z)⁻¹ := by
  have hn : gnorm z ≠ 0 := Q.ne_of_gt (gnorm_pos_of_ne_zero hz)
  have h1 : gnorm z * gnorm (ginv z) = 1 := by
    rw [← gnorm_mul, gmul_ginv_cancel hz, gnorm_gone]
  calc gnorm (ginv z) = (gnorm z)⁻¹ * (gnorm z * gnorm (ginv z)) := by
        rw [← Q.mul_assoc, Q.inv_mul_cancel _ hn, Q.one_mul]
    _ = (gnorm z)⁻¹ := by rw [h1, Q.mul_one]

theorem gnorm_add_expand (z w : GaussianRat) :
    gnorm (gadd z w) = gnorm z + 2 * (z.re * w.re + z.im * w.im) + gnorm w := by
  cases z; cases w; simp only [gnorm, gadd]; cring

theorem gnorm_sub_expand (z w : GaussianRat) :
    gnorm (gsub z w) = gnorm z - 2 * (z.re * w.re + z.im * w.im) + gnorm w := by
  cases z; cases w; simp only [gnorm, gsub]; cring

/-! ### Generic Finite Sums on `Fin N` -/

def sumFinAux {α : Type} (z : α) (add : α → α → α) {N : Nat} (f : Fin N → α) :
    (k : Nat) → k ≤ N → α
  | 0, _ => z
  | k + 1, hk => add (sumFinAux z add f k (Nat.le_of_succ_le hk)) (f ⟨k, hk⟩)

def sumFin {α : Type} (z : α) (add : α → α → α) {N : Nat} (f : Fin N → α) : α :=
  sumFinAux z add f N (Nat.le_refl N)

theorem sumFinAux_congr {α : Type} (z : α) (add : α → α → α) {N : Nat} (f g : Fin N → α)
    (h : ∀ i, f i = g i) : ∀ (k : Nat) (hk : k ≤ N),
      sumFinAux z add f k hk = sumFinAux z add g k hk
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [sumFinAux]
    rw [sumFinAux_congr z add f g h k (Nat.le_of_succ_le hk), h ⟨k, hk⟩]

theorem sumFin_congr {α : Type} (z : α) (add : α → α → α) {N : Nat} (f g : Fin N → α)
    (h : ∀ i, f i = g i) : sumFin z add f = sumFin z add g :=
  sumFinAux_congr z add f g h N (Nat.le_refl N)

theorem sumFinAux_zero {α : Type} (z : α) (add : α → α → α) (hadd0 : add z z = z) {N : Nat} :
    ∀ (k : Nat) (hk : k ≤ N), sumFinAux z add (fun _ : Fin N => z) k hk = z
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [sumFinAux]
    rw [sumFinAux_zero z add hadd0 k (Nat.le_of_succ_le hk), hadd0]

theorem sumFin_zero {α : Type} (z : α) (add : α → α → α) (hadd0 : add z z = z) {N : Nat} :
    sumFin z add (fun _ : Fin N => z) = z :=
  sumFinAux_zero z add hadd0 N (Nat.le_refl N)

theorem sumFinAux_add {α : Type} (z : α) (add : α → α → α)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hcomm : ∀ a b, add a b = add b a)
    (hzero : add z z = z)
    {N : Nat} (f g : Fin N → α) :
    ∀ (k : Nat) (hk : k ≤ N),
      sumFinAux z add (fun i => add (f i) (g i)) k hk =
        add (sumFinAux z add f k hk) (sumFinAux z add g k hk)
  | 0, _ => hzero.symm
  | k + 1, hk => by
    simp only [sumFinAux]
    rw [sumFinAux_add z add hassoc hcomm hzero f g k (Nat.le_of_succ_le hk)]
    let A := sumFinAux z add f k (Nat.le_of_succ_le hk)
    let B := sumFinAux z add g k (Nat.le_of_succ_le hk)
    let C := f ⟨k, hk⟩
    let D := g ⟨k, hk⟩
    calc add (add A B) (add C D)
      _ = add A (add B (add C D)) := hassoc A B (add C D)
      _ = add A (add (add B C) D) := by rw [← hassoc B C D]
      _ = add A (add (add C B) D) := by rw [hcomm B C]
      _ = add A (add C (add B D)) := by rw [hassoc C B D]
      _ = add (add A C) (add B D) := (hassoc A C (add B D)).symm

theorem sumFin_add {α : Type} (z : α) (add : α → α → α)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hcomm : ∀ a b, add a b = add b a)
    (hzero : add z z = z)
    {N : Nat} (f g : Fin N → α) :
    sumFin z add (fun i => add (f i) (g i)) = add (sumFin z add f) (sumFin z add g) :=
  sumFinAux_add z add hassoc hcomm hzero f g N (Nat.le_refl N)

theorem sumFinAux_hom {α β : Type} (za : α) (adda : α → α → α) (zb : β) (addb : β → β → β)
    (φ : α → β) (h0 : φ za = zb) (hadd : ∀ x y, φ (adda x y) = addb (φ x) (φ y))
    {N : Nat} (f : Fin N → α) :
    ∀ (k : Nat) (hk : k ≤ N),
      φ (sumFinAux za adda f k hk) = sumFinAux zb addb (fun i => φ (f i)) k hk
  | 0, _ => h0
  | k + 1, hk => by
    simp only [sumFinAux]
    rw [hadd, sumFinAux_hom za adda zb addb φ h0 hadd f k (Nat.le_of_succ_le hk)]

theorem sumFin_hom {α β : Type} (za : α) (adda : α → α → α) (zb : β) (addb : β → β → β)
    (φ : α → β) (h0 : φ za = zb) (hadd : ∀ x y, φ (adda x y) = addb (φ x) (φ y))
    {N : Nat} (f : Fin N → α) :
    φ (sumFin za adda f) = sumFin zb addb (fun i => φ (f i)) :=
  sumFinAux_hom za adda zb addb φ h0 hadd f N (Nat.le_refl N)

theorem sumFinAux_swap {α : Type} (z : α) (add : α → α → α)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hcomm : ∀ a b, add a b = add b a)
    (hzero : add z z = z)
    {M N : Nat} (f : Fin M → Fin N → α) :
    ∀ (k : Nat) (hk : k ≤ M),
      sumFinAux z add (fun i => sumFin z add (fun j => f i j)) k hk =
        sumFin z add (fun j => sumFinAux z add (fun i => f i j) k hk)
  | 0, _ => (sumFin_zero z add hzero).symm
  | k + 1, hk => by
    simp only [sumFinAux]
    rw [sumFinAux_swap z add hassoc hcomm hzero f k (Nat.le_of_succ_le hk)]
    rw [← sumFin_add z add hassoc hcomm hzero]

theorem sumFin_swap {α : Type} (z : α) (add : α → α → α)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hcomm : ∀ a b, add a b = add b a)
    (hzero : add z z = z)
    {M N : Nat} (f : Fin M → Fin N → α) :
    sumFin z add (fun i => sumFin z add (fun j => f i j)) =
      sumFin z add (fun j => sumFin z add (fun i => f i j)) :=
  sumFinAux_swap z add hassoc hcomm hzero f M (Nat.le_refl M)

theorem sumFinAux_delta {α : Type} (z : α) (add : α → α → α)
    (hadd_z : ∀ x, add x z = x) (hz_add : ∀ x, add z x = x)
    {N : Nat} (i : Fin N) (a : α) :
    ∀ (k : Nat) (hk : k ≤ N),
      sumFinAux z add (fun j : Fin N => if j = i then a else z) k hk =
        if i.val < k then a else z
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [sumFinAux]
    rw [sumFinAux_delta z add hadd_z hz_add i a k (Nat.le_of_succ_le hk)]
    by_cases hlt : i.val < k
    · have hne : (⟨k, hk⟩ : Fin N) ≠ i := by
        intro h; have hv : k = i.val := congrArg Fin.val h; omega
      have hlt2 : i.val < k + 1 := by omega
      rw [if_pos hlt, if_neg hne, if_pos hlt2, hadd_z]
    · by_cases heq : i.val = k
      · have hfin : (⟨k, hk⟩ : Fin N) = i := Fin.ext heq.symm
        have hlt2 : i.val < k + 1 := by omega
        rw [if_neg hlt, if_pos hfin, if_pos hlt2, hz_add]
      · have hne : (⟨k, hk⟩ : Fin N) ≠ i := by
          intro h; apply heq; exact (congrArg Fin.val h).symm
        have hlt2 : ¬ i.val < k + 1 := by omega
        rw [if_neg hlt, if_neg hne, if_neg hlt2, hadd_z]

theorem sumFin_delta {α : Type} (z : α) (add : α → α → α)
    (hadd_z : ∀ x, add x z = x) (hz_add : ∀ x, add z x = x)
    {N : Nat} (i : Fin N) (a : α) :
    sumFin z add (fun j : Fin N => if j = i then a else z) = a := by
  unfold sumFin
  rw [sumFinAux_delta z add hadd_z hz_add i a N (Nat.le_refl N), if_pos i.isLt]

theorem sumFin_delta_right {α : Type} (z : α) (add : α → α → α)
    (hadd_z : ∀ x, add x z = x) (hz_add : ∀ x, add z x = x)
    {N : Nat} (i : Fin N) (a : α) :
    sumFin z add (fun j : Fin N => if i = j then a else z) = a := by
  rw [sumFin_congr z add _ (fun j => if j = i then a else z) (fun j => by
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := fun e => h e.symm; simp [h, h'])]
  exact sumFin_delta z add hadd_z hz_add i a

theorem sumFin_bij {α : Type} (z : α) (add : α → α → α)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hcomm : ∀ a b, add a b = add b a)
    (hadd_z : ∀ x, add x z = x) (hz_add : ∀ x, add z x = x)
    {N : Nat} (σ τ : Fin N → Fin N)
    (hστ : ∀ i, σ (τ i) = i) (hτσ : ∀ i, τ (σ i) = i) (f : Fin N → α) :
    sumFin z add (fun j => f (σ j)) = sumFin z add f := by
  have hzero : add z z = z := hadd_z z
  calc sumFin z add (fun j => f (σ j))
    _ = sumFin z add (fun j => sumFin z add (fun i => if i = σ j then f i else z)) := by
      apply sumFin_congr; intro j
      rw [sumFin_congr z add (fun i => if i = σ j then f i else z)
        (fun i => if i = σ j then f (σ j) else z) (fun i => by
          by_cases h : i = σ j
          · rw [if_pos h, if_pos h, h]
          · rw [if_neg h, if_neg h])]
      exact (sumFin_delta z add hadd_z hz_add (σ j) (f (σ j))).symm
    _ = sumFin z add (fun i => sumFin z add (fun j => if i = σ j then f i else z)) :=
      sumFin_swap z add hassoc hcomm hzero _
    _ = sumFin z add (fun i => sumFin z add (fun j => if j = τ i then f i else z)) := by
      apply sumFin_congr; intro i
      apply sumFin_congr; intro j
      by_cases h : i = σ j
      · have h' : j = τ i := by rw [h, hτσ]
        rw [if_pos h, if_pos h']
      · have h' : j ≠ τ i := by intro e; apply h; rw [e, hστ]
        rw [if_neg h, if_neg h']
    _ = sumFin z add f := by
      apply sumFin_congr; intro i
      exact sumFin_delta z add hadd_z hz_add (τ i) (f i)

/-! ### Specialized Sums for `Q` and `GaussianRat` -/

def sumFinQ {N : Nat} (f : Fin N → Q) : Q := sumFin (0 : Q) (· + ·) f
def sumFinG {N : Nat} (f : Fin N → GaussianRat) : GaussianRat := sumFin gzero gadd f

theorem sumFinQ_congr {N : Nat} (f g : Fin N → Q) (h : ∀ i, f i = g i) :
    sumFinQ f = sumFinQ g :=
  sumFin_congr 0 (· + ·) f g h

theorem sumFinQ_add {N : Nat} (f g : Fin N → Q) :
    sumFinQ (fun i => f i + g i) = sumFinQ f + sumFinQ g :=
  sumFin_add 0 (· + ·) Q.add_assoc Q.add_comm (Q.add_zero 0) f g

theorem sumFinQ_zero {N : Nat} : sumFinQ (fun _ : Fin N => (0 : Q)) = 0 :=
  sumFin_zero 0 (· + ·) (Q.add_zero 0)

theorem sumFinQ_mul_left {N : Nat} (c : Q) (f : Fin N → Q) :
    sumFinQ (fun i => c * f i) = c * sumFinQ f :=
  (sumFin_hom 0 (· + ·) 0 (· + ·) (fun x => c * x) (Q.mul_zero c) (Q.mul_add c) f).symm

theorem sumFinQ_mul_right {N : Nat} (c : Q) (f : Fin N → Q) :
    sumFinQ (fun i => f i * c) = sumFinQ f * c :=
  (sumFin_hom 0 (· + ·) 0 (· + ·) (fun x => x * c) (Q.zero_mul c) (fun x y => Q.add_mul x y c) f).symm

theorem sumFinQ_neg {N : Nat} (f : Fin N → Q) :
    sumFinQ (fun i => -f i) = -sumFinQ f :=
  (sumFin_hom 0 (· + ·) 0 (· + ·) Neg.neg Q.neg_zero Q.neg_add f).symm

theorem sumFinQ_sub {N : Nat} (f g : Fin N → Q) :
    sumFinQ (fun i => f i - g i) = sumFinQ f - sumFinQ g := by
  rw [sumFinQ_congr _ (fun i => f i + -g i) (fun i => Q.sub_eq_add_neg _ _)]
  rw [sumFinQ_add, sumFinQ_neg, ← Q.sub_eq_add_neg]

theorem sumFinQ_swap {M N : Nat} (f : Fin M → Fin N → Q) :
    sumFinQ (fun i => sumFinQ (fun j => f i j)) = sumFinQ (fun j => sumFinQ (fun i => f i j)) :=
  sumFin_swap 0 (· + ·) Q.add_assoc Q.add_comm (Q.add_zero 0) f

theorem sumFinQ_delta {N : Nat} (i : Fin N) (a : Q) :
    sumFinQ (fun j => if j = i then a else 0) = a :=
  sumFin_delta 0 (· + ·) Q.add_zero Q.zero_add i a

theorem sumFinQ_bij {N : Nat} (σ τ : Fin N → Fin N)
    (hστ : ∀ i, σ (τ i) = i) (hτσ : ∀ i, τ (σ i) = i) (f : Fin N → Q) :
    sumFinQ (fun j => f (σ j)) = sumFinQ f :=
  sumFin_bij 0 (· + ·) Q.add_assoc Q.add_comm Q.add_zero Q.zero_add σ τ hστ hτσ f

theorem sumFinQ_const {N : Nat} (c : Q) : sumFinQ (fun _ : Fin N => c) = natToQ N * c := by
  have haux : ∀ (k : Nat) (hk : k ≤ N),
      sumFinAux (0 : Q) (· + ·) (fun _ : Fin N => c) k hk = natToQ k * c := by
    intro k hk
    induction k with
    | zero => simp only [sumFinAux, natToQ_zero, Q.zero_mul]
    | succ k ih =>
      simp only [sumFinAux]
      rw [ih (Nat.le_of_succ_le hk), natToQ_succ]
      cring
  exact haux N (Nat.le_refl N)

theorem sumFinQ_nonneg {N : Nat} (f : Fin N → Q) (h : ∀ i, 0 ≤ f i) : 0 ≤ sumFinQ f := by
  have haux : ∀ (k : Nat) (hk : k ≤ N), 0 ≤ sumFinAux (0 : Q) (· + ·) f k hk := by
    intro k hk
    induction k with
    | zero => exact ConstructiveRationalHost.le_refl 0
    | succ k ih =>
      simp only [sumFinAux]
      exact Q.add_nonneg (ih (Nat.le_of_succ_le hk)) (h ⟨k, hk⟩)
  exact haux N (Nat.le_refl N)

theorem sumFinQ_le_sumFinQ {N : Nat} (f g : Fin N → Q) (h : ∀ i, f i ≤ g i) :
    sumFinQ f ≤ sumFinQ g := by
  rw [Q.le_iff_sub_nonneg, ← sumFinQ_sub]
  exact sumFinQ_nonneg _ (fun i => (Q.le_iff_sub_nonneg _ _).mp (h i))

theorem sumFinQ_le_of_nonneg_term {N : Nat} (f : Fin N → Q) (h : ∀ i, 0 ≤ f i) (i0 : Fin N) :
    f i0 ≤ sumFinQ f := by
  have h1 : f i0 = sumFinQ (fun j => if j = i0 then f i0 else 0) := (sumFinQ_delta i0 (f i0)).symm
  rw [h1]
  apply sumFinQ_le_sumFinQ
  intro j
  by_cases hj : j = i0
  · subst hj; simp [ConstructiveRationalHost.le_refl]
  · simp [hj, h j]

theorem sumFinQ_eq_zero_of_nonneg {N : Nat} (f : Fin N → Q) (h : ∀ i, 0 ≤ f i)
    (hsum : sumFinQ f = 0) (i0 : Fin N) : f i0 = 0 := by
  have hle : f i0 ≤ 0 := by
    rw [← hsum]
    exact sumFinQ_le_of_nonneg_term f h i0
  exact ConstructiveRationalHost.le_antisymm hle (h i0)

theorem sumFinQ_even_pair {N : Nat} (f : Fin (2 * N) → Q) :
    sumFinQ f =
      sumFinQ (fun j : Fin N =>
        f ⟨2 * j.val, by omega⟩ + f ⟨2 * j.val + 1, by omega⟩) := by
  have haux : ∀ (k : Nat) (hk : k ≤ N),
      sumFinAux (0 : Q) (· + ·) f (2 * k) (by omega) =
        sumFinAux (0 : Q) (· + ·)
          (fun j : Fin N => f ⟨2 * j.val, by omega⟩ + f ⟨2 * j.val + 1, by omega⟩) k hk := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      change sumFinAux (0 : Q) (· + ·) f ((2 * k + 1) + 1) (by omega) = _
      simp only [sumFinAux]
      rw [ih (Nat.le_of_succ_le hk), Q.add_assoc]
  exact haux N (Nat.le_refl N)

theorem sumFinQ_even_le {N : Nat} (f : Fin (2 * N) → Q) (hf : ∀ k, 0 ≤ f k) :
    sumFinQ (fun j : Fin N => f ⟨2 * j.val, by omega⟩) ≤ sumFinQ f := by
  rw [sumFinQ_even_pair]
  apply sumFinQ_le_sumFinQ
  intro j
  have h0 := hf ⟨2 * j.val + 1, by omega⟩
  have h1 := q_add_le_add (ConstructiveRationalHost.le_refl (f ⟨2 * j.val, by omega⟩)) h0
  rw [Q.add_zero] at h1
  exact h1

theorem sumFinG_congr {N : Nat} (f g : Fin N → GaussianRat) (h : ∀ i, f i = g i) :
    sumFinG f = sumFinG g :=
  sumFin_congr gzero gadd f g h

theorem sumFinG_empty (f : Fin 0 → GaussianRat) : sumFinG f = gzero := rfl

theorem sumFinG_add {N : Nat} (f g : Fin N → GaussianRat) :
    sumFinG (fun i => gadd (f i) (g i)) = gadd (sumFinG f) (sumFinG g) :=
  sumFin_add gzero gadd gadd_assoc gadd_comm (gadd_zero gzero) f g

theorem sumFinG_zero {N : Nat} : sumFinG (fun _ : Fin N => gzero) = gzero :=
  sumFin_zero gzero gadd (gadd_zero gzero)

theorem sumFinG_mul_left {N : Nat} (c : GaussianRat) (f : Fin N → GaussianRat) :
    sumFinG (fun i => gmul c (f i)) = gmul c (sumFinG f) :=
  (sumFin_hom gzero gadd gzero gadd (gmul c) (gmul_zero c) (gmul_add c) f).symm

theorem sumFinG_mul_right {N : Nat} (c : GaussianRat) (f : Fin N → GaussianRat) :
    sumFinG (fun i => gmul (f i) c) = gmul (sumFinG f) c :=
  (sumFin_hom gzero gadd gzero gadd (fun x => gmul x c) (gzero_mul c) (fun x y => gadd_mul x y c) f).symm

theorem sumFinG_swap {M N : Nat} (f : Fin M → Fin N → GaussianRat) :
    sumFinG (fun i => sumFinG (fun j => f i j)) = sumFinG (fun j => sumFinG (fun i => f i j)) :=
  sumFin_swap gzero gadd gadd_assoc gadd_comm (gadd_zero gzero) f

theorem sumFinG_delta {N : Nat} (i : Fin N) (a : GaussianRat) :
    sumFinG (fun j => if j = i then a else gzero) = a :=
  sumFin_delta gzero gadd gadd_zero gzero_add i a

theorem sumFinG_delta_right {N : Nat} (i : Fin N) (a : GaussianRat) :
    sumFinG (fun j => if i = j then a else gzero) = a :=
  sumFin_delta_right gzero gadd gadd_zero gzero_add i a

theorem sumFinG_re {N : Nat} (f : Fin N → GaussianRat) :
    (sumFinG f).re = sumFinQ (fun i => (f i).re) :=
  sumFin_hom gzero gadd (0 : Q) (· + ·) GaussianRat.re rfl (fun _ _ => rfl) f

theorem sumFinG_im {N : Nat} (f : Fin N → GaussianRat) :
    (sumFinG f).im = sumFinQ (fun i => (f i).im) :=
  sumFin_hom gzero gadd (0 : Q) (· + ·) GaussianRat.im rfl (fun _ _ => rfl) f

theorem sumFinG_gneg {N : Nat} (f : Fin N → GaussianRat) :
    sumFinG (fun i => gneg (f i)) = gneg (sumFinG f) :=
  (sumFin_hom gzero gadd gzero gadd gneg rfl (fun a b => by
    cases a; cases b; apply gaussian_ext <;> simp only [gneg, gadd] <;> cring) f).symm

theorem sumFinG_gsub {N : Nat} (f g : Fin N → GaussianRat) :
    sumFinG (fun i => gsub (f i) (g i)) = gsub (sumFinG f) (sumFinG g) := by
  rw [sumFinG_congr _ (fun i => gadd (f i) (gneg (g i))) (fun i => gsub_eq_add_neg _ _)]
  rw [sumFinG_add, sumFinG_gneg, ← gsub_eq_add_neg]

theorem sumFinG_gscale {N : Nat} (q : Q) (f : Fin N → GaussianRat) :
    sumFinG (fun i => gscale q (f i)) = gscale q (sumFinG f) := by
  rw [sumFinG_congr _ (fun i => gmul (gOfQ q) (f i)) (fun i => gscale_eq_gmul q (f i))]
  rw [sumFinG_mul_left, ← gscale_eq_gmul]

/-! ## Section 2: Vectors, Matrices, Constructive Gauss-Jordan Inverse, and `DER-15000` -/

abbrev VecN (N : Nat) := Fin N → GaussianRat
abbrev MatG (N : Nat) := Fin N → Fin N → GaussianRat

def vzeroG {N : Nat} : VecN N := fun _ => gzero
def vaddG {N : Nat} (x y : VecN N) : VecN N := fun i => gadd (x i) (y i)
def vsubG {N : Nat} (x y : VecN N) : VecN N := fun i => gsub (x i) (y i)
def vnegG {N : Nat} (x : VecN N) : VecN N := fun i => gneg (x i)
def vscaleQ {N : Nat} (q : Q) (x : VecN N) : VecN N := fun i => gscale q (x i)
def vscaleG {N : Nat} (c : GaussianRat) (x : VecN N) : VecN N := fun i => gmul c (x i)

def matId (N : Nat) : MatG N := fun i j => if i = j then gone else gzero
def matAdd {N : Nat} (A B : MatG N) : MatG N := fun i j => gadd (A i j) (B i j)
def matSub {N : Nat} (A B : MatG N) : MatG N := fun i j => gsub (A i j) (B i j)
def matScaleG {N : Nat} (c : GaussianRat) (A : MatG N) : MatG N := fun i j => gmul c (A i j)
def matMul {N : Nat} (A B : MatG N) : MatG N :=
  fun i j => sumFinG (fun k => gmul (A i k) (B k j))
def matVec {N : Nat} (A : MatG N) (v : VecN N) : VecN N :=
  fun i => sumFinG (fun k => gmul (A i k) (v k))

theorem matMul_assoc {N : Nat} (A B C : MatG N) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  calc sumFinG (fun k => gmul (sumFinG (fun l => gmul (A i l) (B l k))) (C k j))
    _ = sumFinG (fun k => sumFinG (fun l => gmul (gmul (A i l) (B l k)) (C k j))) := by
      apply sumFinG_congr; intro k; rw [← sumFinG_mul_right]
    _ = sumFinG (fun l => sumFinG (fun k => gmul (gmul (A i l) (B l k)) (C k j))) :=
      sumFinG_swap _
    _ = sumFinG (fun l => sumFinG (fun k => gmul (A i l) (gmul (B l k) (C k j)))) := by
      apply sumFinG_congr; intro l; apply sumFinG_congr; intro k; exact gmul_assoc _ _ _
    _ = sumFinG (fun l => gmul (A i l) (sumFinG (fun k => gmul (B l k) (C k j)))) := by
      apply sumFinG_congr; intro l; rw [sumFinG_mul_left]

theorem matMul_id_left {N : Nat} (A : MatG N) : matMul (matId N) A = A := by
  funext i j
  simp only [matMul, matId]
  rw [sumFinG_congr _ (fun k => if i = k then A i j else gzero) (fun k => by
    by_cases h : i = k
    · subst h; simp [gone_mul]
    · simp [h, gzero_mul])]
  exact sumFinG_delta_right i (A i j)

theorem matMul_id_right {N : Nat} (A : MatG N) : matMul A (matId N) = A := by
  funext i j
  simp only [matMul, matId]
  rw [sumFinG_congr _ (fun k => if k = j then A i j else gzero) (fun k => by
    by_cases h : k = j
    · subst h; simp [gmul_one]
    · simp [h, gmul_zero])]
  exact sumFinG_delta j (A i j)

theorem matVec_id {N : Nat} (v : VecN N) : matVec (matId N) v = v := by
  funext i
  simp only [matVec, matId]
  rw [sumFinG_congr _ (fun k => if i = k then v i else gzero) (fun k => by
    by_cases h : i = k
    · subst h; simp [gone_mul]
    · simp [h, gzero_mul])]
  exact sumFinG_delta_right i (v i)

theorem matVec_mul {N : Nat} (A B : MatG N) (v : VecN N) :
    matVec (matMul A B) v = matVec A (matVec B v) := by
  funext i
  simp only [matVec, matMul]
  calc sumFinG (fun k => gmul (sumFinG (fun l => gmul (A i l) (B l k))) (v k))
    _ = sumFinG (fun k => sumFinG (fun l => gmul (gmul (A i l) (B l k)) (v k))) := by
      apply sumFinG_congr; intro k; rw [← sumFinG_mul_right]
    _ = sumFinG (fun l => sumFinG (fun k => gmul (gmul (A i l) (B l k)) (v k))) :=
      sumFinG_swap _
    _ = sumFinG (fun l => sumFinG (fun k => gmul (A i l) (gmul (B l k) (v k)))) := by
      apply sumFinG_congr; intro l; apply sumFinG_congr; intro k; exact gmul_assoc _ _ _
    _ = sumFinG (fun l => gmul (A i l) (sumFinG (fun k => gmul (B l k) (v k)))) := by
      apply sumFinG_congr; intro l; rw [sumFinG_mul_left]

theorem matVec_add {N : Nat} (A : MatG N) (u v : VecN N) :
    matVec A (vaddG u v) = vaddG (matVec A u) (matVec A v) := by
  funext i
  simp only [matVec, vaddG]
  rw [sumFinG_congr _ (fun k => gadd (gmul (A i k) (u k)) (gmul (A i k) (v k)))
    (fun k => gmul_add _ _ _), sumFinG_add]

theorem matVec_sub {N : Nat} (A : MatG N) (u v : VecN N) :
    matVec A (vsubG u v) = vsubG (matVec A u) (matVec A v) := by
  funext i
  simp only [matVec, vsubG]
  rw [sumFinG_congr _ (fun k => gsub (gmul (A i k) (u k)) (gmul (A i k) (v k)))
    (fun k => gmul_sub _ _ _), sumFinG_gsub]

theorem matVec_scaleG {N : Nat} (A : MatG N) (c : GaussianRat) (v : VecN N) :
    matVec A (vscaleG c v) = vscaleG c (matVec A v) := by
  funext i
  simp only [matVec, vscaleG]
  rw [sumFinG_congr _ (fun k => gmul c (gmul (A i k) (v k))) (fun k => by
    rw [← gmul_assoc, gmul_comm (A i k) c, gmul_assoc]), sumFinG_mul_left]

theorem matVec_scaleQ {N : Nat} (A : MatG N) (q : Q) (v : VecN N) :
    matVec A (vscaleQ q v) = vscaleQ q (matVec A v) := by
  funext i
  simp only [matVec, vscaleQ]
  rw [sumFinG_congr _ (fun k => gscale q (gmul (A i k) (v k))) (fun k => by
    rw [gscale_eq_gmul, gscale_eq_gmul, ← gmul_assoc, gmul_comm (A i k) (gOfQ q), gmul_assoc]),
    sumFinG_gscale]

theorem matVec_matAdd {N : Nat} (A B : MatG N) (v : VecN N) :
    matVec (matAdd A B) v = vaddG (matVec A v) (matVec B v) := by
  funext i
  simp only [matVec, matAdd, vaddG]
  rw [sumFinG_congr _ (fun k => gadd (gmul (A i k) (v k)) (gmul (B i k) (v k)))
    (fun k => gadd_mul _ _ _), sumFinG_add]

theorem matVec_matSub {N : Nat} (A B : MatG N) (v : VecN N) :
    matVec (matSub A B) v = vsubG (matVec A v) (matVec B v) := by
  funext i
  simp only [matVec, matSub, vsubG]
  rw [sumFinG_congr _ (fun k => gsub (gmul (A i k) (v k)) (gmul (B i k) (v k)))
    (fun k => gsub_mul _ _ _), sumFinG_gsub]

theorem matVec_matScaleG {N : Nat} (c : GaussianRat) (A : MatG N) (v : VecN N) :
    matVec (matScaleG c A) v = vscaleG c (matVec A v) := by
  funext i
  simp only [matVec, matScaleG, vscaleG]
  rw [sumFinG_congr _ (fun k => gmul c (gmul (A i k) (v k))) (fun k => gmul_assoc _ _ _),
    sumFinG_mul_left]

theorem matVec_zero {N : Nat} (A : MatG N) : matVec A vzeroG = vzeroG := by
  funext i
  simp only [matVec, vzeroG]
  rw [sumFinG_congr _ (fun _ => gzero) (fun k => gmul_zero _), sumFinG_zero]

/-! ### Constructive Gauss-Jordan Matrix Inversion for Injective Matrices -/

def elemSwapMat (N : Nat) (r1 r2 : Fin N) : MatG N :=
  fun i j =>
    let src := if i = r1 then r2 else if i = r2 then r1 else i
    if src = j then gone else gzero

def elemScaleMat (N : Nat) (r : Fin N) (c : GaussianRat) : MatG N :=
  fun i j => if i = j then (if i = r then c else gone) else gzero

def elemAddMulMat (N : Nat) (dst src : Fin N) (s : GaussianRat) : MatG N :=
  fun i j =>
    gadd (if i = j then gone else gzero) (if i = dst ∧ j = src then s else gzero)

theorem elemSwap_mul {N : Nat} (r1 r2 : Fin N) (A : MatG N) (i j : Fin N) :
    matMul (elemSwapMat N r1 r2) A i j =
      A (if i = r1 then r2 else if i = r2 then r1 else i) j := by
  simp only [matMul, elemSwapMat]
  let src := if i = r1 then r2 else if i = r2 then r1 else i
  change sumFinG (fun k => gmul (if src = k then gone else gzero) (A k j)) = A src j
  rw [sumFinG_congr _ (fun k => if src = k then A src j else gzero) (fun k => by
    by_cases h : src = k
    · subst h; simp [gone_mul]
    · simp [h, gzero_mul])]
  exact sumFinG_delta_right src (A src j)

theorem elemSwap_inv {N : Nat} (r1 r2 : Fin N) :
    matMul (elemSwapMat N r1 r2) (elemSwapMat N r1 r2) = matId N := by
  funext i j
  rw [elemSwap_mul]
  dsimp [elemSwapMat, matId]
  by_cases h1 : i = r1
  · subst h1
    by_cases h2 : r2 = i
    · subst h2; simp
    · simp [h2]
  · by_cases h2 : i = r2
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem elemScale_mul {N : Nat} (r : Fin N) (c : GaussianRat) (A : MatG N) (i j : Fin N) :
    matMul (elemScaleMat N r c) A i j = if i = r then gmul c (A i j) else A i j := by
  simp only [matMul, elemScaleMat]
  rw [sumFinG_congr _ (fun k => if i = k then (if i = r then gmul c (A i j) else A i j) else gzero)
    (fun k => by
      by_cases h : i = k
      · subst h
        by_cases hr : i = r
        · simp [hr]
        · simp [hr, gone_mul]
      · simp [h, gzero_mul])]
  exact sumFinG_delta_right i _

theorem elemScale_inv_left {N : Nat} (r : Fin N) {c : GaussianRat} (hc : c ≠ gzero) :
    matMul (elemScaleMat N r (ginv c)) (elemScaleMat N r c) = matId N := by
  funext i j
  rw [elemScale_mul]
  dsimp [elemScaleMat, matId]
  by_cases hij : i = j
  · subst hij
    by_cases hr : i = r
    · simp [hr, ginv_gmul_cancel hc]
    · simp [hr]
  · rw [if_neg hij, if_neg hij]
    by_cases hr : i = r
    · rw [if_pos hr, gmul_zero]
    · rw [if_neg hr]

theorem elemScale_inv_right {N : Nat} (r : Fin N) {c : GaussianRat} (hc : c ≠ gzero) :
    matMul (elemScaleMat N r c) (elemScaleMat N r (ginv c)) = matId N := by
  funext i j
  rw [elemScale_mul]
  dsimp [elemScaleMat, matId]
  by_cases hij : i = j
  · subst hij
    by_cases hr : i = r
    · simp [hr, gmul_ginv_cancel hc]
    · simp [hr]
  · rw [if_neg hij, if_neg hij]
    by_cases hr : i = r
    · rw [if_pos hr, gmul_zero]
    · rw [if_neg hr]

theorem elemAddMul_mul {N : Nat} {dst src : Fin N} (hne : dst ≠ src) (s : GaussianRat)
    (A : MatG N) (i j : Fin N) :
    matMul (elemAddMulMat N dst src s) A i j =
      if i = dst then gadd (A dst j) (gmul s (A src j)) else A i j := by
  simp only [matMul, elemAddMulMat]
  rw [sumFinG_congr _ (fun k =>
    gadd (gmul (if i = k then gone else gzero) (A k j))
         (gmul (if i = dst ∧ k = src then s else gzero) (A k j))) (fun k => gadd_mul _ _ _)]
  rw [sumFinG_add]
  have h1 : sumFinG (fun k => gmul (if i = k then gone else gzero) (A k j)) = A i j := by
    rw [sumFinG_congr _ (fun k => if i = k then A i j else gzero) (fun k => by
      by_cases h : i = k
      · subst h; simp [gone_mul]
      · simp [h, gzero_mul])]
    exact sumFinG_delta_right i (A i j)
  have h2 : sumFinG (fun k => gmul (if i = dst ∧ k = src then s else gzero) (A k j)) =
      if i = dst then gmul s (A src j) else gzero := by
    by_cases hd : i = dst
    · subst hd
      rw [if_pos rfl]
      rw [sumFinG_congr _ (fun k => if k = src then gmul s (A src j) else gzero)
        (fun k => by
          by_cases hk : k = src
          · subst hk; simp
          · simp [hk, gzero_mul])]
      exact sumFinG_delta src (gmul s (A src j))
    · rw [if_neg hd]
      rw [sumFinG_congr _ (fun _ => gzero) (fun k => by simp [hd, gzero_mul])]
      exact sumFinG_zero
  rw [h1, h2]
  by_cases hd : i = dst
  · subst hd; simp
  · simp [hd, gadd_zero]

theorem elemAddMul_inv {N : Nat} {dst src : Fin N} (hne : dst ≠ src) (s : GaussianRat) :
    matMul (elemAddMulMat N dst src (gneg s)) (elemAddMulMat N dst src s) = matId N := by
  funext i j
  rw [elemAddMul_mul hne]
  dsimp [elemAddMulMat, matId]
  by_cases hd : i = dst
  · subst hd
    have hns : src ≠ i := fun e => hne e.symm
    have hns2 : ¬ (src = i ∧ j = src) := fun h => hns h.1
    rw [if_pos rfl, if_neg hns2, gadd_zero]
    by_cases hij : i = j
    · subst hij
      have hji : ¬ (i = i ∧ i = src) := fun h => hne h.2
      rw [if_pos rfl, if_neg hji, if_neg hns, gadd_zero, gmul_zero, gadd_zero]
    · rw [if_neg hij]
      by_cases hjs : j = src
      · subst hjs
        rw [if_pos ⟨rfl, rfl⟩, if_pos rfl, gzero_add, gmul_one, gadd_neg_cancel]
      · have hji : ¬ (i = i ∧ j = src) := fun h => hjs h.2
        have hsj : src ≠ j := fun e => hjs e.symm
        rw [if_neg hji, if_neg hsj, gzero_add, gmul_zero, gadd_zero]
  · have hnd : ¬ (i = dst ∧ j = src) := fun h => hd h.1
    rw [if_neg hd, if_neg hnd, gadd_zero]

structure InvPair (N : Nat) (M : MatG N) where
  A : MatG N
  B : MatG N
  Binv : MatG N
  hBM : matMul B M = A
  hBBinv : matMul B Binv = matId N
  hBinvB : matMul Binv B = matId N

def InvPair.applyLeft {N : Nat} {M : MatG N} (st : InvPair N M)
    (E Einv : MatG N) (h1 : matMul E Einv = matId N) (h2 : matMul Einv E = matId N) :
    InvPair N M where
  A := matMul E st.A
  B := matMul E st.B
  Binv := matMul st.Binv Einv
  hBM := by rw [matMul_assoc, st.hBM]
  hBBinv := by
    calc matMul (matMul E st.B) (matMul st.Binv Einv)
      _ = matMul E (matMul (matMul st.B st.Binv) Einv) := by
        rw [matMul_assoc, ← matMul_assoc st.B st.Binv Einv]
      _ = matMul E Einv := by rw [st.hBBinv, matMul_id_left]
      _ = matId N := h1
  hBinvB := by
    calc matMul (matMul st.Binv Einv) (matMul E st.B)
      _ = matMul st.Binv (matMul (matMul Einv E) st.B) := by
        rw [matMul_assoc, ← matMul_assoc Einv E st.B]
      _ = matMul st.Binv st.B := by rw [h2, matMul_id_left]
      _ = matId N := st.hBinvB

def findPivotAux {N : Nat} (A : MatG N) (col : Fin N) (lo : Nat) :
    (hi : Nat) → hi ≤ N → Option (Fin N)
  | 0, _ => none
  | r + 1, hr =>
    if r < lo then none
    else
      match findPivotAux A col lo r (Nat.le_of_succ_le hr) with
      | some p => some p
      | none => if A ⟨r, hr⟩ col ≠ gzero then some ⟨r, hr⟩ else none

theorem findPivotAux_some {N : Nat} (A : MatG N) (col : Fin N) (lo : Nat) :
    ∀ (hi : Nat) (hr : hi ≤ N) (p : Fin N),
      findPivotAux A col lo hi hr = some p → lo ≤ p.val ∧ A p col ≠ gzero
  | 0, _, _, h => nomatch h
  | r + 1, hr, p, h => by
    dsimp [findPivotAux] at h
    by_cases hlt : r < lo
    · rw [if_pos hlt] at h; exact nomatch h
    · rw [if_neg hlt] at h
      cases hrec : findPivotAux A col lo r (Nat.le_of_succ_le hr) with
      | some q =>
        rw [hrec] at h
        have hqp : q = p := Option.some.inj h
        subst hqp
        exact findPivotAux_some A col lo r (Nat.le_of_succ_le hr) q hrec
      | none =>
        rw [hrec] at h
        by_cases hne : A ⟨r, hr⟩ col ≠ gzero
        · rw [if_pos hne] at h
          have hp : (⟨r, hr⟩ : Fin N) = p := Option.some.inj h
          subst hp
          exact ⟨show lo ≤ r by omega, hne⟩
        · rw [if_neg hne] at h; exact nomatch h

theorem findPivotAux_none {N : Nat} (A : MatG N) (col : Fin N) (lo : Nat) :
    ∀ (hi : Nat) (hr : hi ≤ N),
      findPivotAux A col lo hi hr = none →
      ∀ (i : Fin N), lo ≤ i.val → i.val < hi → A i col = gzero
  | 0, _, _, i, _, hlt => by omega
  | r + 1, hr, h, i, hlo, hlt => by
    dsimp [findPivotAux] at h
    split at h
    · omega
    · cases hrec : findPivotAux A col lo r (Nat.le_of_succ_le hr) with
      | some q => rw [hrec] at h; exact nomatch h
      | none =>
        rw [hrec] at h
        by_cases hir : i.val = r
        · have hi : i = ⟨r, hr⟩ := Fin.ext hir
          subst hi
          by_cases hnz : A ⟨r, hr⟩ col ≠ gzero
          · rw [if_pos hnz] at h; exact nomatch h
          · by_cases hz : A ⟨r, hr⟩ col = gzero
            · exact hz
            · exact False.elim (hnz hz)
        · exact findPivotAux_none A col lo r (Nat.le_of_succ_le hr) hrec i hlo (by omega)

theorem no_pivot_absurd {N : Nat} {M : MatG N}
    (hinj : ∀ v : VecN N, matVec M v = vzeroG → v = vzeroG)
    (st : InvPair N M) (k : Nat) (hk : k < N)
    (hCols : ∀ i j : Fin N, j.val < k → st.A i j = if i = j then gone else gzero)
    (hNone : ∀ i : Fin N, k ≤ i.val → st.A i ⟨k, hk⟩ = gzero) : False := by
  let col : Fin N := ⟨k, hk⟩
  let v : VecN N := fun j =>
    if j.val < k then gneg (st.A j col)
    else if j.val = k then gone
    else gzero
  have hAv : matVec st.A v = vzeroG := by
    funext i
    simp only [matVec, vzeroG]
    by_cases hik : i.val < k
    · have hterm : ∀ j : Fin N, gmul (st.A i j) (v j) =
          gadd (if j = i then gneg (st.A i col) else gzero)
               (if j = col then st.A i col else gzero) := by
        intro j
        by_cases hjk : j.val < k
        · rw [hCols i j hjk]
          have hje : j ≠ col := by intro e; rw [e] at hjk; exact Nat.lt_irrefl k hjk
          rw [if_neg hje, gadd_zero]
          dsimp [v]; rw [if_pos hjk]
          by_cases hij : i = j
          · subst hij; rw [if_pos rfl, if_pos rfl, gone_mul]
          · have hji : j ≠ i := fun e => hij e.symm
            rw [if_neg hij, if_neg hji, gzero_mul]
        · have hji : j ≠ i := by intro e; rw [e] at hjk; exact hjk hik
          rw [if_neg hji, gzero_add]
          dsimp [v]; rw [if_neg hjk]
          by_cases hjc : j = col
          · subst hjc; rw [if_pos rfl, if_pos rfl, gmul_one]
          · have hjn : j.val ≠ k := fun e => hjc (Fin.ext e)
            rw [if_neg hjn, if_neg hjc, gmul_zero]
      rw [sumFinG_congr _ _ hterm, sumFinG_add,
        sumFinG_delta i (gneg (st.A i col)),
        sumFinG_delta col (st.A i col),
        gadd_comm, gadd_neg_cancel]
    · have hterm : ∀ j : Fin N, gmul (st.A i j) (v j) = gzero := by
        intro j
        by_cases hjk : j.val < k
        · rw [hCols i j hjk]
          have hij : i ≠ j := by intro e; subst e; exact hik hjk
          rw [if_neg hij, gzero_mul]
        · dsimp [v]; rw [if_neg hjk]
          by_cases hje : j.val = k
          · have hjc : j = col := Fin.ext hje
            subst hjc
            rw [if_pos rfl, hNone i (Nat.le_of_not_lt hik), gzero_mul]
          · rw [if_neg hje, gmul_zero]
      rw [sumFinG_congr _ _ hterm, sumFinG_zero]
  have hMv : matVec M v = vzeroG := by
    calc matVec M v = matVec (matMul (matId N) M) v := by rw [matMul_id_left]
      _ = matVec (matMul (matMul st.Binv st.B) M) v := by rw [st.hBinvB]
      _ = matVec (matMul st.Binv (matMul st.B M)) v := by rw [matMul_assoc]
      _ = matVec st.Binv (matVec st.A v) := by rw [st.hBM, matVec_mul]
      _ = vzeroG := by rw [hAv, matVec_zero]
  have hv0 := hinj v hMv
  have hvk : v col = gzero := congrFun hv0 col
  dsimp [v, col] at hvk
  rw [if_neg (Nat.lt_irrefl k), if_pos rfl] at hvk
  exact (by decide : gone ≠ gzero) hvk

def elimRowsAux {N : Nat} {M : MatG N} (col : Fin N) (st : InvPair N M) :
    (i : Nat) → i ≤ N → InvPair N M
  | 0, _ => st
  | i + 1, hi =>
    let prev := elimRowsAux col st i (Nat.le_of_succ_le hi)
    let row : Fin N := ⟨i, hi⟩
    if h : row = col then prev
    else
      let factor := gneg (prev.A row col)
      prev.applyLeft (elemAddMulMat N row col factor)
        (elemAddMulMat N row col (gneg factor))
        (by
          have h' : gneg (gneg factor) = factor := gneg_neg factor
          have := elemAddMul_inv h (gneg factor)
          rw [h'] at this
          exact this)
        (elemAddMul_inv h factor)

theorem elimRowsAux_spec {N : Nat} {M : MatG N} (col : Fin N) (st : InvPair N M)
    (hPivot : st.A col col = gone)
    (hCols : ∀ i j : Fin N, j.val < col.val → st.A i j = if i = j then gone else gzero) :
    ∀ (m : Nat) (hm : m ≤ N),
      (elimRowsAux col st m hm).A col col = gone ∧
      (∀ i j : Fin N, j.val < col.val →
        (elimRowsAux col st m hm).A i j = if i = j then gone else gzero) ∧
      (∀ i : Fin N, i.val < m → i ≠ col → (elimRowsAux col st m hm).A i col = gzero)
  | 0, _ => ⟨hPivot, hCols, fun _ hi => by omega⟩
  | m + 1, hm => by
    rcases elimRowsAux_spec col st hPivot hCols m (Nat.le_of_succ_le hm) with ⟨hp, hc, hz⟩
    dsimp [elimRowsAux]
    let prev := elimRowsAux col st m (Nat.le_of_succ_le hm)
    let row : Fin N := ⟨m, hm⟩
    by_cases hrc : row = col
    · rw [dif_pos hrc]
      refine ⟨hp, hc, ?_⟩
      intro i him hine
      have hlt : i.val < m := by
        have : i ≠ row := by rw [hrc]; exact hine
        have : i.val ≠ m := fun e => this (Fin.ext e)
        omega
      exact hz i hlt hine
    · rw [dif_neg hrc]
      have hEntry : ∀ i j : Fin N,
          matMul (elemAddMulMat N row col (gneg (prev.A row col))) prev.A i j =
            if i = row then gadd (prev.A row j) (gmul (gneg (prev.A row col)) (prev.A col j))
            else prev.A i j :=
        fun i j => elemAddMul_mul hrc (gneg (prev.A row col)) prev.A i j
      refine ⟨?_, ?_, ?_⟩
      · change matMul (elemAddMulMat N row col (gneg (prev.A row col))) prev.A col col = gone
        rw [hEntry, if_neg (fun e => hrc e.symm)]
        exact hp
      · intro i j hj
        change matMul (elemAddMulMat N row col (gneg (prev.A row col))) prev.A i j = _
        rw [hEntry]
        by_cases hir : i = row
        · rw [if_pos hir]
          have hcj : prev.A col j = gzero := by
            rw [hc col j hj]
            have hne : col ≠ j := by intro e; rw [e] at hj; exact Nat.lt_irrefl _ hj
            rw [if_neg hne]
          rw [hcj, gmul_zero, gadd_zero, ← hir]
          exact hc i j hj
        · rw [if_neg hir]
          exact hc i j hj
      · intro i him hine
        change matMul (elemAddMulMat N row col (gneg (prev.A row col))) prev.A i col = gzero
        rw [hEntry]
        by_cases hir : i = row
        · subst hir
          rw [if_pos rfl, hp, gmul_one, gadd_neg_cancel]
        · rw [if_neg hir]
          have hlt : i.val < m := by
            have : i.val ≠ m := fun e => hir (Fin.ext e)
            omega
          exact hz i hlt hine

structure GJState (N : Nat) (M : MatG N) (k : Nat) where
  pair : InvPair N M
  hCols : ∀ i j : Fin N, j.val < k → pair.A i j = if i = j then gone else gzero

def gjStep {N : Nat} {M : MatG N}
    (hinj : ∀ v : VecN N, matVec M v = vzeroG → v = vzeroG)
    (k : Nat) (hk : k < N) (st : GJState N M k) : GJState N M (k + 1) :=
  let col : Fin N := ⟨k, hk⟩
  match hpiv : findPivotAux st.pair.A col k N (Nat.le_refl N) with
  | none =>
    False.elim (no_pivot_absurd hinj st.pair k hk st.hCols (fun i hi =>
      findPivotAux_none st.pair.A col k N (Nat.le_refl N) hpiv i hi i.isLt))
  | some p =>
    let st1 := st.pair.applyLeft (elemSwapMat N col p) (elemSwapMat N col p)
      (elemSwap_inv col p) (elemSwap_inv col p)
    let pivVal := st1.A col col
    have hpSpec : k ≤ p.val ∧ st.pair.A p col ≠ gzero :=
      findPivotAux_some st.pair.A col k N (Nat.le_refl N) p hpiv
    have hPivEq : pivVal = st.pair.A p col := by
      change matMul (elemSwapMat N col p) st.pair.A col col = st.pair.A p col
      rw [elemSwap_mul]
      simp
    have hPivNe : pivVal ≠ gzero := by rw [hPivEq]; exact hpSpec.2
    let st2 := st1.applyLeft (elemScaleMat N col (ginv pivVal))
      (elemScaleMat N col pivVal)
      (elemScale_inv_left col hPivNe) (elemScale_inv_right col hPivNe)
    have hSt1Cols : ∀ i j : Fin N, j.val < k → st1.A i j = if i = j then gone else gzero := by
      intro i j hj
      change matMul (elemSwapMat N col p) st.pair.A i j = _
      rw [elemSwap_mul, st.hCols _ j hj]
      have hcj : col ≠ j := by intro e; rw [← e] at hj; exact Nat.lt_irrefl k hj
      have hpj : p ≠ j := by intro e; rw [← e] at hj; omega
      by_cases hic : i = col
      · rw [if_pos hic, if_neg hpj, hic, if_neg hcj]
      · by_cases hip : i = p
        · rw [if_neg hic, if_pos hip, if_neg hcj, hip, if_neg hpj]
        · rw [if_neg hic, if_neg hip]
    have hSt2Pivot : st2.A col col = gone := by
      change matMul (elemScaleMat N col (ginv pivVal)) st1.A col col = gone
      rw [elemScale_mul, if_pos rfl]
      exact ginv_gmul_cancel hPivNe
    have hSt2Cols : ∀ i j : Fin N, j.val < k → st2.A i j = if i = j then gone else gzero := by
      intro i j hj
      change matMul (elemScaleMat N col (ginv pivVal)) st1.A i j = _
      rw [elemScale_mul, hSt1Cols i j hj]
      by_cases hic : i = col
      · subst hic
        have hcj : col ≠ j := by intro e; rw [← e] at hj; exact Nat.lt_irrefl k hj
        rw [if_pos rfl, if_neg hcj, gmul_zero]
      · rw [if_neg hic]
    let st3 := elimRowsAux col st2 N (Nat.le_refl N)
    have hSpec3 := elimRowsAux_spec col st2 hSt2Pivot hSt2Cols N (Nat.le_refl N)
    ⟨st3, by
      intro i j hj
      by_cases hjk : j.val < k
      · exact hSpec3.2.1 i j hjk
      · have hjeq : j = col := Fin.ext (show j.val = k by omega)
        subst hjeq
        by_cases hic : i = col
        · subst hic; rw [if_pos rfl]; exact hSpec3.1
        · rw [if_neg hic]; exact hSpec3.2.2 i i.isLt hic⟩

def gjRun {N : Nat} {M : MatG N}
    (hinj : ∀ v : VecN N, matVec M v = vzeroG → v = vzeroG) :
    (k : Nat) → k ≤ N → GJState N M k
  | 0, _ =>
    ⟨⟨M, matId N, matId N, matMul_id_left M, matMul_id_left (matId N), matMul_id_left (matId N)⟩,
     fun _ _ hj => by omega⟩
  | k + 1, hk => gjStep hinj k hk (gjRun hinj k (Nat.le_of_succ_le hk))

/-- Constructive two-sided matrix inverse for any injective matrix over `GaussianRat`. -/
def invertInjective {N : Nat} (M : MatG N)
    (hinj : ∀ v : VecN N, matVec M v = vzeroG → v = vzeroG) : MatG N :=
  (gjRun hinj N (Nat.le_refl N)).pair.B

theorem invertInjective_left {N : Nat} (M : MatG N)
    (hinj : ∀ v : VecN N, matVec M v = vzeroG → v = vzeroG) :
    matMul (invertInjective M hinj) M = matId N := by
  let st := gjRun hinj N (Nat.le_refl N)
  change matMul st.pair.B M = matId N
  rw [st.pair.hBM]
  funext i j
  exact st.hCols i j j.isLt

theorem invertInjective_right {N : Nat} (M : MatG N)
    (hinj : ∀ v : VecN N, matVec M v = vzeroG → v = vzeroG) :
    matMul M (invertInjective M hinj) = matId N := by
  let st := gjRun hinj N (Nat.le_refl N)
  have hLeft : matMul st.pair.B M = matId N := invertInjective_left M hinj
  have hMeq : M = st.pair.Binv := by
    calc M = matMul (matId N) M := (matMul_id_left M).symm
      _ = matMul (matMul st.pair.Binv st.pair.B) M := by rw [st.pair.hBinvB]
      _ = matMul st.pair.Binv (matMul st.pair.B M) := matMul_assoc _ _ _
      _ = matMul st.pair.Binv (matId N) := by rw [hLeft]
      _ = st.pair.Binv := matMul_id_right _
  change matMul M st.pair.B = matId N
  have hM2 := congrArg (fun X => matMul X st.pair.B) hMeq
  rw [st.pair.hBinvB] at hM2
  exact hM2

/-! ### Inner Products, Mean Squared Norm `E_N`, and Periodic Laplacian `H_N` -/

def countInnerR {N : Nat} (f g : VecN N) : Q :=
  sumFinQ (fun x => (f x).re * (g x).re + (f x).im * (g x).im)

def countNormSq {N : Nat} (f : VecN N) : Q :=
  sumFinQ (fun x => gnorm (f x))

def realInnerN {N : Nat} (f g : VecN N) : Q :=
  countInnerR f g / natToQ N

/-- Rational mean squared norm `E_N(f) = (1 / N) sum_{x in Fin N} |f(x)|^2`. -/
def meanNormSq {N : Nat} (f : VecN N) : Q :=
  countNormSq f / natToQ N

theorem countInnerR_self {N : Nat} (f : VecN N) : countInnerR f f = countNormSq f := rfl

theorem realInnerN_self {N : Nat} (f : VecN N) : realInnerN f f = meanNormSq f := rfl

theorem countInnerR_symm {N : Nat} (f g : VecN N) : countInnerR f g = countInnerR g f := by
  apply sumFinQ_congr; intro x; cring

theorem realInnerN_symm {N : Nat} (f g : VecN N) : realInnerN f g = realInnerN g f := by
  simp only [realInnerN, countInnerR_symm]

theorem countInnerR_add_left {N : Nat} (f1 f2 g : VecN N) :
    countInnerR (vaddG f1 f2) g = countInnerR f1 g + countInnerR f2 g := by
  simp only [countInnerR, vaddG]
  rw [← sumFinQ_add]
  apply sumFinQ_congr; intro x; dsimp [gadd]; cring

theorem countInnerR_add_right {N : Nat} (f g1 g2 : VecN N) :
    countInnerR f (vaddG g1 g2) = countInnerR f g1 + countInnerR f g2 := by
  rw [countInnerR_symm, countInnerR_add_left, countInnerR_symm g1, countInnerR_symm g2]

theorem countInnerR_sub_left {N : Nat} (f1 f2 g : VecN N) :
    countInnerR (vsubG f1 f2) g = countInnerR f1 g - countInnerR f2 g := by
  simp only [countInnerR, vsubG]
  rw [← sumFinQ_sub]
  apply sumFinQ_congr; intro x; dsimp [gsub]; cring

theorem countInnerR_sub_right {N : Nat} (f g1 g2 : VecN N) :
    countInnerR f (vsubG g1 g2) = countInnerR f g1 - countInnerR f g2 := by
  rw [countInnerR_symm, countInnerR_sub_left, countInnerR_symm g1, countInnerR_symm g2]

theorem countInnerR_scaleQ_left {N : Nat} (q : Q) (f g : VecN N) :
    countInnerR (vscaleQ q f) g = q * countInnerR f g := by
  simp only [countInnerR, vscaleQ, gscale]
  rw [← sumFinQ_mul_left]
  apply sumFinQ_congr; intro x; cring

theorem countInnerR_scaleQ_right {N : Nat} (q : Q) (f g : VecN N) :
    countInnerR f (vscaleQ q g) = q * countInnerR f g := by
  rw [countInnerR_symm, countInnerR_scaleQ_left, countInnerR_symm]

theorem realInnerN_add_left {N : Nat} (f1 f2 g : VecN N) :
    realInnerN (vaddG f1 f2) g = realInnerN f1 g + realInnerN f2 g := by
  simp only [realInnerN, countInnerR_add_left, Q.add_div]

theorem realInnerN_add_right {N : Nat} (f g1 g2 : VecN N) :
    realInnerN f (vaddG g1 g2) = realInnerN f g1 + realInnerN f g2 := by
  simp only [realInnerN, countInnerR_add_right, Q.add_div]

theorem realInnerN_sub_left {N : Nat} (f1 f2 g : VecN N) :
    realInnerN (vsubG f1 f2) g = realInnerN f1 g - realInnerN f2 g := by
  simp only [realInnerN, countInnerR_sub_left, Q.sub_div]

theorem realInnerN_sub_right {N : Nat} (f g1 g2 : VecN N) :
    realInnerN f (vsubG g1 g2) = realInnerN f g1 - realInnerN f g2 := by
  simp only [realInnerN, countInnerR_sub_right, Q.sub_div]

theorem realInnerN_scaleQ_left {N : Nat} (q : Q) (f g : VecN N) :
    realInnerN (vscaleQ q f) g = q * realInnerN f g := by
  simp only [realInnerN, countInnerR_scaleQ_left, Q.div_def, Q.mul_assoc]

theorem realInnerN_scaleQ_right {N : Nat} (q : Q) (f g : VecN N) :
    realInnerN f (vscaleQ q g) = q * realInnerN f g := by
  simp only [realInnerN, countInnerR_scaleQ_right, Q.div_def, Q.mul_assoc]

theorem countNormSq_nonneg {N : Nat} (f : VecN N) : 0 ≤ countNormSq f :=
  sumFinQ_nonneg _ (fun x => gnorm_nonnegative (f x))

theorem meanNormSq_nonneg {N : Nat} (hN : 0 < N) (f : VecN N) : 0 ≤ meanNormSq f :=
  q_div_nonneg (countNormSq_nonneg f) (natToQ_pos hN)

theorem countNormSq_eq_zero_iff {N : Nat} (f : VecN N) : countNormSq f = 0 ↔ f = vzeroG := by
  constructor
  · intro h
    funext x
    have hx := sumFinQ_eq_zero_of_nonneg _ (fun i => gnorm_nonnegative (f i)) h x
    exact (gnorm_eq_zero_iff (f x)).mp hx
  · intro h
    subst h
    exact sumFinQ_zero

theorem meanNormSq_eq_zero_iff {N : Nat} (hN : 0 < N) (f : VecN N) :
    meanNormSq f = 0 ↔ f = vzeroG := by
  unfold meanNormSq
  rw [Q.div_def, Q.mul_eq_zero]
  have hinv : (natToQ N)⁻¹ ≠ 0 := ConstructiveRationalHost.inv_ne_zero (natToQ_ne_zero hN)
  constructor
  · rintro (h | h)
    · exact (countNormSq_eq_zero_iff f).mp h
    · exact absurd h hinv
  · intro h
    exact Or.inl ((countNormSq_eq_zero_iff f).mpr h)

theorem countNormSq_add {N : Nat} (f g : VecN N) :
    countNormSq (vaddG f g) = countNormSq f + 2 * countInnerR f g + countNormSq g := by
  simp only [countNormSq, countInnerR, vaddG]
  rw [← sumFinQ_mul_left, ← sumFinQ_add, ← sumFinQ_add]
  apply sumFinQ_congr; intro x
  exact gnorm_add_expand (f x) (g x)

theorem countNormSq_sub {N : Nat} (f g : VecN N) :
    countNormSq (vsubG f g) = countNormSq f - 2 * countInnerR f g + countNormSq g := by
  simp only [countNormSq, countInnerR, vsubG]
  rw [← sumFinQ_mul_left, ← sumFinQ_sub, ← sumFinQ_add]
  apply sumFinQ_congr; intro x
  exact gnorm_sub_expand (f x) (g x)

theorem meanNormSq_add {N : Nat} (f g : VecN N) :
    meanNormSq (vaddG f g) = meanNormSq f + 2 * realInnerN f g + meanNormSq g := by
  simp only [meanNormSq, realInnerN, countNormSq_add, Q.div_def]
  cring

theorem meanNormSq_sub {N : Nat} (f g : VecN N) :
    meanNormSq (vsubG f g) = meanNormSq f - 2 * realInnerN f g + meanNormSq g := by
  simp only [meanNormSq, realInnerN, countNormSq_sub, Q.div_def]
  cring

theorem countNormSq_scaleG {N : Nat} (c : GaussianRat) (f : VecN N) :
    countNormSq (vscaleG c f) = gnorm c * countNormSq f := by
  simp only [countNormSq, vscaleG]
  rw [← sumFinQ_mul_left]
  apply sumFinQ_congr; intro x; exact gnorm_mul c (f x)

theorem meanNormSq_scaleG {N : Nat} (c : GaussianRat) (f : VecN N) :
    meanNormSq (vscaleG c f) = gnorm c * meanNormSq f := by
  simp only [meanNormSq, countNormSq_scaleG, Q.div_def, Q.mul_assoc]

theorem countInnerR_i_skew {N : Nat} (f g : VecN N) :
    countInnerR (vscaleG gi f) g = -countInnerR f (vscaleG gi g) := by
  simp only [countInnerR, vscaleG, gi, gmul]
  rw [← sumFinQ_neg]
  apply sumFinQ_congr; intro x; cring

/-- Discrete Cauchy-Schwarz in `meanNormSq`: `E_N(sum_{j < M} v_j) <= M * sum_{j < M} E_N(v_j)`. -/
def sumVec {M N : Nat} (vs : Fin M → VecN N) : VecN N :=
  fun x => sumFinG (fun j => vs j x)

theorem meanNormSq_sumVec_le {M N : Nat} (hN : 0 < N) (vs : Fin M → VecN N) :
    meanNormSq (sumVec vs) ≤ natToQ M * sumFinQ (fun j => meanNormSq (vs j)) := by
  have hnonneg : 0 ≤ sumFinQ (fun j : Fin M => sumFinQ (fun k : Fin M =>
      meanNormSq (vsubG (vs j) (vs k)))) :=
    sumFinQ_nonneg _ (fun j => sumFinQ_nonneg _ (fun k => meanNormSq_nonneg hN _))
  have hexpand : sumFinQ (fun j : Fin M => sumFinQ (fun k : Fin M =>
      meanNormSq (vsubG (vs j) (vs k)))) =
      2 * (natToQ M * sumFinQ (fun j => meanNormSq (vs j))) - 2 * meanNormSq (sumVec vs) := by
    have h1 : ∀ j : Fin M,
        sumFinQ (fun k : Fin M => meanNormSq (vsubG (vs j) (vs k))) =
          natToQ M * meanNormSq (vs j) - 2 * realInnerN (vs j) (sumVec vs) +
          sumFinQ (fun k => meanNormSq (vs k)) := by
      intro j
      rw [sumFinQ_congr _ (fun k =>
        meanNormSq (vs j) - 2 * realInnerN (vs j) (vs k) + meanNormSq (vs k))
        (fun k => meanNormSq_sub (vs j) (vs k))]
      rw [sumFinQ_add, sumFinQ_sub, sumFinQ_const, sumFinQ_mul_left]
      have hlin : sumFinQ (fun k => realInnerN (vs j) (vs k)) = realInnerN (vs j) (sumVec vs) := by
        simp only [realInnerN, countInnerR, sumVec, Q.div_def]
        rw [sumFinQ_mul_right]
        apply congrArg (· * (natToQ N)⁻¹)
        rw [sumFinQ_swap]
        apply sumFinQ_congr; intro x
        rw [sumFinG_re, sumFinG_im, ← sumFinQ_mul_left, ← sumFinQ_mul_left, ← sumFinQ_add]
      rw [hlin]
    rw [sumFinQ_congr _ _ h1, sumFinQ_add, sumFinQ_sub, sumFinQ_mul_left,
      sumFinQ_mul_left, sumFinQ_const]
    have hlin2 : sumFinQ (fun j => realInnerN (vs j) (sumVec vs)) = meanNormSq (sumVec vs) := by
      rw [sumFinQ_congr _ (fun j => realInnerN (sumVec vs) (vs j))
        (fun j => realInnerN_symm _ _)]
      simp only [realInnerN, countInnerR, meanNormSq, countNormSq, Q.div_def]
      rw [sumFinQ_mul_right]
      apply congrArg (· * (natToQ N)⁻¹)
      rw [sumFinQ_swap]
      apply sumFinQ_congr; intro x
      rw [sumFinQ_add, sumFinQ_mul_left, sumFinQ_mul_left, ← sumFinG_re, ← sumFinG_im]
      rfl
    rw [hlin2]
    cring
  rw [hexpand] at hnonneg
  exact q_le_of_two_mul_le ((Q.le_iff_sub_nonneg _ _).mpr hnonneg)

/-! ### Periodic Grid Shifts and Discrete Laplacian `H_N` -/

def shiftR {N : Nat} (hN : 0 < N) (x : Fin N) : Fin N :=
  ⟨(x.val + 1) % N, Nat.mod_lt _ hN⟩

def shiftL {N : Nat} (hN : 0 < N) (x : Fin N) : Fin N :=
  ⟨(x.val + N - 1) % N, Nat.mod_lt _ hN⟩

theorem shiftR_shiftL {N : Nat} (hN : 0 < N) (x : Fin N) :
    shiftR hN (shiftL hN x) = x := by
  apply Fin.ext
  dsimp [shiftR, shiftL]
  by_cases hx : x.val = 0
  · have hlt : 0 + N - 1 < N := by omega
    have h1 : (0 + N - 1) % N = 0 + N - 1 := Nat.mod_eq_of_lt hlt
    rw [hx, h1]
    have h2 : 0 + N - 1 + 1 = N := by omega
    rw [h2, Nat.mod_self]
  · have h1 : x.val + N - 1 = (x.val - 1) + N := by omega
    have hlt : x.val - 1 < N := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    have h2 : x.val - 1 + 1 = x.val := by omega
    rw [h2, Nat.mod_eq_of_lt x.isLt]

theorem shiftL_shiftR {N : Nat} (hN : 0 < N) (x : Fin N) :
    shiftL hN (shiftR hN x) = x := by
  apply Fin.ext
  dsimp [shiftR, shiftL]
  by_cases hx : x.val + 1 = N
  · rw [hx, Nat.mod_self]
    have hlt : 0 + N - 1 < N := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega
  · have hlt : x.val + 1 < N := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have h1 : x.val + 1 + N - 1 = x.val + N := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]

/-- Periodic discrete Laplacian `H_N f (x) = -(f(x+1) - 2 f(x) + f(x-1)) / (2 h^2)` with `h = L / N`. -/
def lapCoeff (N : Nat) (L : Q) : Q :=
  1 / (2 * (L / natToQ N) * (L / natToQ N))

def lapOp {N : Nat} (hN : 0 < N) (L : Q) (f : VecN N) : VecN N :=
  fun x => gscale (lapCoeff N L)
    (gsub (gscale 2 (f x)) (gadd (f (shiftR hN x)) (f (shiftL hN x))))

def lapMat (N : Nat) (hN : 0 < N) (L : Q) : MatG N :=
  fun x y => gscale (lapCoeff N L)
    (gsub (if y = x then gOfQ 2 else gzero)
          (gadd (if y = shiftR hN x then gone else gzero)
                (if y = shiftL hN x then gone else gzero)))

theorem matVec_lapMat {N : Nat} (hN : 0 < N) (L : Q) (f : VecN N) :
    matVec (lapMat N hN L) f = lapOp hN L f := by
  funext x
  simp only [matVec, lapMat, lapOp]
  rw [sumFinG_congr _ (fun y => gscale (lapCoeff N L)
    (gsub (gmul (if y = x then gOfQ 2 else gzero) (f y))
          (gadd (gmul (if y = shiftR hN x then gone else gzero) (f y))
                (gmul (if y = shiftL hN x then gone else gzero) (f y)))))
    (fun y => by
      rw [gscale_eq_gmul, gmul_assoc, gsub_mul, gadd_mul, ← gscale_eq_gmul])]
  rw [sumFinG_gscale, sumFinG_gsub, sumFinG_add]
  have h0 : sumFinG (fun y => gmul (if y = x then gOfQ 2 else gzero) (f y)) = gscale 2 (f x) := by
    rw [sumFinG_congr _ (fun y => if y = x then gscale 2 (f x) else gzero) (fun y => by
      by_cases h : y = x
      · subst h; rw [if_pos rfl, if_pos rfl, gscale_eq_gmul]
      · rw [if_neg h, if_neg h, gzero_mul])]
    exact sumFinG_delta x _
  have hR : sumFinG (fun y => gmul (if y = shiftR hN x then gone else gzero) (f y)) = f (shiftR hN x) := by
    rw [sumFinG_congr _ (fun y => if y = shiftR hN x then f (shiftR hN x) else gzero) (fun y => by
      by_cases h : y = shiftR hN x
      · subst h; rw [if_pos rfl, if_pos rfl, gone_mul]
      · rw [if_neg h, if_neg h, gzero_mul])]
    exact sumFinG_delta (shiftR hN x) _
  have hL : sumFinG (fun y => gmul (if y = shiftL hN x then gone else gzero) (f y)) = f (shiftL hN x) := by
    rw [sumFinG_congr _ (fun y => if y = shiftL hN x then f (shiftL hN x) else gzero) (fun y => by
      by_cases h : y = shiftL hN x
      · subst h; rw [if_pos rfl, if_pos rfl, gone_mul]
      · rw [if_neg h, if_neg h, gzero_mul])]
    exact sumFinG_delta (shiftL hN x) _
  rw [h0, hR, hL]

theorem countInnerR_shiftR {N : Nat} (hN : 0 < N) (f g : VecN N) :
    countInnerR (fun x => f (shiftR hN x)) g = countInnerR f (fun x => g (shiftL hN x)) := by
  unfold countInnerR
  rw [← sumFinQ_bij (shiftL hN) (shiftR hN) (shiftL_shiftR hN) (shiftR_shiftL hN)]
  apply sumFinQ_congr; intro x
  dsimp only
  rw [shiftR_shiftL]

theorem countInnerR_shiftL {N : Nat} (hN : 0 < N) (f g : VecN N) :
    countInnerR (fun x => f (shiftL hN x)) g = countInnerR f (fun x => g (shiftR hN x)) := by
  rw [countInnerR_symm f (fun x => g (shiftR hN x)), countInnerR_shiftR, countInnerR_symm]

theorem countInnerR_lapOp_symm {N : Nat} (hN : 0 < N) (L : Q) (f g : VecN N) :
    countInnerR (lapOp hN L f) g = countInnerR f (lapOp hN L g) := by
  have hl : lapOp hN L f = vscaleQ (lapCoeff N L)
      (vsubG (vscaleQ 2 f) (vaddG (fun x => f (shiftR hN x)) (fun x => f (shiftL hN x)))) := rfl
  have hr : lapOp hN L g = vscaleQ (lapCoeff N L)
      (vsubG (vscaleQ 2 g) (vaddG (fun x => g (shiftR hN x)) (fun x => g (shiftL hN x)))) := rfl
  rw [hl, hr, countInnerR_scaleQ_left, countInnerR_scaleQ_right]
  congr 1
  rw [countInnerR_sub_left, countInnerR_sub_right, countInnerR_scaleQ_left,
    countInnerR_scaleQ_right, countInnerR_add_left, countInnerR_add_right,
    countInnerR_shiftR, countInnerR_shiftL]
  cring

theorem realInnerN_lapOp_symm {N : Nat} (hN : 0 < N) (L : Q) (f g : VecN N) :
    realInnerN (lapOp hN L f) g = realInnerN f (lapOp hN L g) := by
  simp only [realInnerN, countInnerR_lapOp_symm]

/-! ### Constructive Cayley Resolvent and Propagator (`DER-15000`) -/

/-- Skew-Hermitian Cayley generator `A = i * (tau / 2) * H_N`. -/
def cayleyGenMat (N : Nat) (hN : 0 < N) (L tau : Q) : MatG N :=
  matScaleG ⟨0, tau / 2⟩ (lapMat N hN L)

def cayleyGenOp {N : Nat} (hN : 0 < N) (L tau : Q) (f : VecN N) : VecN N :=
  vscaleG ⟨0, tau / 2⟩ (lapOp hN L f)

theorem matVec_cayleyGenMat {N : Nat} (hN : 0 < N) (L tau : Q) (f : VecN N) :
    matVec (cayleyGenMat N hN L tau) f = cayleyGenOp hN L tau f := by
  rw [cayleyGenMat, matVec_matScaleG, matVec_lapMat]
  rfl

theorem cayleyGenOp_eq_i_scale {N : Nat} (hN : 0 < N) (L tau : Q) (f : VecN N) :
    cayleyGenOp hN L tau f = vscaleQ (tau / 2) (vscaleG gi (lapOp hN L f)) := by
  funext x
  simp only [cayleyGenOp, vscaleG, vscaleQ, gscale, gi, gmul]
  apply gaussian_ext <;> cring

theorem countInnerR_cayleyGen_skew {N : Nat} (hN : 0 < N) (L tau : Q) (f g : VecN N) :
    countInnerR (cayleyGenOp hN L tau f) g = -countInnerR f (cayleyGenOp hN L tau g) := by
  rw [cayleyGenOp_eq_i_scale, cayleyGenOp_eq_i_scale,
    countInnerR_scaleQ_left, countInnerR_scaleQ_right,
    countInnerR_i_skew, countInnerR_lapOp_symm]
  have h1 : lapOp hN L (vscaleG gi g) = vscaleG gi (lapOp hN L g) := by
    rw [← matVec_lapMat, matVec_scaleG, matVec_lapMat]
  rw [h1]
  cring

theorem countInnerR_cayleyGen_self_zero {N : Nat} (hN : 0 < N) (L tau : Q) (v : VecN N) :
    countInnerR v (cayleyGenOp hN L tau v) = 0 := by
  have h := countInnerR_cayleyGen_skew hN L tau v v
  rw [countInnerR_symm (cayleyGenOp hN L tau v) v] at h
  have h2 : (2 : Q) * countInnerR v (cayleyGenOp hN L tau v) = 0 := by
    rw [Q.two_mul]
    calc countInnerR v (cayleyGenOp hN L tau v) + countInnerR v (cayleyGenOp hN L tau v)
      _ = countInnerR v (cayleyGenOp hN L tau v) + -countInnerR v (cayleyGenOp hN L tau v) := congrArg (_ + ·) h
      _ = 0 := Q.add_neg_cancel _
  have h3 := congrArg ((2 : Q)⁻¹ * ·) h2
  rw [← Q.mul_assoc, Q.inv_mul_cancel 2 (by decide), Q.one_mul, Q.mul_zero] at h3
  exact h3

theorem realInnerN_cayleyGen_self_zero {N : Nat} (hN : 0 < N) (L tau : Q) (v : VecN N) :
    realInnerN v (cayleyGenOp hN L tau v) = 0 := by
  simp only [realInnerN, countInnerR_cayleyGen_self_zero, Q.zero_div]

/-- `||(I + A) v||^2 = ||v||^2 + ||A v||^2` for `A = i tau H_N / 2`. -/
theorem meanNormSq_id_plus_gen {N : Nat} (hN : 0 < N) (L tau : Q) (v : VecN N) :
    meanNormSq (vaddG v (cayleyGenOp hN L tau v)) =
      meanNormSq v + meanNormSq (cayleyGenOp hN L tau v) := by
  rw [meanNormSq_add, realInnerN_cayleyGen_self_zero]
  cring

/-- `||(I - A) v||^2 = ||v||^2 + ||A v||^2` for `A = i tau H_N / 2`. -/
theorem meanNormSq_id_minus_gen {N : Nat} (hN : 0 < N) (L tau : Q) (v : VecN N) :
    meanNormSq (vsubG v (cayleyGenOp hN L tau v)) =
      meanNormSq v + meanNormSq (cayleyGenOp hN L tau v) := by
  rw [meanNormSq_sub, realInnerN_cayleyGen_self_zero]
  cring

theorem countNormSq_id_plus_gen {N : Nat} (hN : 0 < N) (L tau : Q) (v : VecN N) :
    countNormSq (vaddG v (cayleyGenOp hN L tau v)) =
      countNormSq v + countNormSq (cayleyGenOp hN L tau v) := by
  rw [countNormSq_add, countInnerR_cayleyGen_self_zero]
  cring

def idPlusGenMat (N : Nat) (hN : 0 < N) (L tau : Q) : MatG N :=
  matAdd (matId N) (cayleyGenMat N hN L tau)

def idMinusGenMat (N : Nat) (hN : 0 < N) (L tau : Q) : MatG N :=
  matSub (matId N) (cayleyGenMat N hN L tau)

theorem idPlusGenMat_injective {N : Nat} (hN : 0 < N) (L tau : Q) :
    ∀ v : VecN N, matVec (idPlusGenMat N hN L tau) v = vzeroG → v = vzeroG := by
  intro v hv
  have h1 : vaddG v (cayleyGenOp hN L tau v) = vzeroG := by
    rw [idPlusGenMat, matVec_matAdd, matVec_id, matVec_cayleyGenMat] at hv
    exact hv
  have h2 : countNormSq v + countNormSq (cayleyGenOp hN L tau v) = 0 := by
    rw [← countNormSq_id_plus_gen hN L tau v, h1]
    exact (countNormSq_eq_zero_iff vzeroG).mpr rfl
  have hle : countNormSq v ≤ 0 := by
    have ha := countNormSq_nonneg (cayleyGenOp hN L tau v)
    rw [Q.le_iff_sub_nonneg]
    have hid : 0 - countNormSq v = countNormSq (cayleyGenOp hN L tau v) := by
      rw [← h2]; cring
    rw [hid]
    exact ha
  exact (countNormSq_eq_zero_iff v).mp
    (ConstructiveRationalHost.le_antisymm hle (countNormSq_nonneg v))

/-- Constructive resolvent `(I + i tau H_N / 2)^{-1}` over `GaussianRat` (zero extra host hypotheses). -/
def cayleyResolventMat (N : Nat) (hN : 0 < N) (L tau : Q) : MatG N :=
  invertInjective (idPlusGenMat N hN L tau) (idPlusGenMat_injective hN L tau)

def cayleyResolventOp {N : Nat} (hN : 0 < N) (L tau : Q) (psi : VecN N) : VecN N :=
  matVec (cayleyResolventMat N hN L tau) psi

/-- Constructive Cayley propagator `U_{N,M} = (I - i tau H_N / 2)(I + i tau H_N / 2)^{-1}`. -/
def cayleyMat (N : Nat) (hN : 0 < N) (L tau : Q) : MatG N :=
  matMul (idMinusGenMat N hN L tau) (cayleyResolventMat N hN L tau)

def cayleyStep {N : Nat} (hN : 0 < N) (L tau : Q) (psi : VecN N) : VecN N :=
  matVec (cayleyMat N hN L tau) psi

def cayleyIter {N : Nat} (hN : 0 < N) (L tau : Q) : Nat → VecN N → VecN N
  | 0, psi => psi
  | m + 1, psi => cayleyStep hN L tau (cayleyIter hN L tau m psi)

theorem cayleyResolvent_left {N : Nat} (hN : 0 < N) (L tau : Q) (v : VecN N) :
    cayleyResolventOp hN L tau (vaddG v (cayleyGenOp hN L tau v)) = v := by
  have h1 : vaddG v (cayleyGenOp hN L tau v) = matVec (idPlusGenMat N hN L tau) v := by
    rw [idPlusGenMat, matVec_matAdd, matVec_id, matVec_cayleyGenMat]
  rw [h1, cayleyResolventOp, ← matVec_mul, cayleyResolventMat, invertInjective_left, matVec_id]

theorem cayleyResolvent_right {N : Nat} (hN : 0 < N) (L tau : Q) (w : VecN N) :
    vaddG (cayleyResolventOp hN L tau w) (cayleyGenOp hN L tau (cayleyResolventOp hN L tau w)) = w := by
  have h1 : matVec (idPlusGenMat N hN L tau) (cayleyResolventOp hN L tau w) = w := by
    rw [cayleyResolventOp, ← matVec_mul, cayleyResolventMat, invertInjective_right, matVec_id]
  rw [idPlusGenMat, matVec_matAdd, matVec_id, matVec_cayleyGenMat] at h1
  exact h1

theorem cayleyStep_eq_sub_resolvent {N : Nat} (hN : 0 < N) (L tau : Q) (psi : VecN N) :
    cayleyStep hN L tau psi =
      vsubG (cayleyResolventOp hN L tau psi)
            (cayleyGenOp hN L tau (cayleyResolventOp hN L tau psi)) := by
  rw [cayleyStep, cayleyMat, matVec_mul, idMinusGenMat, matVec_matSub, matVec_id,
    matVec_cayleyGenMat]
  rfl

/-- `DER-15000` (1a): Resolvent contraction in mean squared norm `E_N((I + A)^{-1} w) <= E_N(w)`. -/
theorem der15000_resolvent_contraction {N : Nat} (hN : 0 < N) (L tau : Q) (w : VecN N) :
    meanNormSq (cayleyResolventOp hN L tau w) ≤ meanNormSq w := by
  let v := cayleyResolventOp hN L tau w
  have hw : vaddG v (cayleyGenOp hN L tau v) = w := cayleyResolvent_right hN L tau w
  change meanNormSq v ≤ meanNormSq w
  rw [← hw, meanNormSq_id_plus_gen]
  have h0 := meanNormSq_nonneg hN (cayleyGenOp hN L tau v)
  have h1 := q_add_le_add (ConstructiveRationalHost.le_refl (meanNormSq v)) h0
  rw [Q.add_zero] at h1
  exact h1

theorem resolvent_contraction_count {N : Nat} (hN : 0 < N) (L tau : Q) (w : VecN N) :
    countNormSq (cayleyResolventOp hN L tau w) ≤ countNormSq w := by
  let v := cayleyResolventOp hN L tau w
  have hw : vaddG v (cayleyGenOp hN L tau v) = w := cayleyResolvent_right hN L tau w
  change countNormSq v ≤ countNormSq w
  rw [← hw, countNormSq_id_plus_gen]
  have h0 := countNormSq_nonneg (cayleyGenOp hN L tau v)
  have h1 := q_add_le_add (ConstructiveRationalHost.le_refl (countNormSq v)) h0
  rw [Q.add_zero] at h1
  exact h1

/-- `DER-15000` (1b): Exact Cayley norm preservation `E_N(U_{N,M} psi) = E_N(psi)`. -/
theorem der15000_cayley_norm_preserving {N : Nat} (hN : 0 < N) (L tau : Q) (psi : VecN N) :
    meanNormSq (cayleyStep hN L tau psi) = meanNormSq psi := by
  let v := cayleyResolventOp hN L tau psi
  have h1 : cayleyStep hN L tau psi = vsubG v (cayleyGenOp hN L tau v) :=
    cayleyStep_eq_sub_resolvent hN L tau psi
  have h2 : vaddG v (cayleyGenOp hN L tau v) = psi := cayleyResolvent_right hN L tau psi
  rw [h1, ← h2, meanNormSq_id_minus_gen, meanNormSq_id_plus_gen]

theorem cayleyIter_norm_preserving {N : Nat} (hN : 0 < N) (L tau : Q) (m : Nat) (psi : VecN N) :
    meanNormSq (cayleyIter hN L tau m psi) = meanNormSq psi := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [cayleyIter]
    rw [der15000_cayley_norm_preserving, ih]

theorem cayley_countNormSq_preserving {N : Nat} (hN : 0 < N) (L tau : Q) (psi : VecN N) :
    countNormSq (cayleyStep hN L tau psi) = countNormSq psi := by
  have h := der15000_cayley_norm_preserving hN L tau psi
  unfold meanNormSq at h
  have hn : natToQ N ≠ 0 := natToQ_ne_zero hN
  have h2 := congrArg (· * natToQ N) h
  rw [Q.div_mul_cancel hn, Q.div_mul_cancel hn] at h2
  exact h2

/-! ### Commutation Lemmas for `H_N`, Resolvent, and Cayley Propagators -/

theorem lapOp_comm_resolvent {N : Nat} (hN : 0 < N) (L tau : Q) (psi : VecN N) :
    lapOp hN L (cayleyResolventOp hN L tau psi) =
      cayleyResolventOp hN L tau (lapOp hN L psi) := by
  have hcomm : matMul (lapMat N hN L) (idPlusGenMat N hN L tau) =
      matMul (idPlusGenMat N hN L tau) (lapMat N hN L) := by
    funext i j
    have h1 : ∀ u, matVec (matMul (lapMat N hN L) (idPlusGenMat N hN L tau)) u =
        matVec (matMul (idPlusGenMat N hN L tau) (lapMat N hN L)) u := by
      intro u
      rw [matVec_mul, matVec_mul, idPlusGenMat, matVec_matAdd, matVec_matAdd, matVec_id, matVec_id,
        matVec_cayleyGenMat, matVec_cayleyGenMat, matVec_add, matVec_lapMat, matVec_lapMat]
      rw [cayleyGenOp, cayleyGenOp]
      have hs : lapOp hN L (vscaleG ⟨0, tau / 2⟩ (lapOp hN L u)) =
          vscaleG ⟨0, tau / 2⟩ (lapOp hN L (lapOp hN L u)) := by
        rw [← matVec_lapMat, matVec_scaleG, matVec_lapMat]
      rw [hs]
    let ej : VecN N := fun k => if k = j then gone else gzero
    have hev := congrFun (h1 ej) i
    simp only [matVec] at hev
    have hproj : ∀ (X : MatG N), sumFinG (fun k => gmul (X i k) (ej k)) = X i j := by
      intro X
      rw [sumFinG_congr _ (fun k => if k = j then X i j else gzero) (fun k => by
        dsimp [ej]
        by_cases hk : k = j
        · subst hk; simp [gmul_one]
        · simp [hk, gmul_zero])]
      exact sumFinG_delta j (X i j)
    rw [hproj, hproj] at hev
    exact hev
  have hmat : matMul (lapMat N hN L) (cayleyResolventMat N hN L tau) =
      matMul (cayleyResolventMat N hN L tau) (lapMat N hN L) := by
    let R := cayleyResolventMat N hN L tau
    let P := idPlusGenMat N hN L tau
    have hPR : matMul P R = matId N := invertInjective_right P _
    have hRP : matMul R P = matId N := invertInjective_left P _
    calc matMul (lapMat N hN L) R
      _ = matMul (matId N) (matMul (lapMat N hN L) R) := (matMul_id_left _).symm
      _ = matMul (matMul R P) (matMul (lapMat N hN L) R) := by rw [hRP]
      _ = matMul R (matMul (matMul P (lapMat N hN L)) R) := by rw [matMul_assoc, ← matMul_assoc P]
      _ = matMul R (matMul (matMul (lapMat N hN L) P) R) := by rw [hcomm]
      _ = matMul R (matMul (lapMat N hN L) (matMul P R)) := by rw [matMul_assoc]
      _ = matMul R (lapMat N hN L) := by rw [hPR, matMul_id_right]
  rw [← matVec_lapMat, cayleyResolventOp, ← matVec_mul, hmat, matVec_mul, matVec_lapMat]
  rfl

theorem cayleyGen_comm_resolvent {N : Nat} (hN : 0 < N) (L tau1 tau2 : Q) (psi : VecN N) :
    cayleyGenOp hN L tau1 (cayleyResolventOp hN L tau2 psi) =
      cayleyResolventOp hN L tau2 (cayleyGenOp hN L tau1 psi) := by
  rw [cayleyGenOp, cayleyGenOp, lapOp_comm_resolvent, cayleyResolventOp, ← matVec_scaleG]
  rfl

theorem lapOp_comm_cayleyStep {N : Nat} (hN : 0 < N) (L tau : Q) (psi : VecN N) :
    lapOp hN L (cayleyStep hN L tau psi) = cayleyStep hN L tau (lapOp hN L psi) := by
  rw [cayleyStep_eq_sub_resolvent, cayleyStep_eq_sub_resolvent, ← matVec_lapMat, matVec_sub,
    matVec_lapMat, matVec_lapMat, lapOp_comm_resolvent, cayleyGenOp, cayleyGenOp]
  have hs : lapOp hN L (vscaleG ⟨0, tau / 2⟩ (lapOp hN L (cayleyResolventOp hN L tau psi))) =
      vscaleG ⟨0, tau / 2⟩ (lapOp hN L (lapOp hN L (cayleyResolventOp hN L tau psi))) := by
    rw [← matVec_lapMat, matVec_scaleG, matVec_lapMat]
  rw [hs, lapOp_comm_resolvent, lapOp_comm_resolvent]

theorem lapOp_comm_cayleyIter {N : Nat} (hN : 0 < N) (L tau : Q) (m : Nat) (psi : VecN N) :
    lapOp hN L (cayleyIter hN L tau m psi) = cayleyIter hN L tau m (lapOp hN L psi) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [cayleyIter]
    rw [lapOp_comm_cayleyStep, ih]

/-! ### `DER-15000` (2): Fixed-Chord Midpoint Stationarity -/

/-- Action-midpoint functional `F(s; d) = (tau / 2) <s, H_N s>_R - <s, i d>_R`. -/
def midpointFunctional {N : Nat} (hN : 0 < N) (L tau : Q) (d s : VecN N) : Q :=
  (tau / 2) * realInnerN s (lapOp hN L s) - realInnerN s (vscaleG gi d)

theorem der15000_fixed_chord_midpoint_variation {N : Nat} (hN : 0 < N) (L tau : Q)
    (x y v : VecN N) :
    midpointFunctional hN L tau (vsubG y x) (vaddG (vscaleQ (1 / 2) (vaddG x y)) v) -
      midpointFunctional hN L tau (vsubG y x) (vsubG (vscaleQ (1 / 2) (vaddG x y)) v) =
      2 * realInnerN v
        (vsubG (vscaleQ tau (lapOp hN L (vscaleQ (1 / 2) (vaddG x y))))
               (vscaleG gi (vsubG y x))) := by
  let d := vsubG y x
  let m := vscaleQ (1 / 2) (vaddG x y)
  have hladd : lapOp hN L (vaddG m v) = vaddG (lapOp hN L m) (lapOp hN L v) := by
    rw [← matVec_lapMat, matVec_add, matVec_lapMat, matVec_lapMat]
  have hlsub : lapOp hN L (vsubG m v) = vsubG (lapOp hN L m) (lapOp hN L v) := by
    rw [← matVec_lapMat, matVec_sub, matVec_lapMat, matVec_lapMat]
  change midpointFunctional hN L tau d (vaddG m v) - midpointFunctional hN L tau d (vsubG m v) =
    2 * realInnerN v (vsubG (vscaleQ tau (lapOp hN L m)) (vscaleG gi d))
  dsimp only [midpointFunctional]
  rw [hladd, hlsub,
    realInnerN_add_left, realInnerN_add_right, realInnerN_add_right,
    realInnerN_sub_left, realInnerN_sub_right, realInnerN_sub_right,
    realInnerN_add_left, realInnerN_sub_left,
    realInnerN_sub_right, realInnerN_scaleQ_right]
  have hsym : realInnerN m (lapOp hN L v) = realInnerN v (lapOp hN L m) := by
    rw [realInnerN_symm m, realInnerN_lapOp_symm]
  rw [hsym]
  let A := realInnerN m (lapOp hN L m)
  let B := realInnerN v (lapOp hN L m)
  let C := realInnerN v (lapOp hN L v)
  let D1 := realInnerN m (vscaleG gi d)
  let D2 := realInnerN v (vscaleG gi d)
  change (tau / 2) * (A + B + (B + C)) - (D1 + D2) - ((tau / 2) * (A - B - (B - C)) - (D1 - D2)) =
    2 * (tau * B - D2)
  have ht2 : (tau / 2) * 2 = tau := by
    rw [Q.div_def, Q.mul_assoc, Q.inv_mul_cancel 2 (by decide), Q.mul_one]
  have hL : (tau / 2) * (A + B + (B + C)) - (D1 + D2) - ((tau / 2) * (A - B - (B - C)) - (D1 - D2)) =
      2 * ((tau / 2) * 2 * B - D2) := by
    let t := tau / 2
    change t * (A + B + (B + C)) - (D1 + D2) - (t * (A - B - (B - C)) - (D1 - D2)) = 2 * (t * 2 * B - D2)
    have h1 : (A + B + (B + C)) - (A - B - (B - C)) = 2 * (2 * B) := by
      have ha : A + B + (B + C) = (A + C) + (B + B) := by q_ac
      have hb : A - B - (B - C) = (A + C) - (B + B) := by q_ac
      rw [ha, hb]
      let X := A + C; let Y := B + B
      change (X + Y) - (X - Y) = 2 * (2 * B)
      calc (X + Y) - (X - Y) = (X + -X) + (Y + Y) := by q_ac
        _ = 2 * (2 * B) := by
          rw [Q.add_neg_cancel, Q.zero_add]; dsimp [Y]
          simp only [Q.two_mul, Q.mul_two, Q.mul_add, Q.add_mul]; q_ac
    have h2 : -(D1 + D2) - -(D1 - D2) = -(2 * D2) := by
      calc -(D1 + D2) - -(D1 - D2) = (D1 + -D1) + (-D2 + -D2) := by q_ac
        _ = -(2 * D2) := by rw [Q.add_neg_cancel, Q.zero_add, Q.two_mul, Q.neg_add]
    have hcomb : ∀ t P Q' U V : Q, (t * P - U) - (t * Q' - V) = t * (P - Q') + (-U - -V) := by
      intro t P Q' U V
      q_expand; ac_rfl
    calc t * (A + B + (B + C)) - (D1 + D2) - (t * (A - B - (B - C)) - (D1 - D2))
      _ = t * ((A + B + (B + C)) - (A - B - (B - C))) + (-(D1 + D2) - -(D1 - D2)) := hcomb t _ _ _ _
      _ = t * (2 * (2 * B)) + -(2 * D2) := by rw [h1, h2]
      _ = 2 * (t * 2 * B - D2) := by q_ac
  rw [hL, ht2]

theorem der15000_fixed_chord_midpoint_stationarity {N : Nat} (hN : 0 < N) (L tau : Q)
    (x y : VecN N) :
    (∀ v : VecN N,
      midpointFunctional hN L tau (vsubG y x) (vaddG (vscaleQ (1 / 2) (vaddG x y)) v) =
      midpointFunctional hN L tau (vsubG y x) (vsubG (vscaleQ (1 / 2) (vaddG x y)) v)) ↔
      y = cayleyStep hN L tau x := by
  let d := vsubG y x
  let m := vscaleQ (1 / 2) (vaddG x y)
  change (∀ v, midpointFunctional hN L tau d (vaddG m v) = midpointFunctional hN L tau d (vsubG m v)) ↔ _
  constructor
  · intro hstat
    let r := vsubG (vscaleQ tau (lapOp hN L m)) (vscaleG gi d)
    have h0 := hstat r
    have hdiff := der15000_fixed_chord_midpoint_variation hN L tau x y r
    change midpointFunctional hN L tau d (vaddG m r) - midpointFunctional hN L tau d (vsubG m r) =
      2 * realInnerN r r at hdiff
    rw [h0, Q.sub_self] at hdiff
    have hr0 : meanNormSq r = 0 := by
      rw [← realInnerN_self]
      have h2 := congrArg ((2 : Q)⁻¹ * ·) hdiff.symm
      rw [← Q.mul_assoc, Q.inv_mul_cancel 2 (by decide), Q.one_mul, Q.mul_zero] at h2
      exact h2
    have hrvec : r = vzeroG := (meanNormSq_eq_zero_iff hN r).mp hr0
    have hl : lapOp hN L m = vscaleQ (1 / 2) (vaddG (lapOp hN L x) (lapOp hN L y)) := by
      dsimp [m]; rw [← matVec_lapMat, matVec_scaleQ, matVec_add, matVec_lapMat, matVec_lapMat]
    have heq : vaddG y (cayleyGenOp hN L tau y) = vsubG x (cayleyGenOp hN L tau x) := by
      funext k
      have hk := congrFun hrvec k
      dsimp only [r] at hk
      rw [hl] at hk
      have hre := congrArg GaussianRat.re hk
      have him := congrArg GaussianRat.im hk
      dsimp [d, vsubG, vscaleQ, vscaleG, vaddG, vzeroG, gzero, gsub, gscale, gi, gmul, gadd] at hre him
      dsimp [vaddG, vsubG, cayleyGenOp, vscaleG, gadd, gsub, gmul]
      apply gaussian_ext
      · apply Q.eq_of_sub_eq_zero
        have h1 : (y k).re + (0 * (lapOp hN L y k).re - tau / 2 * (lapOp hN L y k).im) -
            ((x k).re - (0 * (lapOp hN L x k).re - tau / 2 * (lapOp hN L x k).im)) =
            -(tau * (1 / 2 * ((lapOp hN L x k).im + (lapOp hN L y k).im)) -
              (0 * ((y k).im - (x k).im) + 1 * ((y k).re - (x k).re))) := by cring
        rw [h1, him, Q.neg_zero]
      · apply Q.eq_of_sub_eq_zero
        have h1 : (y k).im + (0 * (lapOp hN L y k).im + tau / 2 * (lapOp hN L y k).re) -
            ((x k).im - (0 * (lapOp hN L x k).im + tau / 2 * (lapOp hN L x k).re)) =
            tau * (1 / 2 * ((lapOp hN L x k).re + (lapOp hN L y k).re)) -
              (0 * ((y k).re - (x k).re) - 1 * ((y k).im - (x k).im)) := by cring
        rw [h1, hre]
    have hstep := congrArg (cayleyResolventOp hN L tau) heq
    rw [cayleyResolvent_left] at hstep
    rw [hstep, cayleyStep_eq_sub_resolvent, cayleyResolventOp, matVec_sub,
      ← cayleyResolventOp, cayleyGen_comm_resolvent]
    rfl
  · intro hy v
    have hdiff := der15000_fixed_chord_midpoint_variation hN L tau x y v
    change midpointFunctional hN L tau d (vaddG m v) - midpointFunctional hN L tau d (vsubG m v) =
      2 * realInnerN v (vsubG (vscaleQ tau (lapOp hN L m)) (vscaleG gi d)) at hdiff
    have hzero : vsubG (vscaleQ tau (lapOp hN L m)) (vscaleG gi d) = vzeroG := by
      have heq : vaddG y (cayleyGenOp hN L tau y) = vsubG x (cayleyGenOp hN L tau x) := by
        rw [hy, cayleyStep_eq_sub_resolvent]
        let u := cayleyResolventOp hN L tau x
        have hx : vaddG u (cayleyGenOp hN L tau u) = x := cayleyResolvent_right hN L tau x
        have hlin : cayleyGenOp hN L tau (vsubG u (cayleyGenOp hN L tau u)) =
            vsubG (cayleyGenOp hN L tau u) (cayleyGenOp hN L tau (cayleyGenOp hN L tau u)) := by
          rw [← matVec_cayleyGenMat, matVec_sub, matVec_cayleyGenMat, matVec_cayleyGenMat]
        have hlin2 : cayleyGenOp hN L tau (vaddG u (cayleyGenOp hN L tau u)) =
            vaddG (cayleyGenOp hN L tau u) (cayleyGenOp hN L tau (cayleyGenOp hN L tau u)) := by
          rw [← matVec_cayleyGenMat, matVec_add, matVec_cayleyGenMat, matVec_cayleyGenMat]
        change vaddG (vsubG u (cayleyGenOp hN L tau u)) (cayleyGenOp hN L tau (vsubG u (cayleyGenOp hN L tau u))) =
          vsubG x (cayleyGenOp hN L tau x)
        rw [hlin, ← hx, hlin2]
        funext k; dsimp [vaddG, vsubG, gadd, gsub]; apply gaussian_ext <;> cring
      have hl : lapOp hN L m = vscaleQ (1 / 2) (vaddG (lapOp hN L x) (lapOp hN L y)) := by
        dsimp [m]; rw [← matVec_lapMat, matVec_scaleQ, matVec_add, matVec_lapMat, matVec_lapMat]
      funext k
      have hk := congrFun heq k
      have hre := congrArg GaussianRat.re hk
      have him := congrArg GaussianRat.im hk
      dsimp [vaddG, vsubG, cayleyGenOp, vscaleG, gadd, gsub, gmul] at hre him
      dsimp [vsubG, vscaleQ, vscaleG, d, gscale, gi, gmul, gsub]
      rw [hl]
      dsimp [vscaleQ, vaddG, gscale, gadd, vzeroG, gzero]
      apply gaussian_ext
      · have h1 : tau * (1 / 2 * ((lapOp hN L x k).re + (lapOp hN L y k).re)) -
            (0 * ((y k).re - (x k).re) - 1 * ((y k).im - (x k).im)) =
            ((y k).im + (0 * (lapOp hN L y k).im + tau / 2 * (lapOp hN L y k).re)) -
            ((x k).im - (0 * (lapOp hN L x k).im + tau / 2 * (lapOp hN L x k).re)) := by cring
        rw [h1, him, Q.sub_self]
      · have h1 : tau * (1 / 2 * ((lapOp hN L x k).im + (lapOp hN L y k).im)) -
            (0 * ((y k).im - (x k).im) + 1 * ((y k).re - (x k).re)) =
            -(((y k).re + (0 * (lapOp hN L y k).re - tau / 2 * (lapOp hN L y k).im)) -
              ((x k).re - (0 * (lapOp hN L x k).re - tau / 2 * (lapOp hN L x k).im))) := by cring
        rw [h1, hre, Q.sub_self, Q.neg_zero]
    rw [hzero] at hdiff
    have hrz : realInnerN v vzeroG = 0 := by
      unfold realInnerN countInnerR vzeroG
      rw [sumFinQ_congr _ (fun _ => 0) (fun x => by dsimp [gzero]; cring),
        sumFinQ_zero, Q.zero_div]
    rw [hrz, Q.mul_zero] at hdiff
    exact Q.eq_of_sub_eq_zero hdiff

/-! ### `DER-15000` (3): One-Step Taylor Squared Remainder `<= tau^6 E_N(H_N^3 psi) / 16` -/

def lapPow {N : Nat} (hN : 0 < N) (L : Q) : Nat → VecN N → VecN N
  | 0, psi => psi
  | k + 1, psi => lapOp hN L (lapPow hN L k psi)

def taylor2Step {N : Nat} (hN : 0 < N) (L tau : Q) (psi : VecN N) : VecN N :=
  vsubG (vsubG psi (vscaleG ⟨0, tau⟩ (lapOp hN L psi)))
        (vscaleQ (tau * tau / 2) (lapPow hN L 2 psi))

theorem cayley_sub_taylor2_identity {N : Nat} (hN : 0 < N) (L tau : Q) (psi : VecN N) :
    vsubG (cayleyStep hN L tau psi) (taylor2Step hN L tau psi) =
      cayleyResolventOp hN L tau (vscaleG ⟨0, tau * tau * tau / 4⟩ (lapPow hN L 3 psi)) := by
  let A := cayleyGenOp hN L tau
  have hAlin_add : ∀ u v, A (vaddG u v) = vaddG (A u) (A v) := fun u v => by
    dsimp [A]; rw [← matVec_cayleyGenMat, matVec_add, matVec_cayleyGenMat, matVec_cayleyGenMat]
  have hAlin_sub : ∀ u v, A (vsubG u v) = vsubG (A u) (A v) := fun u v => by
    dsimp [A]; rw [← matVec_cayleyGenMat, matVec_sub, matVec_cayleyGenMat, matVec_cayleyGenMat]
  have hT : taylor2Step hN L tau psi =
      vaddG (vsubG psi (vscaleQ 2 (A psi))) (vscaleQ 2 (A (A psi))) := by
    funext x
    simp only [taylor2Step, lapPow, A, cayleyGenOp, vsubG, vaddG, vscaleG, vscaleQ, gscale, gmul,
      gsub, gadd]
    have hlap : lapOp hN L (vscaleG ⟨0, tau / 2⟩ (lapOp hN L psi)) =
        vscaleG ⟨0, tau / 2⟩ (lapOp hN L (lapOp hN L psi)) := by
      rw [← matVec_lapMat, matVec_scaleG, matVec_lapMat]
    rw [hlap]
    dsimp [vscaleG, gmul]
    have h22 : (2 : Q) * (2 : Q)⁻¹ = 1 := by decide
    have h24 : (2 : Q) * ((2 : Q)⁻¹ * (2 : Q)⁻¹) = (2 : Q)⁻¹ := by decide
    apply gaussian_ext
    · rw [Q.div_def]
      calc (psi x).re - (0 * (lapOp hN L psi x).re - tau * (lapOp hN L psi x).im) -
            tau * tau * (2 : Q)⁻¹ * (lapOp hN L (lapOp hN L psi) x).re
        _ = (psi x).re - (0 - ((2 : Q) * (2 : Q)⁻¹) * tau * (lapOp hN L psi x).im) -
            ((2 : Q) * ((2 : Q)⁻¹ * (2 : Q)⁻¹)) * tau * tau * (lapOp hN L (lapOp hN L psi) x).re := by
          rw [h22, h24]; cring
        _ = _ := by cring
    · rw [Q.div_def]
      calc (psi x).im - (0 * (lapOp hN L psi x).im + tau * (lapOp hN L psi x).re) -
            tau * tau * (2 : Q)⁻¹ * (lapOp hN L (lapOp hN L psi) x).im
        _ = (psi x).im - (0 + ((2 : Q) * (2 : Q)⁻¹) * tau * (lapOp hN L psi x).re) -
            ((2 : Q) * ((2 : Q)⁻¹ * (2 : Q)⁻¹)) * tau * tau * (lapOp hN L (lapOp hN L psi) x).im := by
          rw [h22, h24]; cring
        _ = _ := by cring
  have hA3 : vscaleQ (-2) (A (A (A psi))) =
      vscaleG ⟨0, tau * tau * tau / 4⟩ (lapPow hN L 3 psi) := by
    funext x
    simp only [lapPow, A, cayleyGenOp]
    have h1 : lapOp hN L (vscaleG ⟨0, tau / 2⟩ (lapOp hN L psi)) =
        vscaleG ⟨0, tau / 2⟩ (lapOp hN L (lapOp hN L psi)) := by
      rw [← matVec_lapMat, matVec_scaleG, matVec_lapMat]
    have h2 : lapOp hN L (vscaleG ⟨0, tau / 2⟩ (vscaleG ⟨0, tau / 2⟩ (lapOp hN L (lapOp hN L psi)))) =
        vscaleG ⟨0, tau / 2⟩ (vscaleG ⟨0, tau / 2⟩ (lapOp hN L (lapOp hN L (lapOp hN L psi)))) := by
      rw [← matVec_lapMat, matVec_scaleG, matVec_scaleG, matVec_lapMat]
    rw [h1, h2]
    dsimp [vscaleQ, vscaleG, gscale, gmul]
    have h28 : (2 : Q) * ((2 : Q)⁻¹ * (2 : Q)⁻¹ * (2 : Q)⁻¹) = (4 : Q)⁻¹ := by decide
    apply gaussian_ext
    · calc (-2) * (0 * _ - tau / 2 * (0 * _ + tau / 2 * (0 * _ - tau / 2 * (lapOp hN L (lapOp hN L (lapOp hN L psi)) x).im)))
        _ = -(((2 : Q) * ((2 : Q)⁻¹ * (2 : Q)⁻¹ * (2 : Q)⁻¹)) * (tau * tau * tau * (lapOp hN L (lapOp hN L (lapOp hN L psi)) x).im)) := by cring
        _ = 0 * (lapOp hN L (lapOp hN L (lapOp hN L psi)) x).re - tau * tau * tau / 4 * (lapOp hN L (lapOp hN L (lapOp hN L psi)) x).im := by
          rw [h28]; cring
    · calc (-2) * (0 * _ + tau / 2 * (0 * _ - tau / 2 * (0 * _ + tau / 2 * (lapOp hN L (lapOp hN L (lapOp hN L psi)) x).re)))
        _ = ((2 : Q) * ((2 : Q)⁻¹ * (2 : Q)⁻¹ * (2 : Q)⁻¹)) * (tau * tau * tau * (lapOp hN L (lapOp hN L (lapOp hN L psi)) x).re) := by cring
        _ = 0 * (lapOp hN L (lapOp hN L (lapOp hN L psi)) x).im + tau * tau * tau / 4 * (lapOp hN L (lapOp hN L (lapOp hN L psi)) x).re := by
          rw [h28]; cring
  have hDiff : vaddG (vsubG (cayleyStep hN L tau psi) (taylor2Step hN L tau psi))
      (A (vsubG (cayleyStep hN L tau psi) (taylor2Step hN L tau psi))) =
      vscaleQ (-2) (A (A (A psi))) := by
    have hU : vaddG (cayleyStep hN L tau psi) (A (cayleyStep hN L tau psi)) =
        vsubG psi (A psi) := by
      rw [cayleyStep_eq_sub_resolvent]
      let u := cayleyResolventOp hN L tau psi
      have hu : vaddG u (A u) = psi := cayleyResolvent_right hN L tau psi
      change vaddG (vsubG u (A u)) (A (vsubG u (A u))) = vsubG psi (A psi)
      rw [hAlin_sub, ← hu, hAlin_add]
      funext k; dsimp [vaddG, vsubG, gadd, gsub]; apply gaussian_ext <;> cring
    have hAT : vaddG (taylor2Step hN L tau psi) (A (taylor2Step hN L tau psi)) =
        vaddG (vsubG psi (A psi)) (vscaleQ 2 (A (A (A psi)))) := by
      rw [hT, hAlin_add, hAlin_sub]
      have hAs : ∀ q v, A (vscaleQ q v) = vscaleQ q (A v) := fun q v => by
        dsimp [A]; rw [← matVec_cayleyGenMat, matVec_scaleQ, matVec_cayleyGenMat]
      rw [hAs, hAs]
      funext k; dsimp [vaddG, vsubG, vscaleQ, gadd, gsub, gscale]
      have hcomp : ∀ p a b c : Q, p - 2 * a + 2 * b + (a - 2 * b + 2 * c) = p - a + 2 * c := by
        intro p a b c
        calc p - 2 * a + 2 * b + (a - 2 * b + 2 * c)
          _ = (2 * b + -(2 * b)) + (a + -a) + (p - a + 2 * c) := by
            q_expand
            simp only [Q.two_mul, Q.mul_two, Q.mul_add, Q.add_mul, Q.mul_neg, Q.neg_mul, Q.neg_add, Q.neg_neg]
            q_ac
          _ = p - a + 2 * c := by rw [Q.add_neg_cancel, Q.add_neg_cancel, Q.zero_add, Q.zero_add]
      apply gaussian_ext
      · exact hcomp (psi k).re (A psi k).re (A (A psi) k).re (A (A (A psi)) k).re
      · exact hcomp (psi k).im (A psi k).im (A (A psi) k).im (A (A (A psi)) k).im
    rw [hAlin_sub]
    funext k
    have hUk := congrFun hU k
    have hATk := congrFun hAT k
    have hUre := congrArg GaussianRat.re hUk
    have hUim := congrArg GaussianRat.im hUk
    have hATre := congrArg GaussianRat.re hATk
    have hATim := congrArg GaussianRat.im hATk
    dsimp [vaddG, vsubG, vscaleQ, gadd, gsub, gscale] at hUre hUim hATre hATim ⊢
    apply gaussian_ext
    · calc (cayleyStep hN L tau psi k).re - (taylor2Step hN L tau psi k).re +
            ((A (cayleyStep hN L tau psi) k).re - (A (taylor2Step hN L tau psi) k).re)
        _ = ((cayleyStep hN L tau psi k).re + (A (cayleyStep hN L tau psi) k).re) -
            ((taylor2Step hN L tau psi k).re + (A (taylor2Step hN L tau psi) k).re) := by cring
        _ = ((psi k).re - (A psi k).re) - (((psi k).re - (A psi k).re) + 2 * (A (A (A psi)) k).re) := by
          rw [hUre, hATre]
        _ = -2 * (A (A (A psi)) k).re := by cring
    · calc (cayleyStep hN L tau psi k).im - (taylor2Step hN L tau psi k).im +
            ((A (cayleyStep hN L tau psi) k).im - (A (taylor2Step hN L tau psi) k).im)
        _ = ((cayleyStep hN L tau psi k).im + (A (cayleyStep hN L tau psi) k).im) -
            ((taylor2Step hN L tau psi k).im + (A (taylor2Step hN L tau psi) k).im) := by cring
        _ = ((psi k).im - (A psi k).im) - (((psi k).im - (A psi k).im) + 2 * (A (A (A psi)) k).im) := by
          rw [hUim, hATim]
        _ = -2 * (A (A (A psi)) k).im := by cring
  have hRes := congrArg (cayleyResolventOp hN L tau) hDiff
  rw [cayleyResolvent_left, hA3] at hRes
  exact hRes

/-- `DER-15000` (3): One-step Taylor squared remainder `<= tau^6 E_N(H_N^3 psi) / 16`. -/
theorem der15000_one_step_taylor_remainder {N : Nat} (hN : 0 < N) (L tau : Q) (psi : VecN N) :
    meanNormSq (vsubG (cayleyStep hN L tau psi) (taylor2Step hN L tau psi)) ≤
      powQ tau 6 * meanNormSq (lapPow hN L 3 psi) / 16 := by
  rw [cayley_sub_taylor2_identity]
  have h1 := der15000_resolvent_contraction hN L tau
    (vscaleG ⟨0, tau * tau * tau / 4⟩ (lapPow hN L 3 psi))
  rw [meanNormSq_scaleG] at h1
  have hg : gnorm ⟨0, tau * tau * tau / 4⟩ * meanNormSq (lapPow hN L 3 psi) =
      powQ tau 6 * meanNormSq (lapPow hN L 3 psi) / 16 := by
    simp only [gnorm, powQ]
    have h44 : (4 : Q)⁻¹ * (4 : Q)⁻¹ = (16 : Q)⁻¹ := by decide
    calc (0 * 0 + tau * tau * tau / 4 * (tau * tau * tau / 4)) * meanNormSq (lapPow hN L 3 psi)
      _ = ((4 : Q)⁻¹ * (4 : Q)⁻¹) * (tau * tau * tau * tau * tau * tau * meanNormSq (lapPow hN L 3 psi)) := by cring
      _ = 1 * tau * tau * tau * tau * tau * tau * meanNormSq (lapPow hN L 3 psi) / 16 := by rw [h44]; cring
  rw [hg] at h1
  exact h1

/-! ### `DER-15000` (4): Time-Doubling Rational Bound `T^6 B_3 / (256 M^4)` -/

theorem cayley_time_double_one_step_identity {N : Nat} (hN : 0 < N) (L tau : Q) (psi : VecN N) :
    vsubG (cayleyStep hN L tau psi) (cayleyStep hN L (tau / 2) (cayleyStep hN L (tau / 2) psi)) =
      cayleyResolventOp hN L tau
        (cayleyResolventOp hN L (tau / 2)
          (cayleyResolventOp hN L (tau / 2)
            (vscaleG ⟨0, tau * tau * tau / 16⟩ (lapPow hN L 3 psi)))) := by
  let A := cayleyGenOp hN L tau
  let B := cayleyGenOp hN L (tau / 2)
  let R1 := cayleyResolventOp hN L tau
  let R2 := cayleyResolventOp hN L (tau / 2)
  let w := R1 (R2 (R2 psi))
  have hBlin_add : ∀ u v, B (vaddG u v) = vaddG (B u) (B v) := fun u v => by
    dsimp [B]; rw [← matVec_cayleyGenMat, matVec_add, matVec_cayleyGenMat, matVec_cayleyGenMat]
  have hBlin_sub : ∀ u v, B (vsubG u v) = vsubG (B u) (B v) := fun u v => by
    dsimp [B]; rw [← matVec_cayleyGenMat, matVec_sub, matVec_cayleyGenMat, matVec_cayleyGenMat]
  have hAlin_add : ∀ u v, A (vaddG u v) = vaddG (A u) (A v) := fun u v => by
    dsimp [A]; rw [← matVec_cayleyGenMat, matVec_add, matVec_cayleyGenMat, matVec_cayleyGenMat]
  have hAlin_sub : ∀ u v, A (vsubG u v) = vsubG (A u) (A v) := fun u v => by
    dsimp [A]; rw [← matVec_cayleyGenMat, matVec_sub, matVec_cayleyGenMat, matVec_cayleyGenMat]
  have hA2B : ∀ v, A v = vscaleQ 2 (B v) := by
    intro v; funext x
    simp only [A, B, cayleyGenOp, vscaleQ, vscaleG, gscale, gmul]
    have h22 : (2 : Q) * (2 : Q)⁻¹ = 1 := by decide
    apply gaussian_ext
    · calc 0 * (lapOp hN L v x).re - tau / 2 * (lapOp hN L v x).im
        _ = -(((2 : Q) * (2 : Q)⁻¹) * (tau * (2 : Q)⁻¹ * (lapOp hN L v x).im)) := by rw [h22]; cring
        _ = 2 * (0 * (lapOp hN L v x).re - tau / 2 / 2 * (lapOp hN L v x).im) := by cring
    · calc 0 * (lapOp hN L v x).im + tau / 2 * (lapOp hN L v x).re
        _ = ((2 : Q) * (2 : Q)⁻¹) * (tau * (2 : Q)⁻¹ * (lapOp hN L v x).re) := by rw [h22]; cring
        _ = 2 * (0 * (lapOp hN L v x).im + tau / 2 / 2 * (lapOp hN L v x).re) := by cring
  have hB_scaleQ : ∀ q v, B (vscaleQ q v) = vscaleQ q (B v) := fun q v => by
    dsimp [B]; rw [← matVec_cayleyGenMat, matVec_scaleQ, matVec_cayleyGenMat]
  have hA_scaleQ : ∀ q v, A (vscaleQ q v) = vscaleQ q (A v) := fun q v => by
    dsimp [A]; rw [← matVec_cayleyGenMat, matVec_scaleQ, matVec_cayleyGenMat]
  have hU1 : cayleyStep hN L tau psi =
      vsubG (vaddG (vaddG w (vscaleQ 2 (B w))) (B (B w)))
            (A (vaddG (vaddG w (vscaleQ 2 (B w))) (B (B w)))) := by
    have hr2 : vaddG (R2 (R2 psi)) (B (R2 (R2 psi))) = R2 psi :=
      cayleyResolvent_right hN L (tau / 2) (R2 psi)
    have hr2' : vaddG (R2 psi) (B (R2 psi)) = psi :=
      cayleyResolvent_right hN L (tau / 2) psi
    have hR1 : R1 psi = vaddG (vaddG w (vscaleQ 2 (B w))) (B (B w)) := by
      have hstep1 : R1 (R2 psi) = vaddG w (B w) := by
        calc R1 (R2 psi) = R1 (vaddG (R2 (R2 psi)) (B (R2 (R2 psi)))) := congrArg R1 hr2.symm
          _ = vaddG w (B w) := by
            dsimp [R1, w]
            rw [cayleyResolventOp, matVec_add, ← cayleyResolventOp, ← cayleyResolventOp,
              ← cayleyGen_comm_resolvent]
      have hstep2 : R1 psi = vaddG (R1 (R2 psi)) (B (R1 (R2 psi))) := by
        calc R1 psi = R1 (vaddG (R2 psi) (B (R2 psi))) := congrArg R1 hr2'.symm
          _ = vaddG (R1 (R2 psi)) (B (R1 (R2 psi))) := by
            dsimp [R1]
            rw [cayleyResolventOp, matVec_add, ← cayleyResolventOp, ← cayleyResolventOp,
              ← cayleyGen_comm_resolvent]
      rw [hstep2, hstep1, hBlin_add]
      funext k; dsimp [vaddG, vscaleQ, gadd, gscale]; apply gaussian_ext <;> cring
    rw [cayleyStep_eq_sub_resolvent]
    change vsubG (R1 psi) (A (R1 psi)) = _
    rw [hR1]
  have hU2 : cayleyStep hN L (tau / 2) (cayleyStep hN L (tau / 2) psi) =
      vaddG (vaddG (vsubG w (vscaleQ 2 (B w))) (B (B w)))
            (A (vaddG (vsubG w (vscaleQ 2 (B w))) (B (B w)))) := by
    have hstep : ∀ v, cayleyStep hN L (tau / 2) v = vsubG (R2 v) (B (R2 v)) :=
      fun v => cayleyStep_eq_sub_resolvent hN L (tau / 2) v
    have hU2_R2 : cayleyStep hN L (tau / 2) (cayleyStep hN L (tau / 2) psi) =
        vaddG (vsubG (R2 (R2 psi)) (vscaleQ 2 (B (R2 (R2 psi))))) (B (B (R2 (R2 psi)))) := by
      rw [hstep, hstep]
      have hsubR2 : R2 (vsubG (R2 psi) (B (R2 psi))) = vsubG (R2 (R2 psi)) (B (R2 (R2 psi))) := by
        dsimp [R2]
        rw [cayleyResolventOp, matVec_sub, ← cayleyResolventOp, ← cayleyResolventOp,
          ← cayleyGen_comm_resolvent]
      rw [hsubR2, hBlin_sub]
      funext k; dsimp [vaddG, vsubG, vscaleQ, gadd, gsub, gscale]; apply gaussian_ext <;> cring
    have hr1 : R2 (R2 psi) = vaddG w (A w) := (cayleyResolvent_right hN L tau (R2 (R2 psi))).symm
    have hB_A : ∀ v, B (A v) = A (B v) := fun v => by rw [hA2B, hA2B, hB_scaleQ]
    rw [hU2_R2, hr1, hBlin_add, hBlin_add, hB_A, hB_A, hAlin_add, hAlin_sub, hA_scaleQ]
    funext k; dsimp [vaddG, vsubG, vscaleQ, gadd, gsub, gscale]; apply gaussian_ext <;> cring
  have hDiffW : vsubG (cayleyStep hN L tau psi)
      (cayleyStep hN L (tau / 2) (cayleyStep hN L (tau / 2) psi)) =
      vscaleQ (-4) (B (B (B w))) := by
    rw [hU1, hU2, hAlin_add, hAlin_add, hAlin_add, hAlin_sub,
      hA_scaleQ, hA2B w, hA2B (B w), hA2B (B (B w))]
    funext k; dsimp [vaddG, vsubG, vscaleQ, gadd, gsub, gscale]
    have hcomp : ∀ x0 x1 x2 x3 : Q,
        (x0 + 2 * x1 + x2 - (2 * x1 + 2 * (2 * x2) + 2 * x3)) -
        (x0 - 2 * x1 + x2 + (2 * x1 - 2 * (2 * x2) + 2 * x3)) = -4 * x3 := by
      intro x0 x1 x2 x3
      have h4 : (4 : Q) = 2 + 2 := by decide
      let M := x0 + -(x2 + x2 + x2)
      have h1 : x0 + 2 * x1 + x2 - (2 * x1 + 2 * (2 * x2) + 2 * x3) = M - 2 * x3 := by
        dsimp [M]
        calc x0 + 2 * x1 + x2 - (2 * x1 + 2 * (2 * x2) + 2 * x3)
          _ = (2 * x1 + -(2 * x1)) + (x2 + -x2) + (x0 + -(x2 + x2 + x2) - 2 * x3) := by
            q_expand
            simp only [Q.two_mul, Q.mul_two, Q.mul_add, Q.add_mul, Q.mul_neg, Q.neg_mul, Q.neg_add, Q.neg_neg]
            q_ac
          _ = x0 + -(x2 + x2 + x2) - 2 * x3 := by
            rw [Q.add_neg_cancel, Q.add_neg_cancel, Q.zero_add, Q.zero_add]
      have h2 : x0 - 2 * x1 + x2 + (2 * x1 - 2 * (2 * x2) + 2 * x3) = M + 2 * x3 := by
        dsimp [M]
        calc x0 - 2 * x1 + x2 + (2 * x1 - 2 * (2 * x2) + 2 * x3)
          _ = (2 * x1 + -(2 * x1)) + (x2 + -x2) + (x0 + -(x2 + x2 + x2) + 2 * x3) := by
            q_expand
            simp only [Q.two_mul, Q.mul_two, Q.mul_add, Q.add_mul, Q.mul_neg, Q.neg_mul, Q.neg_add, Q.neg_neg]
            q_ac
          _ = x0 + -(x2 + x2 + x2) + 2 * x3 := by
            rw [Q.add_neg_cancel, Q.add_neg_cancel, Q.zero_add, Q.zero_add]
      rw [h1, h2, h4]
      calc M - 2 * x3 - (M + 2 * x3)
        _ = (M + -M) + (-(2 * x3) + -(2 * x3)) := by q_ac
        _ = -(2 + 2) * x3 := by rw [Q.add_neg_cancel, Q.zero_add]; q_ac
    apply gaussian_ext
    · exact hcomp (w k).re (B w k).re (B (B w) k).re (B (B (B w)) k).re
    · exact hcomp (w k).im (B w k).im (B (B w) k).im (B (B (B w)) k).im
  have hB3_comm : B (B (B w)) = R1 (R2 (R2 (B (B (B psi))))) := by
    dsimp [w, R1, R2, B]
    rw [cayleyGen_comm_resolvent, cayleyGen_comm_resolvent, cayleyGen_comm_resolvent]
    rw [cayleyGen_comm_resolvent, cayleyGen_comm_resolvent, cayleyGen_comm_resolvent]
    rw [cayleyGen_comm_resolvent, cayleyGen_comm_resolvent, cayleyGen_comm_resolvent]
  have hScale_comm : vscaleQ (-4) (R1 (R2 (R2 (B (B (B psi)))))) =
      R1 (R2 (R2 (vscaleQ (-4) (B (B (B psi)))))) := by
    dsimp [R1, R2, cayleyResolventOp]
    rw [← matVec_scaleQ, ← matVec_scaleQ, ← matVec_scaleQ]
  have hB3_eval : vscaleQ (-4) (B (B (B psi))) =
      vscaleG ⟨0, tau * tau * tau / 16⟩ (lapPow hN L 3 psi) := by
    funext x
    simp only [lapPow, B, cayleyGenOp]
    have h1 : lapOp hN L (vscaleG ⟨0, tau / 2 / 2⟩ (lapOp hN L psi)) =
        vscaleG ⟨0, tau / 2 / 2⟩ (lapOp hN L (lapOp hN L psi)) := by
      rw [← matVec_lapMat, matVec_scaleG, matVec_lapMat]
    have h2 : lapOp hN L (vscaleG ⟨0, tau / 2 / 2⟩
          (vscaleG ⟨0, tau / 2 / 2⟩ (lapOp hN L (lapOp hN L psi)))) =
        vscaleG ⟨0, tau / 2 / 2⟩
          (vscaleG ⟨0, tau / 2 / 2⟩ (lapOp hN L (lapOp hN L (lapOp hN L psi)))) := by
      rw [← matVec_lapMat, matVec_scaleG, matVec_scaleG, matVec_lapMat]
    rw [h1, h2]
    dsimp [vscaleQ, vscaleG, gscale, gmul]
    have h16 : (4 : Q) * ((2 : Q)⁻¹ * (2 : Q)⁻¹ * ((2 : Q)⁻¹ * (2 : Q)⁻¹) * ((2 : Q)⁻¹ * (2 : Q)⁻¹)) = (16 : Q)⁻¹ := by decide
    apply gaussian_ext
    · calc (-4) * (0 * _ - tau / 2 / 2 * (0 * _ + tau / 2 / 2 * (0 * _ - tau / 2 / 2 * (lapOp hN L (lapOp hN L (lapOp hN L psi)) x).im)))
        _ = -(((4 : Q) * ((2 : Q)⁻¹ * (2 : Q)⁻¹ * ((2 : Q)⁻¹ * (2 : Q)⁻¹) * ((2 : Q)⁻¹ * (2 : Q)⁻¹))) *
              (tau * tau * tau * (lapOp hN L (lapOp hN L (lapOp hN L psi)) x).im)) := by cring
        _ = 0 * (lapOp hN L (lapOp hN L (lapOp hN L psi)) x).re -
              tau * tau * tau / 16 * (lapOp hN L (lapOp hN L (lapOp hN L psi)) x).im := by
          rw [h16]; cring
    · calc (-4) * (0 * _ + tau / 2 / 2 * (0 * _ - tau / 2 / 2 * (0 * _ + tau / 2 / 2 * (lapOp hN L (lapOp hN L (lapOp hN L psi)) x).re)))
        _ = ((4 : Q) * ((2 : Q)⁻¹ * (2 : Q)⁻¹ * ((2 : Q)⁻¹ * (2 : Q)⁻¹) * ((2 : Q)⁻¹ * (2 : Q)⁻¹))) *
              (tau * tau * tau * (lapOp hN L (lapOp hN L (lapOp hN L psi)) x).re) := by cring
        _ = 0 * (lapOp hN L (lapOp hN L (lapOp hN L psi)) x).im +
              tau * tau * tau / 16 * (lapOp hN L (lapOp hN L (lapOp hN L psi)) x).re := by
          rw [h16]; cring
  rw [hDiffW, hB3_comm, hScale_comm, hB3_eval]

theorem cayley_time_double_one_step_bound {N : Nat} (hN : 0 < N) (L tau : Q) (psi : VecN N) :
    meanNormSq (vsubG (cayleyStep hN L tau psi)
      (cayleyStep hN L (tau / 2) (cayleyStep hN L (tau / 2) psi))) ≤
      powQ tau 6 * meanNormSq (lapPow hN L 3 psi) / 256 := by
  rw [cayley_time_double_one_step_identity]
  let v0 := vscaleG ⟨0, tau * tau * tau / 16⟩ (lapPow hN L 3 psi)
  let v1 := cayleyResolventOp hN L (tau / 2) v0
  let v2 := cayleyResolventOp hN L (tau / 2) v1
  have h1 := der15000_resolvent_contraction hN L tau v2
  have h2 := der15000_resolvent_contraction hN L (tau / 2) v1
  have h3 := der15000_resolvent_contraction hN L (tau / 2) v0
  have hchain := ConstructiveRationalHost.le_trans h1 (ConstructiveRationalHost.le_trans h2 h3)
  dsimp [v0] at hchain
  rw [meanNormSq_scaleG] at hchain
  have hg : gnorm ⟨0, tau * tau * tau / 16⟩ * meanNormSq (lapPow hN L 3 psi) =
      powQ tau 6 * meanNormSq (lapPow hN L 3 psi) / 256 := by
    simp only [gnorm, powQ]
    have h256 : (16 : Q)⁻¹ * (16 : Q)⁻¹ = (256 : Q)⁻¹ := by decide
    calc (0 * 0 + tau * tau * tau / 16 * (tau * tau * tau / 16)) * meanNormSq (lapPow hN L 3 psi)
      _ = ((16 : Q)⁻¹ * (16 : Q)⁻¹) * (tau * tau * tau * tau * tau * tau * meanNormSq (lapPow hN L 3 psi)) := by cring
      _ = 1 * tau * tau * tau * tau * tau * tau * meanNormSq (lapPow hN L 3 psi) / 256 := by rw [h256]; cring
  rw [hg] at hchain
  exact hchain

/-- Generic telescoping identity for iterated linear maps `V1, V2` on `VecN N`. -/
def iterOp {N : Nat} (V : VecN N → VecN N) : Nat → VecN N → VecN N
  | 0, x => x
  | k + 1, x => V (iterOp V k x)

theorem iterOp_sub_telescope {N : Nat} (V1 V2 : VecN N → VecN N)
    (hV1sub : ∀ u v, V1 (vsubG u v) = vsubG (V1 u) (V1 v))
    (hV1add : ∀ u v, V1 (vaddG u v) = vaddG (V1 u) (V1 v)) :
    ∀ (M : Nat) (x : VecN N),
      vsubG (iterOp V1 M x) (iterOp V2 M x) =
        sumVec (fun j : Fin M =>
          iterOp V1 (M - 1 - j.val) (vsubG (V1 (iterOp V2 j.val x)) (V2 (iterOp V2 j.val x))))
  | 0, x => by
    funext k
    simp only [iterOp, vsubG, sumVec, gsub_self, sumFinG_empty]
  | M + 1, x => by
    have ih := iterOp_sub_telescope V1 V2 hV1sub hV1add M x
    have hstep : vsubG (iterOp V1 (M + 1) x) (iterOp V2 (M + 1) x) =
        vaddG (V1 (vsubG (iterOp V1 M x) (iterOp V2 M x)))
              (vsubG (V1 (iterOp V2 M x)) (V2 (iterOp V2 M x))) := by
      simp only [iterOp]
      rw [hV1sub]
      funext k; dsimp [vaddG, vsubG, gadd, gsub]; apply gaussian_ext <;> cring
    rw [hstep, ih]
    have hV1sum : ∀ (f : Fin M → VecN N), V1 (sumVec f) = sumVec (fun j => V1 (f j)) := by
      intro f
      have haux : ∀ (k : Nat) (hk : k ≤ M),
          V1 (fun z => sumFinAux gzero gadd (fun j => f j z) k hk) =
            fun z => sumFinAux gzero gadd (fun j => V1 (f j) z) k hk := by
        intro k hk
        induction k with
        | zero =>
          have h0 := hV1sub (@vzeroG N) (@vzeroG N)
          have hs : vsubG (@vzeroG N) (@vzeroG N) = (@vzeroG N) := by
            funext z; simp [vsubG, vzeroG, gsub_self]
          rw [hs] at h0
          funext z
          change V1 vzeroG z = gzero
          have hkz := congrFun h0 z
          dsimp [vsubG, vzeroG, gsub] at hkz
          rw [hkz]; exact gsub_self _
        | succ k ihk =>
          have h1 : (fun z => sumFinAux gzero gadd (fun j => f j z) (k + 1) hk) =
              vaddG (fun z => sumFinAux gzero gadd (fun j => f j z) k (Nat.le_of_succ_le hk))
                    (f ⟨k, hk⟩) := rfl
          rw [h1, hV1add, ihk (Nat.le_of_succ_le hk)]
          rfl
      exact haux M (Nat.le_refl M)
    rw [hV1sum]
    funext z
    change gadd (sumFinAux gzero gadd
        (fun j : Fin M => V1 (iterOp V1 (M - 1 - j.val)
          (vsubG (V1 (iterOp V2 j.val x)) (V2 (iterOp V2 j.val x)))) z) M (Nat.le_refl M))
      (vsubG (V1 (iterOp V2 M x)) (V2 (iterOp V2 M x)) z) =
      gadd (sumFinAux gzero gadd
        (fun j : Fin (M + 1) => iterOp V1 (M + 1 - 1 - j.val)
          (vsubG (V1 (iterOp V2 j.val x)) (V2 (iterOp V2 j.val x))) z) M (Nat.le_succ M))
        (iterOp V1 (M + 1 - 1 - M) (vsubG (V1 (iterOp V2 M x)) (V2 (iterOp V2 M x))) z)
    have hsub0 : M + 1 - 1 - M = 0 := by omega
    rw [hsub0]
    congr 1
    have haux : ∀ (k : Nat) (hk : k ≤ M),
        sumFinAux gzero gadd (fun j : Fin M => V1 (iterOp V1 (M - 1 - j.val)
          (vsubG (V1 (iterOp V2 j.val x)) (V2 (iterOp V2 j.val x)))) z) k hk =
        sumFinAux gzero gadd (fun j : Fin (M + 1) => iterOp V1 (M + 1 - 1 - j.val)
          (vsubG (V1 (iterOp V2 j.val x)) (V2 (iterOp V2 j.val x))) z) k (Nat.le_succ_of_le hk) := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ihk =>
        simp only [sumFinAux]
        rw [ihk (Nat.le_of_succ_le hk)]
        have heq : M + 1 - 1 - k = (M - 1 - k) + 1 := by omega
        rw [heq]
        rfl
    exact haux M (Nat.le_refl M)

theorem cayleyIter_two_mul {N : Nat} (hN : 0 < N) (L tau : Q) (M : Nat) (psi : VecN N) :
    cayleyIter hN L tau (2 * M) psi =
      iterOp (fun v => cayleyStep hN L tau (cayleyStep hN L tau v)) M psi := by
  induction M with
  | zero => rfl
  | succ M ih =>
    have h2 : 2 * (M + 1) = (2 * M + 1) + 1 := by omega
    rw [h2]
    simp only [cayleyIter, iterOp, ih]

theorem cayleyIter_eq_iterOp {N : Nat} (hN : 0 < N) (L tau : Q) (M : Nat) (psi : VecN N) :
    cayleyIter hN L tau M psi = iterOp (cayleyStep hN L tau) M psi := by
  induction M with
  | zero => rfl
  | succ M ih => simp only [cayleyIter, iterOp, ih]

/-- `DER-15000` (4): Time-doubling rational bound `E_N(U_{N,M}^M psi - U_{N,2M}^{2M} psi) <= T^6 B_3 / (256 M^4)`. -/
theorem der15000_time_doubling_bound {N M : Nat} (hN : 4 ≤ N) (hM : 1 ≤ M)
    (L T B3 : Q) (_hL : 0 < L) (hT : 0 ≤ T) (psi : VecN N)
    (hB3 : meanNormSq (lapPow (by omega : 0 < N) L 3 psi) ≤ B3) :
    meanNormSq (vsubG
      (cayleyIter (by omega : 0 < N) L (T / natToQ M) M psi)
      (cayleyIter (by omega : 0 < N) L (T / natToQ (2 * M)) (2 * M) psi)) ≤
      powQ T 6 * B3 / (256 * powQ (natToQ M) 4) := by
  have hNpos : 0 < N := by omega
  have hMpos : 0 < M := by omega
  have hMne : natToQ M ≠ 0 := natToQ_ne_zero hMpos
  let tau1 := T / natToQ M
  have htau2 : T / natToQ (2 * M) = tau1 / 2 := by
    dsimp [tau1]
    rw [natToQ_mul, natToQ_two]; cring
  rw [htau2, cayleyIter_eq_iterOp, cayleyIter_two_mul]
  let V1 := cayleyStep hNpos L tau1
  let V2 := fun v => cayleyStep hNpos L (tau1 / 2) (cayleyStep hNpos L (tau1 / 2) v)
  have hV1sub : ∀ u v, V1 (vsubG u v) = vsubG (V1 u) (V1 v) := fun u v => matVec_sub _ u v
  have hV1add : ∀ u v, V1 (vaddG u v) = vaddG (V1 u) (V1 v) := fun u v => matVec_add _ u v
  rw [iterOp_sub_telescope V1 V2 hV1sub hV1add M psi]
  have hCS := meanNormSq_sumVec_le hNpos (fun j : Fin M =>
    iterOp V1 (M - 1 - j.val) (vsubG (V1 (iterOp V2 j.val psi)) (V2 (iterOp V2 j.val psi))))
  have hTerm : ∀ j : Fin M,
      meanNormSq (iterOp V1 (M - 1 - j.val)
        (vsubG (V1 (iterOp V2 j.val psi)) (V2 (iterOp V2 j.val psi)))) ≤
      powQ tau1 6 * B3 / 256 := by
    intro j
    rw [← cayleyIter_eq_iterOp, cayleyIter_norm_preserving]
    have h1 := cayley_time_double_one_step_bound hNpos L tau1 (iterOp V2 j.val psi)
    have hV2_lap : ∀ k (v : VecN N),
        lapPow hNpos L 3 (iterOp V2 k v) = iterOp V2 k (lapPow hNpos L 3 v) := by
      have h1lap : ∀ v, lapOp hNpos L (V2 v) = V2 (lapOp hNpos L v) := fun v => by
        dsimp [V2]; rw [lapOp_comm_cayleyStep, lapOp_comm_cayleyStep]
      have h3lap : ∀ v, lapPow hNpos L 3 (V2 v) = V2 (lapPow hNpos L 3 v) := fun v => by
        simp only [lapPow, h1lap]
      intro k
      induction k with
      | zero => intro v; rfl
      | succ k ihk => intro v; simp only [iterOp, h3lap, ihk]
    have hV2_norm : ∀ k (v : VecN N), meanNormSq (iterOp V2 k v) = meanNormSq v := by
      intro k
      induction k with
      | zero => intro v; rfl
      | succ k ihk =>
        intro v
        simp only [iterOp, V2, der15000_cayley_norm_preserving, ihk]
    rw [hV2_lap, hV2_norm] at h1
    have htau_nn : 0 ≤ tau1 := q_div_nonneg hT (natToQ_pos hMpos)
    have h2 : powQ tau1 6 * meanNormSq (lapPow hNpos L 3 psi) / 256 ≤ powQ tau1 6 * B3 / 256 :=
      q_div_le_div_of_pos_right (by decide : (0 : Q) < 256)
        (q_mul_le_mul_of_nonneg_left (powQ_nonneg htau_nn 6) hB3)
    exact ConstructiveRationalHost.le_trans h1 h2
  have hSum : natToQ M * sumFinQ (fun j : Fin M =>
      meanNormSq (iterOp V1 (M - 1 - j.val)
        (vsubG (V1 (iterOp V2 j.val psi)) (V2 (iterOp V2 j.val psi))))) ≤
      natToQ M * (natToQ M * (powQ tau1 6 * B3 / 256)) := by
    apply q_mul_le_mul_of_nonneg_left (natToQ_nonneg M)
    rw [← sumFinQ_const]
    exact sumFinQ_le_sumFinQ _ _ hTerm
  have hEq : natToQ M * (natToQ M * (powQ tau1 6 * B3 / 256)) =
      powQ T 6 * B3 / (256 * powQ (natToQ M) 4) := by
    have hMi : natToQ M * (natToQ M)⁻¹ = 1 := Q.mul_inv_cancel _ hMne
    dsimp [tau1]
    simp only [powQ]
    calc natToQ M * (natToQ M * (1 * (T / natToQ M) * (T / natToQ M) * (T / natToQ M) * (T / natToQ M) * (T / natToQ M) * (T / natToQ M) * B3 / 256))
      _ = (natToQ M * (natToQ M)⁻¹) * (natToQ M * (natToQ M)⁻¹) *
          (1 * T * T * T * T * T * T * B3 / (256 * (1 * natToQ M * natToQ M * natToQ M * natToQ M))) := by
        q_expand; ac_rfl
      _ = 1 * T * T * T * T * T * T * B3 / (256 * (1 * natToQ M * natToQ M * natToQ M * natToQ M)) := by
        rw [hMi, Q.one_mul, Q.one_mul]
  rw [hEq] at hSum
  exact ConstructiveRationalHost.le_trans hCS hSum

/-! ### `DER-15000` (5): Spatial Doubling (`H_N R - R H_{2N} = -(L/N)^2 R H_{2N}^2 / 8`) -/

/-- Even-site restriction `(R f)(j) = f(2 j)` from `Fin (2*N)` to `Fin N`. -/
def restrictEven {N : Nat} (f : VecN (2 * N)) : VecN N :=
  fun j => f ⟨2 * j.val, by omega⟩

/-- `DER-15000` (5a): Even-site restriction norm bound `E_N(R f) <= 2 E_{2N}(f)`. -/
theorem der15000_restriction_norm_bound {N : Nat} (hN : 0 < N) (f : VecN (2 * N)) :
    meanNormSq (restrictEven f) ≤ 2 * meanNormSq f := by
  unfold meanNormSq countNormSq restrictEven
  have h1 := sumFinQ_even_le (fun k : Fin (2 * N) => gnorm (f k)) (fun k => gnorm_nonnegative (f k))
  have h2 := q_div_le_div_of_pos_right (natToQ_pos hN) h1
  have hEq : sumFinQ (fun k : Fin (2 * N) => gnorm (f k)) / natToQ N =
      2 * (sumFinQ (fun k : Fin (2 * N) => gnorm (f k)) / natToQ (2 * N)) := by
    have h2i : (2 : Q) * (2 : Q)⁻¹ = 1 := by decide
    rw [natToQ_mul, natToQ_two]
    calc sumFinQ (fun k : Fin (2 * N) => gnorm (f k)) / natToQ N
      _ = (2 * (2 : Q)⁻¹) * (sumFinQ (fun k : Fin (2 * N) => gnorm (f k)) / natToQ N) := by
        rw [h2i, Q.one_mul]
      _ = 2 * (sumFinQ (fun k : Fin (2 * N) => gnorm (f k)) / (2 * natToQ N)) := by
        q_expand; ac_rfl
  rw [hEq] at h2
  exact h2

theorem shiftR_even_twice {N : Nat} (hN : 0 < N) (j : Fin N) :
    shiftR (by omega : 0 < 2 * N) (shiftR (by omega : 0 < 2 * N) ⟨2 * j.val, by omega⟩) =
      ⟨2 * (shiftR hN j).val, by omega⟩ := by
  apply Fin.ext
  dsimp [shiftR]
  by_cases hj : j.val + 1 < N
  · rw [Nat.mod_eq_of_lt (by omega : 2 * j.val + 1 < 2 * N),
      Nat.mod_eq_of_lt (by omega : 2 * j.val + 1 + 1 < 2 * N),
      Nat.mod_eq_of_lt hj]
    omega
  · have hjeq : j.val + 1 = N := by omega
    rw [Nat.mod_eq_of_lt (by omega : 2 * j.val + 1 < 2 * N)]
    have h2 : 2 * j.val + 1 + 1 = 2 * N := by omega
    rw [h2, Nat.mod_self, hjeq, Nat.mod_self]

theorem shiftL_even_twice {N : Nat} (hN : 0 < N) (j : Fin N) :
    shiftL (by omega : 0 < 2 * N) (shiftL (by omega : 0 < 2 * N) ⟨2 * j.val, by omega⟩) =
      ⟨2 * (shiftL hN j).val, by omega⟩ := by
  apply Fin.ext
  dsimp [shiftL]
  by_cases hj : j.val = 0
  · rw [hj]
    have h01 : 2 * 0 + 2 * N - 1 < 2 * N := by omega
    have h02 : 0 + N - 1 < N := by omega
    rw [Nat.mod_eq_of_lt h01, Nat.mod_eq_of_lt h02]
    have h2 : 2 * 0 + 2 * N - 1 + 2 * N - 1 = (2 * N - 2) + 2 * N := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 2 * N - 2 < 2 * N)]
    omega
  · have h1 : 2 * j.val + 2 * N - 1 = (2 * j.val - 1) + 2 * N := by omega
    have h1lt : 2 * j.val - 1 < 2 * N := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h1lt]
    have h2 : 2 * j.val - 1 + 2 * N - 1 = (2 * j.val - 2) + 2 * N := by omega
    have h2lt : 2 * j.val - 2 < 2 * N := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt h2lt]
    have h3 : j.val + N - 1 = (j.val - 1) + N := by omega
    have h3lt : j.val - 1 < N := by omega
    rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt h3lt]
    omega

/-- `DER-15000` (5b): Exact spatial stencil identity `H_N R - R H_{2N} = -((L/N)^2 / 8) R H_{2N}^2`. -/
theorem der15000_spatial_stencil_identity {N : Nat} (hN : 0 < N) (L : Q) (hL : L ≠ 0)
    (f : VecN (2 * N)) :
    vsubG (lapOp hN L (restrictEven f)) (restrictEven (lapOp (by omega : 0 < 2 * N) L f)) =
      vscaleQ (-((L / natToQ N) * (L / natToQ N) / 8))
        (restrictEven (lapPow (by omega : 0 < 2 * N) L 2 f)) := by
  have h2N : 0 < 2 * N := by omega
  have hNne : natToQ N ≠ 0 := natToQ_ne_zero hN
  have hNinvNe : (natToQ N)⁻¹ ≠ 0 := fun hz =>
    (by decide : (0 : Q) ≠ 1) (by have h := Q.mul_inv_cancel (natToQ N) hNne; rw [hz, Q.mul_zero] at h; exact h)
  have hDivNe : L / natToQ N ≠ 0 := fun hz => by
    rw [Q.div_def] at hz
    cases Q.mul_eq_zero.mp hz with
    | inl h => exact hL h
    | inr h => exact hNinvNe h
  let u := 2 * (L / natToQ N) * (L / natToQ N)
  have huNe : u ≠ 0 := fun hz => by
    dsimp [u] at hz
    cases Q.mul_eq_zero.mp hz with
    | inl h =>
      cases Q.mul_eq_zero.mp h with
      | inl h2 => exact (by decide : (2 : Q) ≠ 0) h2
      | inr h1 => exact hDivNe h1
    | inr h1 => exact hDivNe h1
  let u2 := 2 * (L / natToQ (2 * N)) * (L / natToQ (2 * N))
  have hu2Rel : 4 * u2 = u := by
    have h4 : (4 : Q) * (2 : Q)⁻¹ * (2 : Q)⁻¹ = 1 := by decide
    dsimp [u, u2]
    rw [natToQ_mul, natToQ_two]
    calc 4 * (2 * (L / (2 * natToQ N)) * (L / (2 * natToQ N)))
      _ = ((4 : Q) * (2 : Q)⁻¹ * (2 : Q)⁻¹) * (2 * (L / natToQ N) * (L / natToQ N)) := by
        q_expand; ac_rfl
      _ = 2 * (L / natToQ N) * (L / natToQ N) := by rw [h4, Q.one_mul]
  have hu2Ne : u2 ≠ 0 := fun hz => huNe (by rw [← hu2Rel, hz, Q.mul_zero])
  have hc2N : lapCoeff (2 * N) L = 4 * lapCoeff N L := by
    unfold lapCoeff
    change 1 / u2 = 4 * (1 / u)
    have hprod : u2 * (4 * u⁻¹) = 1 := by
      calc u2 * (4 * u⁻¹) = (4 * u2) * u⁻¹ := by q_expand; ac_rfl
        _ = u * u⁻¹ := by rw [hu2Rel]
        _ = 1 := Q.mul_inv_cancel u huNe
    calc 1 / u2 = u2⁻¹ := by rw [Q.div_def, Q.one_mul]
      _ = u2⁻¹ * (u2 * (4 * u⁻¹)) := by rw [hprod, Q.mul_one]
      _ = (u2⁻¹ * u2) * (4 * u⁻¹) := (Q.mul_assoc u2⁻¹ u2 (4 * u⁻¹)).symm
      _ = 4 * (1 / u) := by rw [Q.inv_mul_cancel u2 hu2Ne, Q.one_mul, Q.div_def, Q.one_mul]
  have hcoeff : -((L / natToQ N) * (L / natToQ N) / 8) *
      (lapCoeff (2 * N) L * lapCoeff (2 * N) L) = -lapCoeff N L := by
    rw [hc2N]
    unfold lapCoeff
    change -((L / natToQ N) * (L / natToQ N) / 8) * ((4 * (1 / u)) * (4 * (1 / u))) = -(1 / u)
    have h2 : (4 : Q) * 4 * (2 : Q)⁻¹ * (8 : Q)⁻¹ = 1 := by decide
    have hsq : (L / natToQ N) * (L / natToQ N) = (2 : Q)⁻¹ * u := by
      have h2i : (2 : Q)⁻¹ * 2 = 1 := by decide
      dsimp [u]
      calc (L / natToQ N) * (L / natToQ N)
        _ = ((2 : Q)⁻¹ * 2) * ((L / natToQ N) * (L / natToQ N)) := by rw [h2i, Q.one_mul]
        _ = (2 : Q)⁻¹ * (2 * (L / natToQ N) * (L / natToQ N)) := by q_expand; ac_rfl
    rw [hsq]
    calc -((2 : Q)⁻¹ * u / 8) * (4 * (1 / u) * (4 * (1 / u)))
      _ = -(((4 : Q) * 4 * (2 : Q)⁻¹ * (8 : Q)⁻¹) * (u * u⁻¹) * u⁻¹) := by q_expand; ac_rfl
      _ = -(1 / u) := by rw [h2, Q.mul_inv_cancel u huNe, Q.one_mul, Q.one_mul, Q.div_def, Q.one_mul]
  funext j
  let k0 : Fin (2 * N) := ⟨2 * j.val, by omega⟩
  let kp1 := shiftR h2N k0
  let km1 := shiftL h2N k0
  let kp2 := shiftR h2N kp1
  let km2 := shiftL h2N km1
  have hp2 : kp2 = ⟨2 * (shiftR hN j).val, by omega⟩ := shiftR_even_twice hN j
  have hm2 : km2 = ⟨2 * (shiftL hN j).val, by omega⟩ := shiftL_even_twice hN j
  have hLR : shiftL h2N kp1 = k0 := shiftL_shiftR h2N k0
  have hRL : shiftR h2N km1 = k0 := shiftR_shiftL h2N k0
  dsimp [vsubG, vscaleQ, restrictEven, lapPow, lapOp]
  rw [← hp2, ← hm2, hLR, hRL]
  let c := lapCoeff N L
  let c2 := lapCoeff (2 * N) L
  let h := L / natToQ N
  have hc2 : c2 = 4 * c := hc2N
  have hce : -(h * h / 8) * (c2 * c2) = -c := hcoeff
  have hcomp : ∀ x0 xp1 xm1 xp2 xm2 : Q,
      c * (2 * x0 - (xp2 + xm2)) - c2 * (2 * x0 - (xp1 + xm1)) =
      -(h * h / 8) * (c2 * (2 * (c2 * (2 * x0 - (xp1 + xm1))) -
        (c2 * (2 * xp1 - (xp2 + x0)) + c2 * (2 * xm1 - (x0 + xm2))))) := by
    intro x0 xp1 xm1 xp2 xm2
    have hR : -(h * h / 8) * (c2 * (2 * (c2 * (2 * x0 - (xp1 + xm1))) -
        (c2 * (2 * xp1 - (xp2 + x0)) + c2 * (2 * xm1 - (x0 + xm2))))) =
        (-(h * h / 8) * (c2 * c2)) *
          (2 * (2 * x0 - (xp1 + xm1)) - ((2 * xp1 - (xp2 + x0)) + (2 * xm1 - (x0 + xm2)))) := by
      q_expand; ac_rfl
    rw [hR, hce, hc2]
    have hLfac : c * (2 * x0 - (xp2 + xm2)) - 4 * c * (2 * x0 - (xp1 + xm1)) =
        c * ((2 * x0 - (xp2 + xm2)) - 4 * (2 * x0 - (xp1 + xm1))) := by q_ac
    have hRfac : -c * (2 * (2 * x0 - (xp1 + xm1)) - (2 * xp1 - (xp2 + x0) + (2 * xm1 - (x0 + xm2)))) =
        c * (-(2 * (2 * x0 - (xp1 + xm1)) - (2 * xp1 - (xp2 + x0) + (2 * xm1 - (x0 + xm2))))) := by q_ac
    rw [hLfac, hRfac]
    congr 1
    have hc6 : (2 : Q) - 4 * 2 = -6 := by decide
    have hc6' : -((2 : Q) * 2 + 1 + 1) = -6 := by decide
    have hc4 : (2 : Q) + 2 = 4 := by decide
    have h1 : (2 * x0 - (xp2 + xm2)) - 4 * (2 * x0 - (xp1 + xm1)) =
        (-6) * x0 + 4 * xp1 + 4 * xm1 - xp2 - xm2 := by
      rw [← hc6]; q_ac
    have h2 : -(2 * (2 * x0 - (xp1 + xm1)) - (2 * xp1 - (xp2 + x0) + (2 * xm1 - (x0 + xm2)))) =
        (-6) * x0 + 4 * xp1 + 4 * xm1 - xp2 - xm2 := by
      rw [← hc6', ← hc4]; q_ac
    rw [h1, h2]
  change gsub (gscale c (gsub (gscale 2 (f k0)) (gadd (f kp2) (f km2))))
      (gscale c2 (gsub (gscale 2 (f k0)) (gadd (f kp1) (f km1)))) =
    gscale (-(h * h / 8)) (gscale c2
      (gsub (gscale 2 (gscale c2 (gsub (gscale 2 (f k0)) (gadd (f kp1) (f km1)))))
        (gadd (gscale c2 (gsub (gscale 2 (f kp1)) (gadd (f kp2) (f k0))))
              (gscale c2 (gsub (gscale 2 (f km1)) (gadd (f k0) (f km2)))))))
  apply gaussian_ext
  · exact hcomp (f k0).re (f kp1).re (f km1).re (f kp2).re (f km2).re
  · exact hcomp (f k0).im (f kp1).im (f km1).im (f kp2).im (f km2).im

theorem cayley_spatial_one_step_identity {N : Nat} (hN : 0 < N) (L tau : Q) (hL : L ≠ 0)
    (g : VecN (2 * N)) :
    vsubG (cayleyStep hN L tau (restrictEven g))
          (restrictEven (cayleyStep (by omega : 0 < 2 * N) L tau g)) =
      cayleyResolventOp hN L tau
        (vscaleG ⟨0, tau * (L / natToQ N) * (L / natToQ N) / 8⟩
          (restrictEven (cayleyResolventOp (by omega : 0 < 2 * N) L tau
            (lapPow (by omega : 0 < 2 * N) L 2 g)))) := by
  have h2N : 0 < 2 * N := by omega
  let u := cayleyResolventOp h2N L tau g
  have hu : vaddG u (cayleyGenOp h2N L tau u) = g := cayleyResolvent_right h2N L tau g
  have hU2 : cayleyStep h2N L tau g = vsubG (vscaleQ 2 u) g := by
    rw [cayleyStep_eq_sub_resolvent]
    funext x
    have hux := congrFun hu x
    have hre := congrArg GaussianRat.re hux
    have him := congrArg GaussianRat.im hux
    dsimp [u, vaddG, vsubG, vscaleQ, gadd, gsub, gscale] at hre him ⊢
    apply gaussian_ext
    · rw [← hre]; cring
    · rw [← him]; cring
  have hU1 : cayleyStep hN L tau (restrictEven g) =
      vsubG (vscaleQ 2 (cayleyResolventOp hN L tau (restrictEven g))) (restrictEven g) := by
    let v := cayleyResolventOp hN L tau (restrictEven g)
    have hv : vaddG v (cayleyGenOp hN L tau v) = restrictEven g := cayleyResolvent_right hN L tau _
    rw [cayleyStep_eq_sub_resolvent]
    funext x
    have hvx := congrFun hv x
    have hre := congrArg GaussianRat.re hvx
    have him := congrArg GaussianRat.im hvx
    dsimp [v, vaddG, vsubG, vscaleQ, gadd, gsub, gscale] at hre him ⊢
    apply gaussian_ext
    · rw [← hre]; cring
    · rw [← him]; cring
  have hResDiff : vsubG (cayleyResolventOp hN L tau (restrictEven g)) (restrictEven u) =
      cayleyResolventOp hN L tau (vsubG (restrictEven (cayleyGenOp h2N L tau u))
        (cayleyGenOp hN L tau (restrictEven u))) := by
    have h1 : vaddG (vsubG (cayleyResolventOp hN L tau (restrictEven g)) (restrictEven u))
        (cayleyGenOp hN L tau (vsubG (cayleyResolventOp hN L tau (restrictEven g)) (restrictEven u))) =
        vsubG (restrictEven (cayleyGenOp h2N L tau u)) (cayleyGenOp hN L tau (restrictEven u)) := by
      rw [← matVec_cayleyGenMat, matVec_sub, matVec_cayleyGenMat, matVec_cayleyGenMat]
      have hrg := cayleyResolvent_right hN L tau (restrictEven g)
      have hrg' : restrictEven g = vaddG (restrictEven u) (restrictEven (cayleyGenOp h2N L tau u)) := by
        rw [← hu]; rfl
      funext x
      have h1x := congrFun hrg x
      have h2x := congrFun hrg' x
      have h1re := congrArg GaussianRat.re h1x
      have h1im := congrArg GaussianRat.im h1x
      have h2re := congrArg GaussianRat.re h2x
      have h2im := congrArg GaussianRat.im h2x
      dsimp [vaddG, vsubG, gadd, gsub] at h1re h1im h2re h2im ⊢
      apply gaussian_ext
      · calc ((cayleyResolventOp hN L tau (restrictEven g) x).re - (restrictEven u x).re) +
             ((cayleyGenOp hN L tau (cayleyResolventOp hN L tau (restrictEven g)) x).re - (cayleyGenOp hN L tau (restrictEven u) x).re)
          _ = ((cayleyResolventOp hN L tau (restrictEven g) x).re + (cayleyGenOp hN L tau (cayleyResolventOp hN L tau (restrictEven g)) x).re) -
              (restrictEven u x).re - (cayleyGenOp hN L tau (restrictEven u) x).re := by q_expand; ac_rfl
          _ = ((restrictEven u x).re + (restrictEven (cayleyGenOp h2N L tau u) x).re) -
              (restrictEven u x).re - (cayleyGenOp hN L tau (restrictEven u) x).re := by rw [h1re, h2re]
          _ = (restrictEven (cayleyGenOp h2N L tau u) x).re - (cayleyGenOp hN L tau (restrictEven u) x).re := by cring
      · calc ((cayleyResolventOp hN L tau (restrictEven g) x).im - (restrictEven u x).im) +
             ((cayleyGenOp hN L tau (cayleyResolventOp hN L tau (restrictEven g)) x).im - (cayleyGenOp hN L tau (restrictEven u) x).im)
          _ = ((cayleyResolventOp hN L tau (restrictEven g) x).im + (cayleyGenOp hN L tau (cayleyResolventOp hN L tau (restrictEven g)) x).im) -
              (restrictEven u x).im - (cayleyGenOp hN L tau (restrictEven u) x).im := by q_expand; ac_rfl
          _ = ((restrictEven u x).im + (restrictEven (cayleyGenOp h2N L tau u) x).im) -
              (restrictEven u x).im - (cayleyGenOp hN L tau (restrictEven u) x).im := by rw [h1im, h2im]
          _ = (restrictEven (cayleyGenOp h2N L tau u) x).im - (cayleyGenOp hN L tau (restrictEven u) x).im := by cring
    have h2 := congrArg (cayleyResolventOp hN L tau) h1
    rw [cayleyResolvent_left] at h2
    exact h2
  have hDiff2 : vsubG (cayleyStep hN L tau (restrictEven g)) (restrictEven (cayleyStep h2N L tau g)) =
      vscaleQ 2 (vsubG (cayleyResolventOp hN L tau (restrictEven g)) (restrictEven u)) := by
    rw [hU1, hU2]
    funext x; dsimp [vsubG, vscaleQ, restrictEven, gscale, gsub]; apply gaussian_ext <;> cring
  rw [hDiff2, hResDiff, cayleyResolventOp, ← matVec_scaleQ, ← cayleyResolventOp]
  congr 1
  have hStencil := der15000_spatial_stencil_identity hN L hL u
  have hLap2 : lapPow h2N L 2 u = cayleyResolventOp h2N L tau (lapPow h2N L 2 g) := by
    dsimp [u, lapPow]
    rw [lapOp_comm_resolvent, lapOp_comm_resolvent]
  rw [hLap2] at hStencil
  funext x
  have hsx := congrFun hStencil x
  have hre := congrArg GaussianRat.re hsx
  have him := congrArg GaussianRat.im hsx
  dsimp [vsubG, vscaleQ, restrictEven, gsub, gscale] at hre him
  dsimp [vscaleQ, vsubG, vscaleG, restrictEven, cayleyGenOp, gscale, gsub, gmul]
  have h2i : (2 : Q) * (2 : Q)⁻¹ = 1 := by decide
  have him' : (lapOp hN L (fun j => u ⟨2 * j.val, by omega⟩) x).im - (lapOp h2N L u ⟨2 * x.val, by omega⟩).im =
      -((L / natToQ N) * (L / natToQ N) / 8) * (cayleyResolventOp h2N L tau (lapPow h2N L 2 g) ⟨2 * x.val, by omega⟩).im := him
  have hre' : (lapOp hN L (fun j => u ⟨2 * j.val, by omega⟩) x).re - (lapOp h2N L u ⟨2 * x.val, by omega⟩).re =
      -((L / natToQ N) * (L / natToQ N) / 8) * (cayleyResolventOp h2N L tau (lapPow h2N L 2 g) ⟨2 * x.val, by omega⟩).re := hre
  apply gaussian_ext
  · calc 2 * (0 * (lapOp h2N L u ⟨2 * x.val, by omega⟩).re - tau / 2 * (lapOp h2N L u ⟨2 * x.val, by omega⟩).im -
              (0 * (lapOp hN L (fun j => u ⟨2 * j.val, by omega⟩) x).re - tau / 2 * (lapOp hN L (fun j => u ⟨2 * j.val, by omega⟩) x).im))
      _ = (2 * (2 : Q)⁻¹) * tau * ((lapOp hN L (fun j => u ⟨2 * j.val, by omega⟩) x).im - (lapOp h2N L u ⟨2 * x.val, by omega⟩).im) := by
        q_ac
      _ = tau * (-((L / natToQ N) * (L / natToQ N) / 8) * (cayleyResolventOp h2N L tau (lapPow h2N L 2 g) ⟨2 * x.val, by omega⟩).im) := by
        rw [h2i, Q.one_mul, him']
      _ = 0 * (cayleyResolventOp h2N L tau (lapPow h2N L 2 g) ⟨2 * x.val, by omega⟩).re -
          tau * (L / natToQ N) * (L / natToQ N) / 8 * (cayleyResolventOp h2N L tau (lapPow h2N L 2 g) ⟨2 * x.val, by omega⟩).im := by
        q_ac
  · calc 2 * (0 * (lapOp h2N L u ⟨2 * x.val, by omega⟩).im + tau / 2 * (lapOp h2N L u ⟨2 * x.val, by omega⟩).re -
              (0 * (lapOp hN L (fun j => u ⟨2 * j.val, by omega⟩) x).im + tau / 2 * (lapOp hN L (fun j => u ⟨2 * j.val, by omega⟩) x).re))
      _ = -(2 * (2 : Q)⁻¹) * tau * ((lapOp hN L (fun j => u ⟨2 * j.val, by omega⟩) x).re - (lapOp h2N L u ⟨2 * x.val, by omega⟩).re) := by
        q_ac
      _ = -tau * (-((L / natToQ N) * (L / natToQ N) / 8) * (cayleyResolventOp h2N L tau (lapPow h2N L 2 g) ⟨2 * x.val, by omega⟩).re) := by
        rw [h2i, Q.neg_mul, Q.one_mul, hre']
      _ = 0 * (cayleyResolventOp h2N L tau (lapPow h2N L 2 g) ⟨2 * x.val, by omega⟩).im +
          tau * (L / natToQ N) * (L / natToQ N) / 8 * (cayleyResolventOp h2N L tau (lapPow h2N L 2 g) ⟨2 * x.val, by omega⟩).re := by
        q_ac

theorem cayley_spatial_one_step_bound {N : Nat} (hN : 0 < N) (L tau : Q) (hL : L ≠ 0)
    (g : VecN (2 * N)) :
    meanNormSq (vsubG (cayleyStep hN L tau (restrictEven g))
                      (restrictEven (cayleyStep (by omega : 0 < 2 * N) L tau g))) ≤
      (tau * tau) * powQ (L / natToQ N) 4 * meanNormSq (lapPow (by omega : 0 < 2 * N) L 2 g) / 32 := by
  have h2N : 0 < 2 * N := by omega
  rw [cayley_spatial_one_step_identity hN L tau hL g]
  let w0 := cayleyResolventOp h2N L tau (lapPow h2N L 2 g)
  let w1 := vscaleG ⟨0, tau * (L / natToQ N) * (L / natToQ N) / 8⟩ (restrictEven w0)
  have h1 := der15000_resolvent_contraction hN L tau w1
  dsimp [w1] at h1
  rw [meanNormSq_scaleG] at h1
  have h2 := der15000_restriction_norm_bound hN w0
  have h3 := der15000_resolvent_contraction h2N L tau (lapPow h2N L 2 g)
  have h23 := ConstructiveRationalHost.le_trans h2
    (q_mul_le_mul_of_nonneg_left (by decide : (0 : Q) ≤ 2) h3)
  have h4 := ConstructiveRationalHost.le_trans h1
    (q_mul_le_mul_of_nonneg_left (gnorm_nonnegative _) h23)
  have hEq : gnorm ⟨0, tau * (L / natToQ N) * (L / natToQ N) / 8⟩ *
      (2 * meanNormSq (lapPow h2N L 2 g)) =
      (tau * tau) * powQ (L / natToQ N) 4 * meanNormSq (lapPow h2N L 2 g) / 32 := by
    have h32 : (8 : Q)⁻¹ * (8 : Q)⁻¹ * 2 = (32 : Q)⁻¹ := by decide
    simp only [gnorm, powQ]
    calc (0 * 0 + tau * (L / natToQ N) * (L / natToQ N) / 8 * (tau * (L / natToQ N) * (L / natToQ N) / 8)) *
          (2 * meanNormSq (lapPow h2N L 2 g))
      _ = ((8 : Q)⁻¹ * (8 : Q)⁻¹ * 2) *
          (tau * tau * (L / natToQ N * (L / natToQ N) * (L / natToQ N) * (L / natToQ N)) * meanNormSq (lapPow h2N L 2 g)) := by
        q_expand; ac_rfl
      _ = tau * tau * (1 * (L / natToQ N) * (L / natToQ N) * (L / natToQ N) * (L / natToQ N)) * meanNormSq (lapPow h2N L 2 g) / 32 := by
        rw [h32]; q_expand; ac_rfl
  rw [hEq] at h4
  exact h4

/-- Intertwined telescoping `U_N^M R f - R U_{2N}^M f = sum_{j < M} U_N^{M-1-j} (U_N R - R U_{2N}) U_{2N}^j f`. -/
theorem spatial_iter_telescope {N : Nat} (hN : 0 < N) (L tau : Q) :
    ∀ (M : Nat) (f : VecN (2 * N)),
      vsubG (cayleyIter hN L tau M (restrictEven f))
            (restrictEven (cayleyIter (by omega : 0 < 2 * N) L tau M f)) =
        sumVec (fun j : Fin M =>
          cayleyIter hN L tau (M - 1 - j.val)
            (vsubG (cayleyStep hN L tau (restrictEven (cayleyIter (by omega : 0 < 2 * N) L tau j.val f)))
                   (restrictEven (cayleyStep (by omega : 0 < 2 * N) L tau
                     (cayleyIter (by omega : 0 < 2 * N) L tau j.val f)))))
  | 0, f => by
    funext k
    simp only [cayleyIter, vsubG, sumVec, gsub_self, sumFinG_empty]
  | M + 1, f => by
    have h2N : 0 < 2 * N := by omega
    have ih := spatial_iter_telescope hN L tau M f
    have hstep : vsubG (cayleyIter hN L tau (M + 1) (restrictEven f))
        (restrictEven (cayleyIter h2N L tau (M + 1) f)) =
        vaddG (cayleyStep hN L tau (vsubG (cayleyIter hN L tau M (restrictEven f))
                (restrictEven (cayleyIter h2N L tau M f))))
              (vsubG (cayleyStep hN L tau (restrictEven (cayleyIter h2N L tau M f)))
                (restrictEven (cayleyStep h2N L tau (cayleyIter h2N L tau M f)))) := by
      simp only [cayleyIter]
      have hcsSub : cayleyStep hN L tau (vsubG (cayleyIter hN L tau M (restrictEven f))
          (restrictEven (cayleyIter h2N L tau M f))) =
          vsubG (cayleyStep hN L tau (cayleyIter hN L tau M (restrictEven f)))
                (cayleyStep hN L tau (restrictEven (cayleyIter h2N L tau M f))) :=
        matVec_sub _ _ _
      rw [hcsSub]
      funext k; dsimp [vaddG, vsubG, gadd, gsub]; apply gaussian_ext <;> cring
    rw [hstep, ih]
    have hStepSum : ∀ (vs : Fin M → VecN N),
        cayleyStep hN L tau (sumVec vs) = sumVec (fun j => cayleyStep hN L tau (vs j)) := by
      intro vs
      have haux : ∀ (k : Nat) (hk : k ≤ M),
          cayleyStep hN L tau (fun x => sumFinAux gzero gadd (fun j => vs j x) k hk) =
            fun x => sumFinAux gzero gadd (fun j => cayleyStep hN L tau (vs j) x) k hk := by
        intro k hk
        induction k with
        | zero => exact matVec_zero _
        | succ k ihk =>
          have h1 : (fun x => sumFinAux gzero gadd (fun j => vs j x) (k + 1) hk) =
              vaddG (fun x => sumFinAux gzero gadd (fun j => vs j x) k (Nat.le_of_succ_le hk))
                    (vs ⟨k, hk⟩) := rfl
          rw [h1, cayleyStep, matVec_add, ← cayleyStep, ← cayleyStep, ihk (Nat.le_of_succ_le hk)]
          rfl
      exact haux M (Nat.le_refl M)
    rw [hStepSum]
    funext z
    change gadd (sumFinAux gzero gadd (fun j : Fin M => cayleyStep hN L tau
          (cayleyIter hN L tau (M - 1 - j.val)
            (vsubG (cayleyStep hN L tau (restrictEven (cayleyIter h2N L tau j.val f)))
                   (restrictEven (cayleyStep h2N L tau (cayleyIter h2N L tau j.val f))))) z)
        M (Nat.le_refl M))
      (vsubG (cayleyStep hN L tau (restrictEven (cayleyIter h2N L tau M f)))
             (restrictEven (cayleyStep h2N L tau (cayleyIter h2N L tau M f))) z) =
      gadd (sumFinAux gzero gadd (fun j : Fin (M + 1) => cayleyIter hN L tau (M + 1 - 1 - j.val)
            (vsubG (cayleyStep hN L tau (restrictEven (cayleyIter h2N L tau j.val f)))
                   (restrictEven (cayleyStep h2N L tau (cayleyIter h2N L tau j.val f)))) z)
        M (Nat.le_succ M))
      (cayleyIter hN L tau (M + 1 - 1 - M)
        (vsubG (cayleyStep hN L tau (restrictEven (cayleyIter h2N L tau M f)))
               (restrictEven (cayleyStep h2N L tau (cayleyIter h2N L tau M f)))) z)
    have hsub0 : M + 1 - 1 - M = 0 := by omega
    rw [hsub0]
    congr 1
    have haux : ∀ (k : Nat) (hk : k ≤ M),
        sumFinAux gzero gadd (fun j : Fin M => cayleyStep hN L tau
          (cayleyIter hN L tau (M - 1 - j.val)
            (vsubG (cayleyStep hN L tau (restrictEven (cayleyIter h2N L tau j.val f)))
                   (restrictEven (cayleyStep h2N L tau (cayleyIter h2N L tau j.val f))))) z) k hk =
        sumFinAux gzero gadd (fun j : Fin (M + 1) =>
          cayleyIter hN L tau (M + 1 - 1 - j.val)
            (vsubG (cayleyStep hN L tau (restrictEven (cayleyIter h2N L tau j.val f)))
                   (restrictEven (cayleyStep h2N L tau (cayleyIter h2N L tau j.val f)))) z)
          k (Nat.le_succ_of_le hk) := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ihk =>
        simp only [sumFinAux]
        rw [ihk (Nat.le_of_succ_le hk)]
        have heq : M + 1 - 1 - k = (M - 1 - k) + 1 := by omega
        rw [heq]
        rfl
    exact haux M (Nat.le_refl M)

/-- `DER-15000` (5c): Spatial-doubling rational bound
`E_N(U_{N,M}^M R f - R U_{2N,M}^M f) <= T^2 L^4 B_2 / (32 N^4)` at equal `M`. -/
theorem der15000_spatial_doubling_bound {N M : Nat} (hN : 4 ≤ N) (hM : 1 ≤ M)
    (L T B2 : Q) (hL : 0 < L) (_hT : 0 ≤ T) (f : VecN (2 * N))
    (hB2 : meanNormSq (lapPow (by omega : 0 < 2 * N) L 2 f) ≤ B2) :
    meanNormSq (vsubG
      (cayleyIter (by omega : 0 < N) L (T / natToQ M) M (restrictEven f))
      (restrictEven (cayleyIter (by omega : 0 < 2 * N) L (T / natToQ M) M f))) ≤
      (T * T) * powQ L 4 * B2 / (32 * powQ (natToQ N) 4) := by
  have hNpos : 0 < N := by omega
  have h2N : 0 < 2 * N := by omega
  have hMpos : 0 < M := by omega
  have hMne : natToQ M ≠ 0 := natToQ_ne_zero hMpos
  have hNne : natToQ N ≠ 0 := natToQ_ne_zero hNpos
  let tau := T / natToQ M
  rw [spatial_iter_telescope hNpos L tau M f]
  have hCS := meanNormSq_sumVec_le hNpos (fun j : Fin M =>
    cayleyIter hNpos L tau (M - 1 - j.val)
      (vsubG (cayleyStep hNpos L tau (restrictEven (cayleyIter h2N L tau j.val f)))
             (restrictEven (cayleyStep h2N L tau (cayleyIter h2N L tau j.val f)))))
  have hTerm : ∀ j : Fin M,
      meanNormSq (cayleyIter hNpos L tau (M - 1 - j.val)
        (vsubG (cayleyStep hNpos L tau (restrictEven (cayleyIter h2N L tau j.val f)))
               (restrictEven (cayleyStep h2N L tau (cayleyIter h2N L tau j.val f))))) ≤
      (tau * tau) * powQ (L / natToQ N) 4 * B2 / 32 := by
    intro j
    rw [cayleyIter_norm_preserving]
    have h1 := cayley_spatial_one_step_bound hNpos L tau (Q.ne_of_gt hL) (cayleyIter h2N L tau j.val f)
    have hcomm : lapPow h2N L 2 (cayleyIter h2N L tau j.val f) =
        cayleyIter h2N L tau j.val (lapPow h2N L 2 f) := by
      simp only [lapPow, lapOp_comm_cayleyIter]
    rw [hcomm, cayleyIter_norm_preserving] at h1
    have hnn : 0 ≤ (tau * tau) * powQ (L / natToQ N) 4 :=
      Q.mul_nonneg (rat_square_nonnegative tau)
        (powQ_nonneg (q_div_nonneg (q_le_of_lt hL) (natToQ_pos hNpos)) 4)
    exact ConstructiveRationalHost.le_trans h1
      (q_div_le_div_of_pos_right (by decide : (0 : Q) < 32)
        (q_mul_le_mul_of_nonneg_left hnn hB2))
  have hSum : natToQ M * sumFinQ (fun j : Fin M =>
      meanNormSq (cayleyIter hNpos L tau (M - 1 - j.val)
        (vsubG (cayleyStep hNpos L tau (restrictEven (cayleyIter h2N L tau j.val f)))
               (restrictEven (cayleyStep h2N L tau (cayleyIter h2N L tau j.val f)))))) ≤
      natToQ M * (natToQ M * ((tau * tau) * powQ (L / natToQ N) 4 * B2 / 32)) := by
    apply q_mul_le_mul_of_nonneg_left (natToQ_nonneg M)
    rw [← sumFinQ_const]
    exact sumFinQ_le_sumFinQ _ _ hTerm
  have hEq : natToQ M * (natToQ M * ((tau * tau) * powQ (L / natToQ N) 4 * B2 / 32)) =
      (T * T) * powQ L 4 * B2 / (32 * powQ (natToQ N) 4) := by
    have hMi : natToQ M * (natToQ M)⁻¹ = 1 := Q.mul_inv_cancel _ hMne
    dsimp [tau]; simp only [powQ]
    calc natToQ M * (natToQ M * ((T / natToQ M * (T / natToQ M)) * (1 * (L / natToQ N) * (L / natToQ N) * (L / natToQ N) * (L / natToQ N)) * B2 / 32))
      _ = (natToQ M * (natToQ M)⁻¹) * (natToQ M * (natToQ M)⁻¹) *
          (T * T * (1 * L * L * L * L) * B2 / (32 * (1 * natToQ N * natToQ N * natToQ N * natToQ N))) := by
        q_expand; ac_rfl
      _ = T * T * (1 * L * L * L * L) * B2 / (32 * (1 * natToQ N * natToQ N * natToQ N * natToQ N)) := by
        rw [hMi, Q.one_mul, Q.one_mul]
  rw [hEq] at hSum
  exact ConstructiveRationalHost.le_trans hCS hSum

/-! ### `DER-15000` (6): 1-Mode Cayley Rational Substep and Taylor Enclosure -/

/-- Exact 1-mode Cayley multiplier `c(a) = (1 - i a / 2) / (1 + i a / 2) = (2 - i a) / (2 + i a)`. -/
def cayley1 (a : Q) : GaussianRat := gmul ⟨2, -a⟩ (ginv ⟨2, a⟩)

theorem cayley1_denom_ne_zero (a : Q) : (⟨2, a⟩ : GaussianRat) ≠ gzero := by
  intro h
  have hre := congrArg GaussianRat.re h
  exact (by decide : (2 : Q) ≠ 0) hre

theorem cayley1_norm_one (a : Q) : gnorm (cayley1 a) = 1 := by
  rw [cayley1, gnorm_mul, gnorm_ginv (cayley1_denom_ne_zero a)]
  have hn : gnorm ⟨2, a⟩ ≠ 0 := Q.ne_of_gt (gnorm_pos_of_ne_zero (cayley1_denom_ne_zero a))
  have hnorm : gnorm ⟨2, -a⟩ = gnorm ⟨2, a⟩ := by simp only [gnorm]; cring
  rw [hnorm, Q.mul_inv_cancel _ hn]

/-- `DER-15000` (6a): 1-mode rational substep inequality
`16 * gnorm (c(a) * c(b) - c(a + b)) <= (a * b * (a + b))^2`. -/
theorem der15000_one_mode_cayley_substep (a b : Q) :
    16 * gnorm (gsub (gmul (cayley1 a) (cayley1 b)) (cayley1 (a + b))) ≤
      (a * b * (a + b)) * (a * b * (a + b)) := by
  let da : GaussianRat := ⟨2, a⟩
  let db : GaussianRat := ⟨2, b⟩
  let dab : GaussianRat := ⟨2, a + b⟩
  have hda : da ≠ gzero := cayley1_denom_ne_zero a
  have hdb : db ≠ gzero := cayley1_denom_ne_zero b
  have hdab : dab ≠ gzero := cayley1_denom_ne_zero (a + b)
  have hprod : gmul (gmul (gmul da db) dab) (gsub (gmul (cayley1 a) (cayley1 b)) (cayley1 (a + b))) =
      ⟨0, -(2 * a * b * (a + b))⟩ := by
    haveI : Std.Associative gmul := ⟨gmul_assoc⟩
    haveI : Std.Commutative gmul := ⟨gmul_comm⟩
    have h1 : gmul (gmul da db) (gmul (cayley1 a) (cayley1 b)) = gmul ⟨2, -a⟩ ⟨2, -b⟩ := by
      dsimp [cayley1, da, db]
      calc gmul (gmul ⟨2, a⟩ ⟨2, b⟩) (gmul (gmul ⟨2, -a⟩ (ginv ⟨2, a⟩)) (gmul ⟨2, -b⟩ (ginv ⟨2, b⟩)))
        _ = gmul (gmul (gmul ⟨2, a⟩ (ginv ⟨2, a⟩)) ⟨2, -a⟩)
                 (gmul (gmul ⟨2, b⟩ (ginv ⟨2, b⟩)) ⟨2, -b⟩) := by ac_rfl
        _ = gmul ⟨2, -a⟩ ⟨2, -b⟩ := by
          rw [gmul_ginv_cancel hda, gmul_ginv_cancel hdb, gone_mul, gone_mul]
    have h2 : gmul dab (cayley1 (a + b)) = ⟨2, -(a + b)⟩ := by
      dsimp [cayley1, dab]
      rw [← gmul_assoc, gmul_comm ⟨2, a + b⟩ ⟨2, -(a + b)⟩, gmul_assoc,
        gmul_ginv_cancel hdab, gmul_one]
    rw [gmul_sub]
    have hL : gmul (gmul (gmul da db) dab) (gmul (cayley1 a) (cayley1 b)) =
        gmul dab (gmul ⟨2, -a⟩ ⟨2, -b⟩) := by
      rw [← h1]; ac_rfl
    have hR : gmul (gmul (gmul da db) dab) (cayley1 (a + b)) =
        gmul (gmul da db) ⟨2, -(a + b)⟩ := by
      rw [gmul_assoc, h2]
    rw [hL, hR]
    simp only [da, db, dab, gmul, gsub]
    apply gaussian_ext
    · have hAB : 2 * (2 * 2 - -a * -b) - (a + b) * (2 * -b + -a * 2) =
          (2 * 2 - a * b) * 2 - (2 * b + a * 2) * -(a + b) := by
        q_expand; ac_rfl
      rw [hAB, Q.sub_self]
    · have hA : 2 * (2 * -b + -a * 2) + (a + b) * (2 * 2 - -a * -b) = -(a * b * (a + b)) := by
        apply q_eq_of_add_right (2 * 2 * a + 2 * 2 * b)
        calc 2 * (2 * -b + -a * 2) + (a + b) * (2 * 2 - -a * -b) + (2 * 2 * a + 2 * 2 * b)
          _ = (-(2 * 2 * a) + 2 * 2 * a) + (-(2 * 2 * b) + 2 * 2 * b) + (-(a * b * (a + b)) + (2 * 2 * a + 2 * 2 * b)) := by
            q_expand; ac_rfl
          _ = -(a * b * (a + b)) + (2 * 2 * a + 2 * 2 * b) := by
            rw [Q.neg_add_cancel, Q.neg_add_cancel, Q.zero_add, Q.zero_add]
      have hB : (2 * 2 - a * b) * -(a + b) + (2 * b + a * 2) * 2 = a * b * (a + b) := by
        apply q_eq_of_add_right (2 * 2 * a + 2 * 2 * b)
        calc (2 * 2 - a * b) * -(a + b) + (2 * b + a * 2) * 2 + (2 * 2 * a + 2 * 2 * b)
          _ = (-(2 * 2 * a) + 2 * 2 * a) + (-(2 * 2 * b) + 2 * 2 * b) + (a * b * (a + b) + (2 * 2 * a + 2 * 2 * b)) := by
            q_expand; ac_rfl
          _ = a * b * (a + b) + (2 * 2 * a + 2 * 2 * b) := by
            rw [Q.neg_add_cancel, Q.neg_add_cancel, Q.zero_add, Q.zero_add]
      rw [hA, hB]; cring
  have hnormEq : (gnorm da * gnorm db * gnorm dab) *
      gnorm (gsub (gmul (cayley1 a) (cayley1 b)) (cayley1 (a + b))) =
      4 * ((a * b * (a + b)) * (a * b * (a + b))) := by
    have hn := congrArg gnorm hprod
    rw [gnorm_mul, gnorm_mul, gnorm_mul] at hn
    rw [hn]
    have h4 : (2 : Q) * 2 = 4 := by decide
    simp only [gnorm]; rw [← h4]; q_expand; ac_rfl
  have hge4 : ∀ x : Q, (4 : Q) ≤ gnorm ⟨2, x⟩ := by
    intro x
    simp only [gnorm]
    have hsq := rat_square_nonnegative x
    have h1 := q_add_le_add (ConstructiveRationalHost.le_refl (4 : Q)) hsq
    have h22 : (2 : Q) * 2 = 4 := by decide
    rw [h22]; rw [Q.add_zero] at h1; exact h1
  have hden64 : (64 : Q) ≤ gnorm da * gnorm db * gnorm dab := by
    have ha4 := hge4 a
    have hb4 := hge4 b
    have hab4 := hge4 (a + b)
    have h16 : (16 : Q) ≤ gnorm da * gnorm db := by
      have h0 : (4 : Q) * 4 = 16 := by decide
      rw [← h0]
      exact ConstructiveRationalHost.le_trans
        (q_mul_le_mul_of_nonneg_left (by decide : (0 : Q) ≤ 4) hb4)
        (q_mul_le_mul_of_nonneg_right (gnorm_nonnegative db) ha4)
    have h0 : (16 : Q) * 4 = 64 := by decide
    rw [← h0]
    exact ConstructiveRationalHost.le_trans
      (q_mul_le_mul_of_nonneg_left (by decide : (0 : Q) ≤ 16) hab4)
      (q_mul_le_mul_of_nonneg_right (gnorm_nonnegative dab) h16)
  have h64le : 64 * gnorm (gsub (gmul (cayley1 a) (cayley1 b)) (cayley1 (a + b))) ≤
      4 * ((a * b * (a + b)) * (a * b * (a + b))) := by
    rw [← hnormEq]
    exact q_mul_le_mul_of_nonneg_right (gnorm_nonnegative _) hden64
  apply Q.le_of_mul_le_mul_left (a := 4) _ (by decide : (0 : Q) < 4)
  have h416 : (4 : Q) * 16 = 64 := by decide
  rw [← Q.mul_assoc, h416]
  exact h64le

/-- `DER-15000` (6b): 1-mode rational Taylor enclosure `16 * |c(a) - (1 - i a - a^2/2)|^2 <= a^6`. -/
theorem der15000_one_mode_taylor_enclosure (a : Q) :
    16 * gnorm (gsub (cayley1 a) ⟨1 - a * a / 2, -a⟩) ≤ powQ a 6 := by
  let da : GaussianRat := ⟨2, a⟩
  have hda : da ≠ gzero := cayley1_denom_ne_zero a
  have hprod : gmul da (gsub (cayley1 a) ⟨1 - a * a / 2, -a⟩) = ⟨0, a * a * a / 2⟩ := by
    rw [gmul_sub]
    have h1 : gmul da (cayley1 a) = ⟨2, -a⟩ := by
      dsimp [da, cayley1]
      rw [← gmul_assoc, gmul_comm ⟨2, a⟩ ⟨2, -a⟩, gmul_assoc, gmul_ginv_cancel hda, gmul_one]
    rw [h1]
    simp only [da, gmul, gsub]
    have h2i : (2 : Q) * (2 : Q)⁻¹ = 1 := by decide
    apply gaussian_ext
    · have hL : 2 * (1 - a * a / 2) - a * -a = 2 := by
        calc 2 * (1 - a * a / 2) - a * -a
          _ = 2 + (-(2 * (2 : Q)⁻¹ * (a * a)) + a * a) := by q_expand; ac_rfl
          _ = 2 := by rw [h2i, Q.one_mul, Q.neg_add_cancel, Q.add_zero]
      rw [hL, Q.sub_self]
    · calc -a - (2 * -a + a * (1 - a * a / 2))
        _ = (-(a + a) + 2 * a) + a * a * a / 2 := by q_expand; ac_rfl
        _ = a * a * a / 2 := by rw [Q.two_mul, Q.neg_add_cancel, Q.zero_add]
  have hnormEq : gnorm da * gnorm (gsub (cayley1 a) ⟨1 - a * a / 2, -a⟩) = powQ a 6 / 4 := by
    have hn := congrArg gnorm hprod
    rw [gnorm_mul] at hn
    rw [hn]
    have h4 : (2 : Q)⁻¹ * (2 : Q)⁻¹ = (4 : Q)⁻¹ := by decide
    simp only [gnorm, powQ]
    calc 0 * 0 + a * a * a / 2 * (a * a * a / 2)
      _ = ((2 : Q)⁻¹ * (2 : Q)⁻¹) * (a * a * a * a * a * a) := by q_expand; ac_rfl
      _ = 1 * a * a * a * a * a * a / 4 := by rw [h4]; q_expand; ac_rfl
  have hge4 : (4 : Q) ≤ gnorm da := by
    simp only [da, gnorm]
    have h1 := q_add_le_add (ConstructiveRationalHost.le_refl (4 : Q)) (rat_square_nonnegative a)
    have h22 : (2 : Q) * 2 = 4 := by decide
    rw [h22]; rw [Q.add_zero] at h1; exact h1
  have hle : 4 * gnorm (gsub (cayley1 a) ⟨1 - a * a / 2, -a⟩) ≤ powQ a 6 / 4 := by
    rw [← hnormEq]
    exact q_mul_le_mul_of_nonneg_right (gnorm_nonnegative _) hge4
  have h4 := q_mul_le_mul_of_nonneg_left (by decide : (0 : Q) ≤ 4) hle
  have h16 : (4 : Q) * 4 = 16 := by decide
  rw [← Q.mul_assoc, h16, Q.mul_div_cancel (by decide : (4 : Q) ≠ 0)] at h4
  exact h4

/-! ## Section 3: `DER-15001` — Normalized Dense Modular Step vs Cayley Scaling -/

/-! ### `DER-15001` (1): Degenerate `N = 4, a = 1, z = i` Kernel -/

/-- Exact powers `i^n` over `GaussianRat` reduced modulo `4`. -/
def gpow4 (n : Nat) : GaussianRat :=
  match n % 4 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-1, 0⟩
  | _ => ⟨0, -1⟩

/-- Unnormalized dense quadratic-phase kernel at `N = 4, a = 1, z = i`:
`(K f)(x) = sum_{y < 4} i^{(x + 4 - y)^2 mod 4} f(y)`. -/
def denseK4 (f : VecN 4) : VecN 4 :=
  fun x => sumFinG (fun y : Fin 4 =>
    gmul (gpow4 ((x.val + 4 - y.val) * (x.val + 4 - y.val))) (f y))

def chi4 (k : Fin 4) : VecN 4 := fun x => gpow4 (k.val * x.val)

def delta4_0 : VecN 4 := fun x => if x.val = 0 then gone else gzero

theorem denseK4_zero : denseK4 (vzeroG (N := 4)) = vzeroG (N := 4) := by
  funext x
  dsimp [denseK4, vzeroG]
  rw [sumFinG_congr _ (fun _ => gzero) (fun y => gmul_zero _)]
  exact sumFinG_zero

theorem iterOp_denseK4_zero (m : Nat) : iterOp denseK4 m (vzeroG (N := 4)) = vzeroG (N := 4) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [iterOp]
    rw [ih, denseK4_zero]

/-- `DER-15001` (1a): Column `0` of `K` at `N = 4, a = 1, z = i` is `(1, i, 1, i)`. -/
theorem der15001_n4_column0 :
    denseK4 delta4_0 ⟨0, by decide⟩ = ⟨1, 0⟩ ∧
    denseK4 delta4_0 ⟨1, by decide⟩ = ⟨0, 1⟩ ∧
    denseK4 delta4_0 ⟨2, by decide⟩ = ⟨1, 0⟩ ∧
    denseK4 delta4_0 ⟨3, by decide⟩ = ⟨0, 1⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [denseK4, delta4_0, sumFinG, sumFin, sumFinAux, gpow4, gmul, gadd, gone, gzero];
     apply gaussian_ext <;> decide)

/-- `DER-15001` (1b): At `N = 4, a = 1, z = i`, `K` kills both odd modes (`k = 1, 3`)
and scales `chi_0` by `2 + 2i` and `chi_2` by `2 - 2i`. -/
theorem der15001_n4_modes :
    denseK4 (chi4 ⟨1, by decide⟩) = vzeroG (N := 4) ∧
    denseK4 (chi4 ⟨3, by decide⟩) = vzeroG (N := 4) ∧
    denseK4 (chi4 ⟨0, by decide⟩) = vscaleG ⟨2, 2⟩ (chi4 ⟨0, by decide⟩) ∧
    denseK4 (chi4 ⟨2, by decide⟩) = vscaleG ⟨2, -2⟩ (chi4 ⟨2, by decide⟩) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (funext x; rcases x with ⟨x, hx⟩;
     match x, hx with
     | 0, _ | 1, _ | 2, _ | 3, _ =>
       simp only [denseK4, chi4, vzeroG, vscaleG, sumFinG, sumFin, sumFinAux, gpow4, gmul, gadd, gzero]
       apply gaussian_ext <;> decide)

/-- `DER-15001` (1c): `K` at `N = 4` is not norm-preserving (`E_4(K chi_1) = 0 ≠ 1 = E_4(chi_1)`). -/
theorem der15001_n4_non_unitary :
    meanNormSq (denseK4 (chi4 ⟨1, by decide⟩)) = 0 ∧
    meanNormSq (chi4 ⟨1, by decide⟩) = 1 ∧
    meanNormSq (denseK4 (chi4 ⟨1, by decide⟩)) ≠ meanNormSq (chi4 ⟨1, by decide⟩) := by
  have h1 : meanNormSq (denseK4 (chi4 ⟨1, by decide⟩)) = 0 := by
    rw [der15001_n4_modes.1]
    simp only [meanNormSq, countNormSq, vzeroG, gnorm, sumFinQ, sumFin, sumFinAux, natToQ]
    decide
  have h2 : meanNormSq (chi4 ⟨1, by decide⟩) = 1 := by
    simp only [meanNormSq, countNormSq, chi4, gpow4, gnorm, sumFinQ, sumFin, sumFinAux, natToQ]
    decide
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  decide

/-- `DER-15001` (1d): No positive power of `K` at `N = 4` is a nonzero scalar multiple of `I`. -/
theorem der15001_n4_no_scalar_positive_power (m : Nat) (hm : 0 < m) :
    ¬ (∃ c : GaussianRat, c ≠ gzero ∧ ∀ f : VecN 4, iterOp denseK4 m f = vscaleG c f) := by
  intro ⟨c, hc, hsc⟩
  cases m with
  | zero => exact Nat.lt_irrefl 0 hm
  | succ k =>
    have hiter : iterOp denseK4 (k + 1) (chi4 ⟨1, by decide⟩) = vzeroG (N := 4) := by
      have hshift : ∀ n (v : VecN 4), iterOp denseK4 (n + 1) v = iterOp denseK4 n (denseK4 v) := by
        intro n v
        induction n with
        | zero => rfl
        | succ n ih =>
          change denseK4 (iterOp denseK4 (n + 1) v) = denseK4 (iterOp denseK4 n (denseK4 v))
          rw [ih]
      rw [hshift k (chi4 ⟨1, by decide⟩), der15001_n4_modes.1, iterOp_denseK4_zero]
    have heq := hsc (chi4 ⟨1, by decide⟩)
    rw [hiter] at heq
    have h0 := congrFun heq ⟨0, by decide⟩
    simp only [vzeroG, vscaleG, chi4, gpow4] at h0
    have hmul : gmul c ⟨1, 0⟩ = c := gmul_one c
    rw [hmul] at h0
    exact hc h0.symm

/-! ### `DER-15001` (2): Constructive Modular Arithmetic & Exact Cyclotomic Quotient `Q[w] / Phi_{4p}(w)` -/

/-- Constructive odd-prime predicate for `p >= 5`. -/
structure IsOddPrime (p : Nat) : Prop where
  ge5 : 5 ≤ p
  odd : p % 2 = 1
  prime : ∀ d : Nat, 2 ≤ d → d < p → p % d ≠ 0

theorem IsOddPrime.ge1 {p : Nat} (hp : IsOddPrime p) : 1 ≤ p :=
  Nat.le_trans (by decide : 1 ≤ 5) hp.ge5

theorem IsOddPrime.pos {p : Nat} (hp : IsOddPrime p) : 0 < p :=
  Nat.lt_of_lt_of_le (by decide : 0 < 5) hp.ge5

/-- Constructive extended Euclidean algorithm returning Bézout coefficients `(u, v)` with
`a * u + b * v = Nat.gcd a b`. -/
def extGcd : Nat → Nat → Int × Int
  | _, 0 => (1, 0)
  | a, b + 1 =>
    let r := extGcd (b + 1) (a % (b + 1))
    (r.2, r.1 - Int.ofNat (a / (b + 1)) * r.2)
termination_by _ b => b
decreasing_by exact Nat.mod_lt a (Nat.succ_pos b)

theorem extGcd_spec (a b : Nat) :
    (a : Int) * (extGcd a b).1 + (b : Int) * (extGcd a b).2 = (Nat.gcd a b : Int) := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    cases b with
    | zero =>
      simp only [extGcd, Nat.gcd_zero_right]
      omega
    | succ b =>
      unfold extGcd
      have hlt : a % (b + 1) < b + 1 := Nat.mod_lt a (Nat.succ_pos b)
      have hrec := ih (a % (b + 1)) hlt (b + 1)
      have hgcd : Nat.gcd a (b + 1) = Nat.gcd (b + 1) (a % (b + 1)) := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      rw [hgcd, ← hrec]
      have hnat : (b + 1) * (a / (b + 1)) + a % (b + 1) = a := Nat.div_add_mod a (b + 1)
      have hdiv : (a : Int) = ((b + 1 : Nat) : Int) * ((a / (b + 1) : Nat) : Int) + ((a % (b + 1) : Nat) : Int) := by
        have hc := congrArg (fun n : Nat => (n : Int)) hnat.symm
        simpa only [Int.natCast_add, Int.natCast_mul] using hc
      dsimp only
      change (a : Int) * (extGcd (b + 1) (a % (b + 1))).2 +
             ((b + 1 : Nat) : Int) * ((extGcd (b + 1) (a % (b + 1))).1 -
               ((a / (b + 1) : Nat) : Int) * (extGcd (b + 1) (a % (b + 1))).2) =
             ((b + 1 : Nat) : Int) * (extGcd (b + 1) (a % (b + 1))).1 +
             ((a % (b + 1) : Nat) : Int) * (extGcd (b + 1) (a % (b + 1))).2
      rw [hdiv]
      cring

/-- Constructive modular inverse in `0 .. p - 1`. -/
def modInv (p a : Nat) : Nat :=
  if p = 0 then 0
  else (((extGcd a p).1 % (p : Int) + (p : Int)) % (p : Int)).toNat

theorem nat_gcd_eq_one_of_isOddPrime {p a : Nat} (hp : IsOddPrime p) (ha : a % p ≠ 0) :
    Nat.gcd a p = 1 := by
  have hpPos : 0 < p := hp.pos
  have hgPos : 0 < Nat.gcd a p := Nat.gcd_pos_of_pos_right a hpPos
  have hgp : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
  have hga : Nat.gcd a p ∣ a := Nat.gcd_dvd_left a p
  have hle : Nat.gcd a p ≤ p := Nat.le_of_dvd hpPos hgp
  by_cases h1 : Nat.gcd a p = 1
  · exact h1
  · by_cases hpEq : Nat.gcd a p = p
    · rw [hpEq] at hga
      have hmod : a % p = 0 := Nat.mod_eq_zero_of_dvd hga
      exact False.elim (ha hmod)
    · have h2 : 2 ≤ Nat.gcd a p := by omega
      have hlt : Nat.gcd a p < p := by omega
      have hmod : p % Nat.gcd a p = 0 := Nat.mod_eq_zero_of_dvd hgp
      exact False.elim (hp.prime (Nat.gcd a p) h2 hlt hmod)

theorem modInv_lt {p a : Nat} (hp : 0 < p) : modInv p a < p := by
  unfold modInv
  rw [if_neg (by omega : p ≠ 0)]
  have hpI : (0 : Int) < (p : Int) := Int.natCast_pos.mpr hp
  let r : Int := ((extGcd a p).1 % (p : Int) + (p : Int)) % (p : Int)
  have hnonneg : 0 ≤ r := Int.emod_nonneg _ (Int.ne_of_gt hpI)
  have hlt : r < (p : Int) := Int.emod_lt_of_pos _ hpI
  have hto : (r.toNat : Int) = r := Int.toNat_of_nonneg hnonneg
  change r.toNat < p
  omega

theorem modInv_spec {p a : Nat} (hp : IsOddPrime p) (ha : a % p ≠ 0) :
    (a * modInv p a) % p = 1 := by
  have hpPos : 0 < p := hp.pos
  have hp5 : 5 ≤ p := hp.ge5
  have hpNe : p ≠ 0 := by omega
  have hbez := extGcd_spec a p
  rw [nat_gcd_eq_one_of_isOddPrime hp ha] at hbez
  let u := (extGcd a p).1
  let v := (extGcd a p).2
  let r : Int := (u % (p : Int) + (p : Int)) % (p : Int)
  have hpI : (0 : Int) < (p : Int) := Int.natCast_pos.mpr hpPos
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (Int.ne_of_gt hpI)
  have hinvEq : (modInv p a : Int) = r := by
    unfold modInv
    rw [if_neg hpNe]
    exact Int.toNat_of_nonneg hr0
  have hmod1 : ((a : Int) * u) % (p : Int) = 1 % (p : Int) := by
    have h1 : (a : Int) * u = 1 + (p : Int) * (-v) := by
      have hb : (a : Int) * u + (p : Int) * v = 1 := hbez
      cring
    rw [h1, Int.add_mul_emod_self_left]
  have hmodr : r % (p : Int) = u % (p : Int) := by
    dsimp [r]
    rw [Int.emod_emod, Int.add_emod_right, Int.emod_emod]
  have hprodMod : ((a : Int) * (modInv p a : Int)) % (p : Int) = 1 := by
    rw [hinvEq, Int.mul_emod, hmodr, ← Int.mul_emod, hmod1]
    have hp2 : (1 : Int) < (p : Int) := by omega
    exact Int.emod_eq_of_lt (by omega) hp2
  have hnat : (((a * modInv p a) % p : Nat) : Int) = 1 := by
    rw [Int.natCast_emod, Int.natCast_mul, hprodMod]
  omega

theorem mul_mod_ne_zero_of_isOddPrime {p a b : Nat} (hp : IsOddPrime p)
    (ha : a % p ≠ 0) (hb : b % p ≠ 0) : (a * b) % p ≠ 0 := by
  intro hzero
  have hinv := modInv_spec hp ha
  have h1 : ((modInv p a * (a * b)) % p) = (b % p) := by
    have hassoc : modInv p a * (a * b) = (a * modInv p a) * b := by cring
    rw [hassoc, Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod]
  have h2 : (modInv p a * (a * b)) % p = 0 := by
    rw [Nat.mul_mod, hzero, Nat.mul_zero, Nat.zero_mod]
  rw [h2] at h1
  exact hb h1.symm

/-! #### Exact Polynomial Ring `QPoly` and Quotient `Cyclo4p p := Q[w] / Phi_{4p}(w)` -/

abbrev QPoly := List Q

def pcoeff : QPoly → Nat → Q
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: t, n + 1 => pcoeff t n

def padd : QPoly → QPoly → QPoly
  | [], g => g
  | f, [] => f
  | a :: f, b :: g => (a + b) :: padd f g

def pneg (f : QPoly) : QPoly := f.map (- ·)

def pscale (c : Q) (f : QPoly) : QPoly := f.map (c * ·)

def pmul : QPoly → QPoly → QPoly
  | [], _ => []
  | a :: f, g => padd (pscale a g) (0 :: pmul f g)

theorem pcoeff_nil (n : Nat) : pcoeff [] n = 0 := rfl

theorem pcoeff_padd (f g : QPoly) (n : Nat) :
    pcoeff (padd f g) n = pcoeff f n + pcoeff g n := by
  induction f generalizing g n with
  | nil =>
    simp only [padd, pcoeff, Q.zero_add]
  | cons a f ih =>
    cases g with
    | nil => simp only [padd, pcoeff, Q.add_zero]
    | cons b g =>
      cases n with
      | zero => rfl
      | succ n => exact ih g n

theorem pcoeff_pneg (f : QPoly) (n : Nat) :
    pcoeff (pneg f) n = -pcoeff f n := by
  induction f generalizing n with
  | nil => simp only [pneg, List.map, pcoeff, Q.neg_zero]
  | cons a f ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n

theorem pcoeff_pscale (c : Q) (f : QPoly) (n : Nat) :
    pcoeff (pscale c f) n = c * pcoeff f n := by
  induction f generalizing n with
  | nil => simp only [pscale, List.map, pcoeff, Q.mul_zero]
  | cons a f ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n

theorem sumFinAux_embed {α : Type} (z : α) (add : α → α → α) {N : Nat}
    (f : Fin (N + 1) → α) : ∀ (k : Nat) (hk : k ≤ N),
    sumFinAux z add f k (Nat.le_trans hk (Nat.le_succ N)) =
    sumFinAux z add (fun i : Fin N => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) k hk
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [sumFinAux]
    rw [sumFinAux_embed z add f k (Nat.le_of_succ_le hk)]

theorem sumFin_succ {α : Type} (z : α) (add : α → α → α) {N : Nat} (f : Fin (N + 1) → α) :
    sumFin z add f = add (sumFin z add (fun i : Fin N => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                         (f ⟨N, Nat.lt_succ_self N⟩) := by
  simp only [sumFin, sumFinAux]
  rw [sumFinAux_embed z add f N (Nat.le_refl N)]

theorem sumFinQ_succ {N : Nat} (f : Fin (N + 1) → Q) :
    sumFinQ f = sumFinQ (fun i : Fin N => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨N, Nat.lt_succ_self N⟩ :=
  sumFin_succ (0 : Q) (· + ·) f

theorem sumFinQ_succ_zero {N : Nat} (f : Fin (N + 1) → Q) :
    sumFinQ f = f ⟨0, Nat.succ_pos N⟩ + sumFinQ (fun i : Fin N => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
  have haux : ∀ (k : Nat) (hk : k ≤ N),
      sumFinAux (0 : Q) (· + ·) f (k + 1) (Nat.succ_le_succ hk) =
        f ⟨0, Nat.succ_pos N⟩ +
          sumFinAux (0 : Q) (· + ·) (fun i : Fin N => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) k hk := by
    intro k hk
    induction k with
    | zero =>
      simp only [sumFinAux, Q.zero_add, Q.add_zero]
    | succ k ih =>
      change sumFinAux (0 : Q) (· + ·) f (k + 1) (Nat.le_of_succ_le (Nat.succ_le_succ hk)) + f ⟨k + 1, Nat.succ_lt_succ hk⟩ =
        f ⟨0, Nat.succ_pos N⟩ +
          (sumFinAux (0 : Q) (· + ·) (fun i : Fin N => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) k (Nat.le_of_succ_le hk) +
            f ⟨k + 1, Nat.succ_lt_succ hk⟩)
      rw [ih (Nat.le_of_succ_le hk), Q.add_assoc]
  exact haux N (Nat.le_refl N)

theorem pcoeff_pmul (f g : QPoly) (n : Nat) :
    pcoeff (pmul f g) n =
      sumFinQ (fun k : Fin (n + 1) => pcoeff f k.val * pcoeff g (n - k.val)) := by
  induction f generalizing n with
  | nil =>
    simp only [pmul, pcoeff]
    rw [sumFinQ_congr _ (fun _ => (0 : Q)) (fun k => Q.zero_mul _), sumFinQ_zero]
  | cons a f ih =>
    simp only [pmul, pcoeff_padd, pcoeff_pscale]
    cases n with
    | zero =>
      simp only [pcoeff, sumFinQ, sumFin, sumFinAux, Q.zero_add, Q.add_zero, Nat.sub_zero]
    | succ n =>
      rw [sumFinQ_succ_zero]
      dsimp only [pcoeff]
      rw [Nat.sub_zero, ih n]
      congr 1
      apply sumFinQ_congr; intro k
      have hsub : n + 1 - (k.val + 1) = n - k.val := by omega
      rw [hsub]

theorem pcoeff_pmul_comm (f g : QPoly) (n : Nat) :
    pcoeff (pmul f g) n = pcoeff (pmul g f) n := by
  rw [pcoeff_pmul, pcoeff_pmul]
  let rev : Fin (n + 1) → Fin (n + 1) := fun k => ⟨n - k.val, by omega⟩
  have hrev : ∀ k : Fin (n + 1), rev (rev k) = k := by
    intro k; apply Fin.ext; dsimp [rev]; omega
  rw [← sumFinQ_bij rev rev hrev hrev]
  apply sumFinQ_congr; intro k
  dsimp [rev]
  have hsub : n - (n - k.val) = k.val := by omega
  rw [hsub, Q.mul_comm]

theorem sumFinQ_triangle_swap (n : Nat) (F : Nat → Nat → Q) :
    sumFinQ (fun k : Fin (n + 1) => sumFinQ (fun j : Fin (k.val + 1) => F j.val (k.val - j.val))) =
    sumFinQ (fun j : Fin (n + 1) => sumFinQ (fun r : Fin (n - j.val + 1) => F j.val r.val)) := by
  induction n with
  | zero =>
    simp only [sumFinQ, sumFin, sumFinAux, Nat.sub_zero, Q.zero_add]
  | succ n ih =>
    have hL : sumFinQ (fun k : Fin (n + 2) => sumFinQ (fun j : Fin (k.val + 1) => F j.val (k.val - j.val))) =
        sumFinQ (fun k : Fin (n + 1) => sumFinQ (fun j : Fin (k.val + 1) => F j.val (k.val - j.val))) +
        sumFinQ (fun j : Fin (n + 2) => F j.val (n + 1 - j.val)) :=
      sumFinQ_succ _
    have hR : sumFinQ (fun j : Fin (n + 2) => sumFinQ (fun r : Fin (n + 1 - j.val + 1) => F j.val r.val)) =
        sumFinQ (fun j : Fin (n + 1) =>
          sumFinQ (fun r : Fin (n - j.val + 1) => F j.val r.val) + F j.val (n + 1 - j.val)) +
        F (n + 1) 0 := by
      rw [sumFinQ_succ]
      have hlast : sumFinQ (fun r : Fin (n + 1 - (n + 1) + 1) => F (n + 1) r.val) = F (n + 1) 0 := by
        have hsub0 : n + 1 - (n + 1) = 0 := Nat.sub_self _
        have haux : ∀ (m : Nat) (hm : m = 0),
            sumFinQ (fun r : Fin (m + 1) => F (n + 1) r.val) = F (n + 1) 0 := by
          intro m hm; subst hm
          simp only [sumFinQ, sumFin, sumFinAux, Q.zero_add]
        exact haux (n + 1 - (n + 1)) hsub0
      rw [hlast]
      congr 1
      apply sumFinQ_congr; intro j
      have hsub1 : n + 1 - j.val = (n - j.val) + 1 := by omega
      have haux2 : ∀ (m : Nat) (hm : m = (n - j.val) + 1),
          sumFinQ (fun r : Fin (m + 1) => F j.val r.val) =
          sumFinQ (fun r : Fin (n - j.val + 1) => F j.val r.val) + F j.val m := by
        intro m hm; subst hm
        exact sumFinQ_succ _
      exact haux2 (n + 1 - j.val) hsub1
    have hLast2 : sumFinQ (fun j : Fin (n + 2) => F j.val (n + 1 - j.val)) =
        sumFinQ (fun j : Fin (n + 1) => F j.val (n + 1 - j.val)) + F (n + 1) 0 := by
      rw [sumFinQ_succ, Nat.sub_self]
    rw [hL, ih, hR, sumFinQ_add, hLast2, Q.add_assoc]

theorem pcoeff_pmul_assoc (f g h : QPoly) (n : Nat) :
    pcoeff (pmul (pmul f g) h) n = pcoeff (pmul f (pmul g h)) n := by
  rw [pcoeff_pmul, pcoeff_pmul]
  have h1 : sumFinQ (fun k : Fin (n + 1) => pcoeff (pmul f g) k.val * pcoeff h (n - k.val)) =
      sumFinQ (fun k : Fin (n + 1) =>
        sumFinQ (fun j : Fin (k.val + 1) =>
          pcoeff f j.val * pcoeff g (k.val - j.val) * pcoeff h (n - (j.val + (k.val - j.val))))) := by
    apply sumFinQ_congr; intro k
    rw [pcoeff_pmul, ← sumFinQ_mul_right]
    apply sumFinQ_congr; intro j
    have heq : j.val + (k.val - j.val) = k.val := by omega
    rw [heq]
  rw [h1, sumFinQ_triangle_swap n (fun j r => pcoeff f j * pcoeff g r * pcoeff h (n - (j + r)))]
  apply sumFinQ_congr; intro j
  rw [pcoeff_pmul, ← sumFinQ_mul_left]
  apply sumFinQ_congr; intro r
  have hsub : n - (j.val + r.val) = n - j.val - r.val := by omega
  rw [hsub, Q.mul_assoc]

theorem pcoeff_pmul_add (f g h : QPoly) (n : Nat) :
    pcoeff (pmul f (padd g h)) n = pcoeff (padd (pmul f g) (pmul f h)) n := by
  rw [pcoeff_padd, pcoeff_pmul, pcoeff_pmul, pcoeff_pmul, ← sumFinQ_add]
  apply sumFinQ_congr; intro k
  rw [pcoeff_padd, Q.mul_add]

theorem pcoeff_pone_mul (f : QPoly) (n : Nat) :
    pcoeff (pmul [1] f) n = pcoeff f n := by
  have hz : pcoeff [0] n = 0 := by cases n <;> rfl
  simp only [pmul, pcoeff_padd, pcoeff_pscale, hz, Q.one_mul, Q.add_zero]

/-- Alternating polynomial `Phi_{4p}(w) = sum_{j=0}^{p-1} (-1)^j w^{2j}` built as a `QPoly`. -/
def phi4pListFrom (sign : Q) : Nat → QPoly
  | 0 => []
  | 1 => [sign]
  | k + 2 => sign :: 0 :: phi4pListFrom (-sign) (k + 1)

def phi4pList (p : Nat) : QPoly := phi4pListFrom 1 p

theorem pcoeff_phi4pListFrom (sign : Q) (k n : Nat) :
    pcoeff (phi4pListFrom sign k) n =
      if n % 2 = 0 ∧ n / 2 < k then
        (if (n / 2) % 2 = 0 then sign else -sign)
      else 0 := by
  induction k generalizing sign n with
  | zero =>
    simp only [phi4pListFrom, pcoeff]
    have h : ¬ (n % 2 = 0 ∧ n / 2 < 0) := by omega
    rw [if_neg h]
  | succ k ih =>
    cases k with
    | zero =>
      simp only [phi4pListFrom]
      cases n with
      | zero => simp [pcoeff]
      | succ n =>
        simp only [pcoeff]
        have h : ¬ ((n + 1) % 2 = 0 ∧ (n + 1) / 2 < 1) := fun ⟨h1, h2⟩ => by omega
        rw [if_neg h]
    | succ k =>
      simp only [phi4pListFrom]
      match n with
      | 0 => simp [pcoeff]
      | 1 => simp [pcoeff]
      | m + 2 =>
        simp only [pcoeff]
        rw [ih (-sign) m]
        have hcond : (m % 2 = 0 ∧ m / 2 < k + 1) ↔ ((m + 2) % 2 = 0 ∧ (m + 2) / 2 < k + 2) := by
          constructor
          · intro h; exact ⟨by omega, by omega⟩
          · intro h; exact ⟨by omega, by omega⟩
        by_cases hm : m % 2 = 0 ∧ m / 2 < k + 1
        · rw [if_pos hm, if_pos (hcond.mp hm)]
          have hdiv : (m + 2) / 2 = m / 2 + 1 := by omega
          rw [hdiv]
          by_cases hpar : (m / 2) % 2 = 0
          · have hpar1 : (m / 2 + 1) % 2 ≠ 0 := by omega
            rw [if_pos hpar, if_neg hpar1]
          · have hpar1 : (m / 2 + 1) % 2 = 0 := by omega
            rw [if_neg hpar, if_pos hpar1, Q.neg_neg]
        · rw [if_neg hm, if_neg (fun h => hm (hcond.mpr h))]

theorem pcoeff_phi4pList_deg {p : Nat} (hp : 1 ≤ p) (hodd : p % 2 = 1) :
    pcoeff (phi4pList p) (2 * (p - 1)) = 1 := by
  rw [phi4pList, pcoeff_phi4pListFrom]
  have h1 : (2 * (p - 1)) % 2 = 0 ∧ (2 * (p - 1)) / 2 < p := ⟨by omega, by omega⟩
  have h2 : ((2 * (p - 1)) / 2) % 2 = 0 := by omega
  rw [if_pos h1, if_pos h2]

theorem pcoeff_phi4pList_above {p n : Nat} (hp : 1 ≤ p) (hgt : 2 * (p - 1) < n) :
    pcoeff (phi4pList p) n = 0 := by
  rw [phi4pList, pcoeff_phi4pListFrom]
  have h : ¬ (n % 2 = 0 ∧ n / 2 < p) := fun ⟨h1, h2⟩ => by omega
  rw [if_neg h]

/-- Ideal equivalence modulo `Phi_{4p}(w)` on `QPoly`. -/
def Phi4pRel (p : Nat) (f g : QPoly) : Prop :=
  ∃ q : QPoly, ∀ n : Nat, pcoeff f n - pcoeff g n = pcoeff (pmul q (phi4pList p)) n

theorem phi4pRel_refl (p : Nat) (f : QPoly) : Phi4pRel p f f :=
  ⟨[], fun n => by simp only [pmul, pcoeff, Q.sub_self]⟩

theorem phi4pRel_symm {p : Nat} {f g : QPoly} (h : Phi4pRel p f g) : Phi4pRel p g f := by
  rcases h with ⟨q, hq⟩
  refine ⟨pneg q, fun n => ?_⟩
  have hneg : pcoeff (pmul (pneg q) (phi4pList p)) n = -pcoeff (pmul q (phi4pList p)) n := by
    rw [pcoeff_pmul, pcoeff_pmul, ← sumFinQ_neg]
    apply sumFinQ_congr; intro k
    rw [pcoeff_pneg, Q.neg_mul]
  rw [hneg, ← hq n]; cring

theorem phi4pRel_trans {p : Nat} {f g h : QPoly}
    (h1 : Phi4pRel p f g) (h2 : Phi4pRel p g h) : Phi4pRel p f h := by
  rcases h1 with ⟨q1, hq1⟩
  rcases h2 with ⟨q2, hq2⟩
  refine ⟨padd q1 q2, fun n => ?_⟩
  have hadd : pcoeff (pmul (padd q1 q2) (phi4pList p)) n =
      pcoeff (pmul q1 (phi4pList p)) n + pcoeff (pmul q2 (phi4pList p)) n := by
    rw [pcoeff_pmul_comm, pcoeff_pmul_add, pcoeff_padd, pcoeff_pmul_comm, pcoeff_pmul_comm (phi4pList p) q2]
  rw [hadd, ← hq1 n, ← hq2 n]; cring

theorem phi4pRel_of_pcoeff {p : Nat} {f g : QPoly} (h : ∀ n, pcoeff f n = pcoeff g n) :
    Phi4pRel p f g :=
  ⟨[], fun n => by rw [h n, pmul, pcoeff, Q.sub_self]⟩

def phi4pSetoid (p : Nat) : Setoid QPoly where
  r := Phi4pRel p
  iseqv := ⟨phi4pRel_refl p, phi4pRel_symm, phi4pRel_trans⟩

/-- Exact cyclotomic quotient carrier `Q[w] / Phi_{4p}(w)` (zero square roots). -/
def Cyclo4p (p : Nat) : Type := Quotient (phi4pSetoid p)

def cMk (p : Nat) (f : QPoly) : Cyclo4p p := Quotient.mk (phi4pSetoid p) f

def czero (p : Nat) : Cyclo4p p := cMk p []
def cone (p : Nat) : Cyclo4p p := cMk p [1]
def cofQ (p : Nat) (c : Q) : Cyclo4p p := cMk p [c]
def cW (p : Nat) : Cyclo4p p := cMk p [0, 1]

def cadd {p : Nat} : Cyclo4p p → Cyclo4p p → Cyclo4p p :=
  Quotient.lift₂ (fun f g => cMk p (padd f g)) (fun f1 g1 f2 g2 hf hg => by
    apply Quotient.sound
    rcases hf with ⟨q1, hq1⟩
    rcases hg with ⟨q2, hq2⟩
    refine ⟨padd q1 q2, fun n => ?_⟩
    have hadd : pcoeff (pmul (padd q1 q2) (phi4pList p)) n =
        pcoeff (pmul q1 (phi4pList p)) n + pcoeff (pmul q2 (phi4pList p)) n := by
      rw [pcoeff_pmul_comm, pcoeff_pmul_add, pcoeff_padd, pcoeff_pmul_comm, pcoeff_pmul_comm (phi4pList p) q2]
    rw [hadd, ← hq1 n, ← hq2 n, pcoeff_padd, pcoeff_padd]; cring)

def cneg {p : Nat} : Cyclo4p p → Cyclo4p p :=
  Quotient.lift (fun f => cMk p (pneg f)) (fun f1 f2 hf => by
    apply Quotient.sound
    rcases hf with ⟨q, hq⟩
    refine ⟨pneg q, fun n => ?_⟩
    have hneg : pcoeff (pmul (pneg q) (phi4pList p)) n = -pcoeff (pmul q (phi4pList p)) n := by
      rw [pcoeff_pmul, pcoeff_pmul, ← sumFinQ_neg]
      apply sumFinQ_congr; intro k
      rw [pcoeff_pneg, Q.neg_mul]
    rw [hneg, ← hq n, pcoeff_pneg, pcoeff_pneg]; cring)

def csub {p : Nat} (a b : Cyclo4p p) : Cyclo4p p := cadd a (cneg b)

def cmul {p : Nat} : Cyclo4p p → Cyclo4p p → Cyclo4p p :=
  Quotient.lift₂ (fun f g => cMk p (pmul f g)) (fun f1 g1 f2 g2 hf hg => by
    apply Quotient.sound
    rcases hf with ⟨q1, hq1⟩
    rcases hg with ⟨q2, hq2⟩
    refine ⟨padd (pmul q1 g1) (pmul f2 q2), fun n => ?_⟩
    have hdiff : ∀ m, pcoeff (pmul f1 g1) m - pcoeff (pmul f2 g2) m =
        pcoeff (pmul (padd f1 (pneg f2)) g1) m + pcoeff (pmul f2 (padd g1 (pneg g2))) m := by
      intro m
      rw [pcoeff_pmul, pcoeff_pmul, pcoeff_pmul, pcoeff_pmul, ← sumFinQ_sub, ← sumFinQ_add]
      apply sumFinQ_congr; intro k
      rw [pcoeff_padd, pcoeff_pneg, pcoeff_padd, pcoeff_pneg]; cring
    have hterm1 : ∀ m, pcoeff (pmul (padd f1 (pneg f2)) g1) m =
        pcoeff (pmul (pmul q1 g1) (phi4pList p)) m := by
      intro m
      have h1 : ∀ k, pcoeff (padd f1 (pneg f2)) k = pcoeff (pmul q1 (phi4pList p)) k := by
        intro k; rw [pcoeff_padd, pcoeff_pneg, ← Q.sub_eq_add_neg, hq1 k]
      have h2 : pcoeff (pmul (padd f1 (pneg f2)) g1) m = pcoeff (pmul (pmul q1 (phi4pList p)) g1) m := by
        rw [pcoeff_pmul, pcoeff_pmul]
        apply sumFinQ_congr; intro k; rw [h1 k.val]
      have h3 : pcoeff (pmul q1 (pmul (phi4pList p) g1)) m = pcoeff (pmul q1 (pmul g1 (phi4pList p))) m := by
        rw [pcoeff_pmul, pcoeff_pmul]
        apply sumFinQ_congr; intro k; rw [pcoeff_pmul_comm]
      rw [h2, pcoeff_pmul_assoc, h3, ← pcoeff_pmul_assoc]
    have hterm2 : ∀ m, pcoeff (pmul f2 (padd g1 (pneg g2))) m =
        pcoeff (pmul (pmul f2 q2) (phi4pList p)) m := by
      intro m
      have h1 : ∀ k, pcoeff (padd g1 (pneg g2)) k = pcoeff (pmul q2 (phi4pList p)) k := by
        intro k; rw [pcoeff_padd, pcoeff_pneg, ← Q.sub_eq_add_neg, hq2 k]
      have h2 : pcoeff (pmul f2 (padd g1 (pneg g2))) m = pcoeff (pmul f2 (pmul q2 (phi4pList p))) m := by
        rw [pcoeff_pmul, pcoeff_pmul]
        apply sumFinQ_congr; intro k; rw [h1 (m - k.val)]
      rw [h2, ← pcoeff_pmul_assoc]
    have hsum : pcoeff (pmul (padd (pmul q1 g1) (pmul f2 q2)) (phi4pList p)) n =
        pcoeff (pmul (pmul q1 g1) (phi4pList p)) n + pcoeff (pmul (pmul f2 q2) (phi4pList p)) n := by
      rw [pcoeff_pmul_comm, pcoeff_pmul_add, pcoeff_padd, pcoeff_pmul_comm, pcoeff_pmul_comm (phi4pList p)]
    rw [hsum, hdiff n, hterm1 n, hterm2 n])

def cpow {p : Nat} (a : Cyclo4p p) : Nat → Cyclo4p p
  | 0 => cone p
  | n + 1 => cmul (cpow a n) a

theorem cadd_assoc {p : Nat} (a b c : Cyclo4p p) : cadd (cadd a b) c = cadd a (cadd b c) := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  apply Quotient.sound; apply phi4pRel_of_pcoeff; intro n
  simp only [pcoeff_padd, Q.add_assoc]

theorem cadd_comm {p : Nat} (a b : Cyclo4p p) : cadd a b = cadd b a := by
  induction a using Quotient.ind; induction b using Quotient.ind
  apply Quotient.sound; apply phi4pRel_of_pcoeff; intro n
  simp only [pcoeff_padd, Q.add_comm]

theorem cadd_zero {p : Nat} (a : Cyclo4p p) : cadd a (czero p) = a := by
  induction a using Quotient.ind
  apply Quotient.sound; apply phi4pRel_of_pcoeff; intro n
  simp only [pcoeff_padd, pcoeff_nil, Q.add_zero]

theorem czero_add {p : Nat} (a : Cyclo4p p) : cadd (czero p) a = a := by
  rw [cadd_comm, cadd_zero]

theorem cadd_neg {p : Nat} (a : Cyclo4p p) : cadd a (cneg a) = czero p := by
  induction a using Quotient.ind
  apply Quotient.sound; apply phi4pRel_of_pcoeff; intro n
  simp only [pcoeff_padd, pcoeff_pneg, pcoeff_nil]; cring

theorem cneg_zero {p : Nat} : cneg (czero p) = czero p := by
  apply Quotient.sound; apply phi4pRel_of_pcoeff; intro n
  simp only [pcoeff_pneg, pcoeff_nil, Q.neg_zero]

theorem cneg_neg {p : Nat} (a : Cyclo4p p) : cneg (cneg a) = a := by
  induction a using Quotient.ind
  apply Quotient.sound; apply phi4pRel_of_pcoeff; intro n
  simp only [pcoeff_pneg, Q.neg_neg]

theorem cneg_add {p : Nat} (a b : Cyclo4p p) : cneg (cadd a b) = cadd (cneg a) (cneg b) := by
  induction a using Quotient.ind; induction b using Quotient.ind
  apply Quotient.sound; apply phi4pRel_of_pcoeff; intro n
  simp only [pcoeff_pneg, pcoeff_padd, Q.neg_add]

theorem cmul_assoc {p : Nat} (a b c : Cyclo4p p) : cmul (cmul a b) c = cmul a (cmul b c) := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  apply Quotient.sound; apply phi4pRel_of_pcoeff; intro n
  exact pcoeff_pmul_assoc _ _ _ n

theorem cmul_comm {p : Nat} (a b : Cyclo4p p) : cmul a b = cmul b a := by
  induction a using Quotient.ind; induction b using Quotient.ind
  apply Quotient.sound; apply phi4pRel_of_pcoeff; intro n
  exact pcoeff_pmul_comm _ _ n

theorem cone_mul {p : Nat} (a : Cyclo4p p) : cmul (cone p) a = a := by
  induction a using Quotient.ind
  apply Quotient.sound; apply phi4pRel_of_pcoeff; intro n
  exact pcoeff_pone_mul _ n

theorem cmul_one {p : Nat} (a : Cyclo4p p) : cmul a (cone p) = a := by
  rw [cmul_comm, cone_mul]

theorem czero_mul {p : Nat} (a : Cyclo4p p) : cmul (czero p) a = czero p := by
  induction a using Quotient.ind
  apply Quotient.sound; apply phi4pRel_of_pcoeff; intro n
  simp only [pmul, pcoeff_nil]

theorem cmul_zero {p : Nat} (a : Cyclo4p p) : cmul a (czero p) = czero p := by
  rw [cmul_comm, czero_mul]

theorem cmul_add {p : Nat} (a b c : Cyclo4p p) :
    cmul a (cadd b c) = cadd (cmul a b) (cmul a c) := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  apply Quotient.sound; apply phi4pRel_of_pcoeff; intro n
  exact pcoeff_pmul_add _ _ _ n

theorem cadd_mul {p : Nat} (a b c : Cyclo4p p) :
    cmul (cadd a b) c = cadd (cmul a c) (cmul b c) := by
  rw [cmul_comm, cmul_add, cmul_comm c a, cmul_comm c b]

theorem cneg_mul {p : Nat} (a b : Cyclo4p p) : cmul (cneg a) b = cneg (cmul a b) := by
  have h : cadd (cmul a b) (cmul (cneg a) b) = czero p := by
    rw [← cadd_mul, cadd_neg, czero_mul]
  calc cmul (cneg a) b
    _ = cadd (cneg (cmul a b)) (cadd (cmul a b) (cmul (cneg a) b)) := by
      rw [← cadd_assoc, cadd_comm (cneg (cmul a b)), cadd_neg, czero_add]
    _ = cneg (cmul a b) := by rw [h, cadd_zero]

theorem cmul_neg {p : Nat} (a b : Cyclo4p p) : cmul a (cneg b) = cneg (cmul a b) := by
  rw [cmul_comm, cneg_mul, cmul_comm]

theorem cofQ_zero (p : Nat) : cofQ p 0 = czero p := by
  apply Quotient.sound; apply phi4pRel_of_pcoeff; intro n
  cases n <;> rfl

theorem cofQ_one (p : Nat) : cofQ p 1 = cone p := rfl

theorem cofQ_add (p : Nat) (a b : Q) : cofQ p (a + b) = cadd (cofQ p a) (cofQ p b) := by
  apply Quotient.sound; apply phi4pRel_of_pcoeff; intro n
  cases n <;> simp only [pcoeff_padd, pcoeff, Q.add_zero]

theorem cofQ_neg (p : Nat) (a : Q) : cofQ p (-a) = cneg (cofQ p a) := by
  apply Quotient.sound; apply phi4pRel_of_pcoeff; intro n
  cases n <;> simp only [pcoeff_pneg, pcoeff, Q.neg_zero]

theorem cofQ_mul (p : Nat) (a b : Q) : cofQ p (a * b) = cmul (cofQ p a) (cofQ p b) := by
  apply Quotient.sound; apply phi4pRel_of_pcoeff; intro n
  cases n with
  | zero => simp only [pmul, padd, pscale, List.map, pcoeff, Q.add_zero]
  | succ n => simp only [pmul, padd, pscale, List.map, pcoeff, Q.zero_add]

theorem cpow_add {p : Nat} (a : Cyclo4p p) (m n : Nat) :
    cpow a (m + n) = cmul (cpow a m) (cpow a n) := by
  induction n with
  | zero => rw [Nat.add_zero, cpow, cmul_one]
  | succ n ih => rw [Nat.add_succ, cpow, ih, cpow, cmul_assoc]

theorem cpow_mul {p : Nat} (a : Cyclo4p p) (m n : Nat) :
    cpow a (m * n) = cpow (cpow a m) n := by
  induction n with
  | zero => rw [Nat.mul_zero, cpow, cpow]
  | succ n ih => rw [Nat.mul_succ, cpow_add, ih, cpow]

theorem cpow_mul_distrib {p : Nat} (a b : Cyclo4p p) (n : Nat) :
    cpow (cmul a b) n = cmul (cpow a n) (cpow b n) := by
  induction n with
  | zero => simp only [cpow, cone_mul]
  | succ n ih =>
    simp only [cpow, ih]
    rw [cmul_assoc, ← cmul_assoc (cpow b n), cmul_comm (cpow b n) a,
      cmul_assoc a, ← cmul_assoc]

theorem cpow_one {p : Nat} (n : Nat) : cpow (cone p) n = cone p := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cpow, ih, cone_mul]

/-- Constructive largest-support index of a `QPoly` (`none` iff identically zero). -/
def maxNonzeroIdx : QPoly → Option Nat
  | [] => none
  | a :: t =>
    match maxNonzeroIdx t with
    | some d => some (d + 1)
    | none => if a = 0 then none else some 0

theorem maxNonzeroIdx_none {q : QPoly} (h : maxNonzeroIdx q = none) (k : Nat) :
    pcoeff q k = 0 := by
  induction q generalizing k with
  | nil => rfl
  | cons a t ih =>
    simp only [maxNonzeroIdx] at h
    cases ht : maxNonzeroIdx t with
    | some d => rw [ht] at h; cases h
    | none =>
      rw [ht] at h
      by_cases ha : a = 0
      · cases k with
        | zero => exact ha
        | succ k => exact ih ht k
      · rw [if_neg ha] at h; cases h

theorem maxNonzeroIdx_some {q : QPoly} {d : Nat} (h : maxNonzeroIdx q = some d) :
    pcoeff q d ≠ 0 ∧ ∀ k, d < k → pcoeff q k = 0 := by
  induction q generalizing d with
  | nil => cases h
  | cons a t ih =>
    simp only [maxNonzeroIdx] at h
    cases ht : maxNonzeroIdx t with
    | some d' =>
      rw [ht] at h
      injection h with hd
      subst hd
      have ⟨hne, habove⟩ := ih ht
      refine ⟨hne, fun k hk => ?_⟩
      cases k with
      | zero => omega
      | succ k => exact habove k (by omega)
    | none =>
      rw [ht] at h
      by_cases ha : a = 0
      · rw [if_pos ha] at h; cases h
      · rw [if_neg ha] at h
        injection h with hd
        subst hd
        refine ⟨ha, fun k hk => ?_⟩
        cases k with
        | zero => omega
        | succ k => exact maxNonzeroIdx_none ht k

/-- Faithful rational embedding `Q ↪ Cyclo4p p` for every odd `p >= 5` (certifies `Cyclo4p p` is non-trivial). -/
theorem cofQ_injective {p : Nat} (hp : 5 ≤ p) (hodd : p % 2 = 1) {a b : Q}
    (h : cofQ p a = cofQ p b) : a = b := by
  have hrel := Quotient.exact h
  rcases hrel with ⟨q, hq⟩
  cases hmax : maxNonzeroIdx q with
  | none =>
    have h0 := hq 0
    simp only [pcoeff, pcoeff_pmul] at h0
    have hsum0 : sumFinQ (fun k : Fin 1 => pcoeff q k.val * pcoeff (phi4pList p) (0 - k.val)) = 0 := by
      rw [sumFinQ_congr _ (fun _ => (0 : Q)) (fun k => by rw [maxNonzeroIdx_none hmax k.val, Q.zero_mul])]
      exact sumFinQ_zero
    rw [hsum0] at h0
    exact f_eq_of_sub_eq_zero h0
  | some d =>
    have ⟨hdNe, hdAbove⟩ := maxNonzeroIdx_some hmax
    let m := d + 2 * (p - 1)
    have hmPos : 0 < m := by dsimp [m]; omega
    have hm0 := hq m
    have hL : pcoeff [a] m - pcoeff [b] m = 0 := by
      match hm : m with
      | 0 => exact False.elim (by omega)
      | m' + 1 => simp only [pcoeff, Q.sub_self]
    rw [hL, pcoeff_pmul] at hm0
    have hsingle : sumFinQ (fun k : Fin (m + 1) => pcoeff q k.val * pcoeff (phi4pList p) (m - k.val)) =
        pcoeff q d := by
      have hdLt : d < m + 1 := by omega
      rw [sumFinQ_congr _ (fun k : Fin (m + 1) => if k = ⟨d, hdLt⟩ then pcoeff q d else 0) (fun k => by
        by_cases hk : k = ⟨d, hdLt⟩
        · subst hk
          rw [if_pos rfl]
          have hsub : m - d = 2 * (p - 1) := by omega
          rw [hsub, pcoeff_phi4pList_deg (by omega) hodd, Q.mul_one]
        · rw [if_neg hk]
          have hne : k.val ≠ d := fun e => hk (Fin.ext e)
          by_cases hgt : d < k.val
          · rw [hdAbove k.val hgt, Q.zero_mul]
          · have hlt : 2 * (p - 1) < m - k.val := by omega
            rw [pcoeff_phi4pList_above (by omega) hlt, Q.mul_zero])]
      exact sumFinQ_delta ⟨d, hdLt⟩ (pcoeff q d)
    rw [hsingle] at hm0
    exact False.elim (hdNe hm0.symm)

/-! #### Finite Sums over `Cyclo4p p`, Evaluation Homomorphism, and Conjugation `w ↦ -w^{2p-1}` -/

def sumFinC {p N : Nat} (f : Fin N → Cyclo4p p) : Cyclo4p p :=
  sumFin (czero p) cadd f

theorem sumFinC_congr {p N : Nat} (f g : Fin N → Cyclo4p p) (h : ∀ i, f i = g i) :
    sumFinC f = sumFinC g :=
  sumFin_congr (czero p) cadd f g h

theorem sumFinC_zero {p N : Nat} : sumFinC (fun _ : Fin N => czero p) = czero p :=
  sumFin_zero (czero p) cadd (cadd_zero (czero p))

theorem sumFinC_add {p N : Nat} (f g : Fin N → Cyclo4p p) :
    sumFinC (fun i => cadd (f i) (g i)) = cadd (sumFinC f) (sumFinC g) :=
  sumFin_add (czero p) cadd cadd_assoc cadd_comm (cadd_zero (czero p)) f g

theorem sumFinC_mul_left {p N : Nat} (c : Cyclo4p p) (f : Fin N → Cyclo4p p) :
    sumFinC (fun i => cmul c (f i)) = cmul c (sumFinC f) :=
  (sumFin_hom (czero p) cadd (czero p) cadd (cmul c) (cmul_zero c) (cmul_add c) f).symm

theorem sumFinC_mul_right {p N : Nat} (c : Cyclo4p p) (f : Fin N → Cyclo4p p) :
    sumFinC (fun i => cmul (f i) c) = cmul (sumFinC f) c :=
  (sumFin_hom (czero p) cadd (czero p) cadd (fun x => cmul x c) (czero_mul c) (fun x y => cadd_mul x y c) f).symm

theorem sumFinC_swap {p M N : Nat} (f : Fin M → Fin N → Cyclo4p p) :
    sumFinC (fun i => sumFinC (fun j => f i j)) = sumFinC (fun j => sumFinC (fun i => f i j)) :=
  sumFin_swap (czero p) cadd cadd_assoc cadd_comm (cadd_zero (czero p)) f

theorem sumFinC_delta {p N : Nat} (i : Fin N) (a : Cyclo4p p) :
    sumFinC (fun j => if j = i then a else czero p) = a :=
  sumFin_delta (czero p) cadd cadd_zero czero_add i a

theorem sumFinC_bij {p N : Nat} (σ τ : Fin N → Fin N)
    (hστ : ∀ i, σ (τ i) = i) (hτσ : ∀ i, τ (σ i) = i) (f : Fin N → Cyclo4p p) :
    sumFinC (fun j => f (σ j)) = sumFinC f :=
  sumFin_bij (czero p) cadd cadd_assoc cadd_comm cadd_zero czero_add σ τ hστ hτσ f

theorem sumFinC_const {p N : Nat} (c : Cyclo4p p) :
    sumFinC (fun _ : Fin N => c) = cmul (cofQ p (natToQ N)) c := by
  have haux : ∀ (k : Nat) (hk : k ≤ N),
      sumFinAux (czero p) cadd (fun _ : Fin N => c) k hk = cmul (cofQ p (natToQ k)) c := by
    intro k hk
    induction k with
    | zero => simp only [sumFinAux, natToQ_zero, cofQ_zero, czero_mul]
    | succ k ih =>
      simp only [sumFinAux]
      rw [ih (Nat.le_of_succ_le hk), natToQ_succ, cofQ_add, cadd_mul, cofQ_one, cone_mul]
  exact haux N (Nat.le_refl N)

theorem sumFinC_succ {p N : Nat} (f : Fin (N + 1) → Cyclo4p p) :
    sumFinC f = cadd (sumFinC (fun i : Fin N => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                     (f ⟨N, Nat.lt_succ_self N⟩) :=
  sumFin_succ (czero p) cadd f

/-- Horner polynomial evaluation into `Cyclo4p p`. -/
def evalCyclo {p : Nat} : QPoly → Cyclo4p p → Cyclo4p p
  | [], _ => czero p
  | a :: t, x => cadd (cofQ p a) (cmul x (evalCyclo t x))

theorem evalCyclo_padd {p : Nat} (f g : QPoly) (x : Cyclo4p p) :
    evalCyclo (padd f g) x = cadd (evalCyclo f x) (evalCyclo g x) := by
  induction f generalizing g with
  | nil => simp only [padd, evalCyclo, czero_add]
  | cons a f ih =>
    cases g with
    | nil => simp only [padd, evalCyclo, cadd_zero]
    | cons b g =>
      simp only [padd, evalCyclo, ih g, cofQ_add, cmul_add]
      rw [cadd_assoc, ← cadd_assoc (cofQ p b), cadd_comm (cofQ p b), cadd_assoc, ← cadd_assoc]

theorem evalCyclo_pscale {p : Nat} (c : Q) (f : QPoly) (x : Cyclo4p p) :
    evalCyclo (pscale c f) x = cmul (cofQ p c) (evalCyclo f x) := by
  induction f with
  | nil => simp only [pscale, List.map, evalCyclo, cmul_zero]
  | cons a f ih =>
    change cadd (cofQ p (c * a)) (cmul x (evalCyclo (pscale c f) x)) =
      cmul (cofQ p c) (cadd (cofQ p a) (cmul x (evalCyclo f x)))
    rw [ih, cofQ_mul, cmul_add]
    congr 1
    rw [← cmul_assoc, cmul_comm x (cofQ p c), cmul_assoc]

theorem evalCyclo_pmul {p : Nat} (f g : QPoly) (x : Cyclo4p p) :
    evalCyclo (pmul f g) x = cmul (evalCyclo f x) (evalCyclo g x) := by
  induction f with
  | nil => simp only [pmul, evalCyclo, czero_mul]
  | cons a f ih =>
    simp only [pmul, evalCyclo_padd, evalCyclo_pscale, evalCyclo, cofQ_zero, czero_add, ih]
    rw [cadd_mul, cmul_assoc]

theorem evalCyclo_cW {p : Nat} (f : QPoly) : evalCyclo f (cW p) = cMk p f := by
  induction f with
  | nil => rfl
  | cons a f ih =>
    simp only [evalCyclo, ih]
    apply Quotient.sound; apply phi4pRel_of_pcoeff; intro n
    cases n with
    | zero =>
      simp only [pcoeff_padd, pcoeff_pmul, pcoeff, sumFinQ, sumFin, sumFinAux,
        Q.zero_add, Q.zero_mul, Q.add_zero]
    | succ n =>
      simp only [pcoeff_padd, pcoeff, Q.zero_add]
      rw [pcoeff_pmul, sumFinQ_succ_zero]
      simp only [pcoeff, Q.zero_mul, Q.zero_add]
      rw [sumFinQ_congr _ (fun i : Fin (n + 1) => if i = ⟨0, Nat.succ_pos n⟩ then pcoeff f n else 0) (fun i => by
        cases h : i.val with
        | zero =>
          have hi : i = ⟨0, Nat.succ_pos n⟩ := Fin.ext h
          subst hi
          rw [if_pos rfl]
          simp only [pcoeff, Q.one_mul]
          have hsub : n + 1 - 1 = n := by omega
          rw [hsub]
        | succ j =>
          have hne : i ≠ ⟨0, Nat.succ_pos n⟩ := by intro e; rw [e] at h; cases h
          rw [if_neg hne]
          simp only [pcoeff, Q.zero_mul])]
      exact sumFinQ_delta ⟨0, Nat.succ_pos n⟩ _

theorem evalCyclo_eq_of_pcoeff {p : Nat} {f g : QPoly} (h : ∀ n, pcoeff f n = pcoeff g n) (x : Cyclo4p p) :
    evalCyclo f x = evalCyclo g x := by
  induction f generalizing g with
  | nil =>
    induction g with
    | nil => rfl
    | cons b t ihg =>
      have hb : b = 0 := (h 0).symm
      have ht : ∀ n, pcoeff [] n = pcoeff t n := fun n => h (n + 1)
      simp only [evalCyclo, hb, cofQ_zero, ← ihg ht, cmul_zero, cadd_zero]
  | cons a f ihf =>
    cases g with
    | nil =>
      have ha : a = 0 := h 0
      have hf : ∀ n, pcoeff f n = pcoeff [] n := fun n => h (n + 1)
      simp only [evalCyclo, ha, cofQ_zero, ihf hf, cmul_zero, cadd_zero]
    | cons b g =>
      have hab : a = b := h 0
      have hfg : ∀ n, pcoeff f n = pcoeff g n := fun n => h (n + 1)
      simp only [evalCyclo, hab, ihf hfg]

theorem evalCyclo_phi4p_sum {p : Nat} (x : Cyclo4p p) :
    evalCyclo (phi4pList p) x =
      sumFinC (fun j : Fin p =>
        cmul (if j.val % 2 = 0 then cone p else cneg (cone p)) (cpow x (2 * j.val))) := by
  have haux : ∀ (k : Nat) (sign : Q),
      evalCyclo (phi4pListFrom sign k) x =
        sumFinC (fun j : Fin k =>
          cmul (if j.val % 2 = 0 then cofQ p sign else cofQ p (-sign)) (cpow x (2 * j.val))) := by
    intro k
    induction k with
    | zero =>
      intro sign
      simp only [phi4pListFrom, evalCyclo, sumFinC, sumFin, sumFinAux]
    | succ k ih =>
      intro sign
      cases k with
      | zero =>
        simp only [phi4pListFrom, evalCyclo, sumFinC, sumFin, sumFinAux, cmul_zero, cadd_zero,
          czero_add, cpow, cmul_one]
        rfl
      | succ k =>
        simp only [phi4pListFrom, evalCyclo, cofQ_zero, czero_add, ih (-sign)]
        have hstep : sumFinC (fun j : Fin (k + 2) =>
              cmul (if j.val % 2 = 0 then cofQ p sign else cofQ p (-sign)) (cpow x (2 * j.val))) =
            cadd (cofQ p sign)
              (sumFinC (fun j : Fin (k + 1) =>
                cmul (if (j.val + 1) % 2 = 0 then cofQ p sign else cofQ p (-sign))
                     (cpow x (2 * (j.val + 1))))) := by
          have h0 : ∀ {M : Nat} (F : Fin (M + 1) → Cyclo4p p),
              sumFinC F = cadd (F ⟨0, Nat.succ_pos M⟩)
                (sumFinC (fun i : Fin M => F ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) := by
            intro M F
            have ha : ∀ (r : Nat) (hr : r ≤ M),
                sumFinAux (czero p) cadd F (r + 1) (Nat.succ_le_succ hr) =
                  cadd (F ⟨0, Nat.succ_pos M⟩)
                    (sumFinAux (czero p) cadd (fun i : Fin M => F ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) r hr) := by
              intro r hr
              induction r with
              | zero => simp only [sumFinAux, czero_add, cadd_zero]
              | succ r ihr =>
                change cadd (sumFinAux (czero p) cadd F (r + 1) (Nat.le_of_succ_le (Nat.succ_le_succ hr)))
                            (F ⟨r + 1, Nat.succ_lt_succ hr⟩) =
                       cadd (F ⟨0, Nat.succ_pos M⟩)
                            (cadd (sumFinAux (czero p) cadd (fun i : Fin M => F ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) r (Nat.le_of_succ_le hr))
                                  (F ⟨r + 1, Nat.succ_lt_succ hr⟩))
                rw [ihr (Nat.le_of_succ_le hr), cadd_assoc]
            exact ha M (Nat.le_refl M)
          rw [h0]
          simp only [Nat.zero_mod, ↓reduceIte, Nat.mul_zero, cpow, cmul_one]
        rw [hstep]
        congr 1
        rw [← sumFinC_mul_left, ← sumFinC_mul_left]
        apply sumFinC_congr; intro j
        have hpar : (if j.val % 2 = 0 then cofQ p (-sign) else cofQ p (- -sign)) =
            (if (j.val + 1) % 2 = 0 then cofQ p sign else cofQ p (-sign)) := by
          by_cases h : j.val % 2 = 0
          · have h1 : (j.val + 1) % 2 ≠ 0 := by omega
            rw [if_pos h, if_neg h1]
          · have h1 : (j.val + 1) % 2 = 0 := by omega
            rw [if_neg h, if_pos h1, Q.neg_neg]
        rw [hpar]
        have hexp : 2 * (j.val + 1) = 2 * j.val + 2 := by omega
        rw [hexp, cpow_add]
        simp only [cpow, cone_mul]
        let s := if (j.val + 1) % 2 = 0 then cofQ p sign else cofQ p (-sign)
        change cmul x (cmul x (cmul s (cpow x (2 * j.val)))) =
               cmul s (cmul (cpow x (2 * j.val)) (cmul x x))
        rw [← cmul_assoc, ← cmul_assoc, cmul_comm (cmul x x) s, cmul_assoc, cmul_comm (cmul x x)]
  rw [phi4pList, haux p 1]
  apply sumFinC_congr; intro j
  rw [cofQ_one, cofQ_neg, cofQ_one]

theorem evalCyclo_phi4p_cW (p : Nat) : evalCyclo (phi4pList p) (cW p) = czero p := by
  rw [evalCyclo_cW]
  apply Quotient.sound
  refine ⟨[1], fun n => ?_⟩
  rw [pcoeff_nil, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero, pcoeff_pone_mul]

/-- Telescoping identity `(x^2 + 1) * Phi_{4p}(x) = x^{2p} + 1` for odd `p >= 1`. -/
theorem phi4p_telescoping {p : Nat} (hp : 1 ≤ p) (hodd : p % 2 = 1) (x : Cyclo4p p) :
    cmul (cadd (cpow x 2) (cone p)) (evalCyclo (phi4pList p) x) = cadd (cpow x (2 * p)) (cone p) := by
  rw [evalCyclo_phi4p_sum, cadd_mul, cmul_comm (cpow x 2), cone_mul, ← sumFinC_mul_right]
  have haux : ∀ (k : Nat),
      cadd (sumFinC (fun j : Fin k =>
              cmul (cmul (if j.val % 2 = 0 then cone p else cneg (cone p)) (cpow x (2 * j.val))) (cpow x 2)))
           (sumFinC (fun j : Fin k =>
              cmul (if j.val % 2 = 0 then cone p else cneg (cone p)) (cpow x (2 * j.val)))) =
        if k = 0 then czero p
        else cadd (cmul (if (k - 1) % 2 = 0 then cone p else cneg (cone p)) (cpow x (2 * k))) (cone p) := by
    intro k
    induction k with
    | zero => simp only [sumFinC, sumFin, sumFinAux, cadd_zero, ↓reduceIte]
    | succ k ih =>
      rw [sumFinC_succ, sumFinC_succ]
      have hrearr : ∀ a b c d : Cyclo4p p,
          cadd (cadd a b) (cadd c d) = cadd (cadd a c) (cadd b d) := by
        intro a b c d
        rw [cadd_assoc, ← cadd_assoc b c d, cadd_comm b c, cadd_assoc, ← cadd_assoc]
      rw [hrearr, ih]
      cases k with
      | zero =>
        simp only [↓reduceIte, czero_add, Nat.zero_mod, Nat.mul_zero, cpow, cone_mul, cmul_one]
        rw [cadd_comm]
        rfl
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hcancel : cadd (cmul (if k % 2 = 0 then cone p else cneg (cone p)) (cpow x (2 * (k + 1))))
                            (cmul (if (k + 1) % 2 = 0 then cone p else cneg (cone p)) (cpow x (2 * (k + 1)))) =
            czero p := by
          by_cases hk : k % 2 = 0
          · have hk1 : (k + 1) % 2 ≠ 0 := by omega
            rw [if_pos hk, if_neg hk1, cone_mul, cneg_mul, cone_mul, cadd_neg]
          · have hk1 : (k + 1) % 2 = 0 := by omega
            rw [if_neg hk, if_pos hk1, cone_mul, cneg_mul, cone_mul, cadd_comm, cadd_neg]
        have hexp : cmul (cmul (if (k + 1) % 2 = 0 then cone p else cneg (cone p)) (cpow x (2 * (k + 1)))) (cpow x 2) =
            cmul (if (k + 1) % 2 = 0 then cone p else cneg (cone p)) (cpow x (2 * (k + 2))) := by
          rw [cmul_assoc, ← cpow_add]
          have h2 : 2 * (k + 1) + 2 = 2 * (k + 2) := by omega
          rw [h2]
        rw [hexp]
        let A := cmul (if k % 2 = 0 then cone p else cneg (cone p)) (cpow x (2 * (k + 1)))
        let B := cmul (if (k + 1) % 2 = 0 then cone p else cneg (cone p)) (cpow x (2 * (k + 2)))
        let C := cmul (if (k + 1) % 2 = 0 then cone p else cneg (cone p)) (cpow x (2 * (k + 1)))
        change cadd (cadd A (cone p)) (cadd B C) = cadd B (cone p)
        calc cadd (cadd A (cone p)) (cadd B C)
          _ = cadd (cadd B (cone p)) (cadd A C) := by
            rw [cadd_assoc, ← cadd_assoc (cone p) B C, cadd_comm (cone p) B,
              cadd_assoc B (cone p) C, ← cadd_assoc A B, cadd_comm A B,
              cadd_assoc B A, cadd_comm (cone p) C, ← cadd_assoc A C,
              cadd_comm (cadd A C) (cone p), ← cadd_assoc]
          _ = cadd B (cone p) := by rw [hcancel, cadd_zero]
  rw [haux p, if_neg (by omega : p ≠ 0)]
  have heven : (p - 1) % 2 = 0 := by omega
  rw [if_pos heven, cone_mul]

/-- Half-turn cyclotomic relation `w^{2p} = -1` in `Cyclo4p p`. -/
theorem cW_pow_2p {p : Nat} (hp : 1 ≤ p) (hodd : p % 2 = 1) :
    cpow (cW p) (2 * p) = cneg (cone p) := by
  have h := phi4p_telescoping hp hodd (cW p)
  rw [evalCyclo_phi4p_cW, cmul_zero] at h
  calc cpow (cW p) (2 * p)
    _ = cadd (cadd (cpow (cW p) (2 * p)) (cone p)) (cneg (cone p)) := by
      rw [cadd_assoc, cadd_neg, cadd_zero]
    _ = cneg (cone p) := by rw [← h, czero_add]

theorem cW_pow_4p {p : Nat} (hp : 1 ≤ p) (hodd : p % 2 = 1) :
    cpow (cW p) (4 * p) = cone p := by
  have h4 : 4 * p = 2 * p + 2 * p := by omega
  rw [h4, cpow_add, cW_pow_2p hp hodd, cneg_mul, cmul_neg, cone_mul, cneg_neg]

def cI (p : Nat) : Cyclo4p p := cpow (cW p) p
def cZ (p : Nat) : Cyclo4p p := cpow (cW p) 4
def cWInv (p : Nat) : Cyclo4p p := cneg (cpow (cW p) (2 * p - 1))

theorem cW_mul_cWInv {p : Nat} (hp : 1 ≤ p) (hodd : p % 2 = 1) :
    cmul (cW p) (cWInv p) = cone p := by
  dsimp [cWInv]
  rw [cmul_neg, cmul_comm]
  change cneg (cpow (cW p) ((2 * p - 1) + 1)) = cone p
  have h2p : (2 * p - 1) + 1 = 2 * p := by omega
  rw [h2p, cW_pow_2p hp hodd, cneg_neg]

theorem evalCyclo_phi4p_cWInv {p : Nat} (hp : 1 ≤ p) (hodd : p % 2 = 1) :
    evalCyclo (phi4pList p) (cWInv p) = czero p := by
  have hmul : cmul (cpow (cW p) (2 * (p - 1))) (evalCyclo (phi4pList p) (cWInv p)) = czero p := by
    rw [evalCyclo_phi4p_sum, ← sumFinC_mul_left]
    let rev : Fin p → Fin p := fun j => ⟨p - 1 - j.val, by omega⟩
    have hrev : ∀ j : Fin p, rev (rev j) = j := by
      intro j; apply Fin.ext; dsimp [rev]; omega
    let g : Fin p → Cyclo4p p := fun j =>
      cmul (if j.val % 2 = 0 then cone p else cneg (cone p)) (cpow (cW p) (2 * j.val))
    have hterm : ∀ j : Fin p,
        cmul (cpow (cW p) (2 * (p - 1)))
             (cmul (if j.val % 2 = 0 then cone p else cneg (cone p)) (cpow (cWInv p) (2 * j.val))) =
        g (rev j) := by
      intro j
      dsimp [g]
      have hpar : j.val % 2 = 0 ↔ (rev j).val % 2 = 0 := by
        dsimp [rev]
        constructor <;> (intro h; omega)
      have hsign : (if j.val % 2 = 0 then cone p else cneg (cone p)) =
          (if (rev j).val % 2 = 0 then cone p else cneg (cone p)) := by
        by_cases hj : j.val % 2 = 0
        · rw [if_pos hj, if_pos (hpar.mp hj)]
        · rw [if_neg hj, if_neg (fun h => hj (hpar.mpr h))]
      rw [hsign, ← cmul_assoc, cmul_comm (cpow (cW p) (2 * (p - 1))), cmul_assoc]
      congr 1
      have hsplit : 2 * (p - 1) = 2 * (rev j).val + 2 * j.val := by dsimp [rev]; omega
      rw [hsplit, cpow_add, cmul_assoc, ← cpow_mul_distrib, cW_mul_cWInv hp hodd, cpow_one, cmul_one]
    rw [sumFinC_congr _ _ hterm, sumFinC_bij rev rev hrev hrev g]
    dsimp [g]
    rw [← evalCyclo_phi4p_sum, evalCyclo_phi4p_cW]
  have hleft : cmul (cneg (cpow (cW p) 2)) (cpow (cW p) (2 * (p - 1))) = cone p := by
    rw [cneg_mul, ← cpow_add]
    have h2p : 2 + 2 * (p - 1) = 2 * p := by omega
    rw [h2p, cW_pow_2p hp hodd, cneg_neg]
  calc evalCyclo (phi4pList p) (cWInv p)
    _ = cmul (cone p) (evalCyclo (phi4pList p) (cWInv p)) := (cone_mul _).symm
    _ = cmul (cneg (cpow (cW p) 2))
             (cmul (cpow (cW p) (2 * (p - 1))) (evalCyclo (phi4pList p) (cWInv p))) := by
      rw [← cmul_assoc, hleft]
    _ = czero p := by rw [hmul, cmul_zero]

/-- Exact star-involution `w ↦ -w^{2p-1}` on `Cyclo4p p` (for odd `p >= 1`). -/
def cconj {p : Nat} (hp : 1 ≤ p) (hodd : p % 2 = 1) : Cyclo4p p → Cyclo4p p :=
  Quotient.lift (fun f => evalCyclo f (cWInv p)) (fun f1 f2 hrel => by
    rcases hrel with ⟨q, hq⟩
    have h1 : ∀ n, pcoeff f1 n = pcoeff (padd f2 (pmul q (phi4pList p))) n := by
      intro n; rw [pcoeff_padd, ← hq n]; cring
    rw [evalCyclo_eq_of_pcoeff h1, evalCyclo_padd, evalCyclo_pmul,
      evalCyclo_phi4p_cWInv hp hodd, cmul_zero, cadd_zero])

theorem cconj_add {p : Nat} (hp : 1 ≤ p) (hodd : p % 2 = 1) (a b : Cyclo4p p) :
    cconj hp hodd (cadd a b) = cadd (cconj hp hodd a) (cconj hp hodd b) := by
  induction a using Quotient.ind; induction b using Quotient.ind
  exact evalCyclo_padd _ _ _

theorem cconj_mul {p : Nat} (hp : 1 ≤ p) (hodd : p % 2 = 1) (a b : Cyclo4p p) :
    cconj hp hodd (cmul a b) = cmul (cconj hp hodd a) (cconj hp hodd b) := by
  induction a using Quotient.ind; induction b using Quotient.ind
  exact evalCyclo_pmul _ _ _

theorem cconj_zero {p : Nat} (hp : 1 ≤ p) (hodd : p % 2 = 1) :
    cconj hp hodd (czero p) = czero p := rfl

theorem cconj_one {p : Nat} (hp : 1 ≤ p) (hodd : p % 2 = 1) :
    cconj hp hodd (cone p) = cone p := by
  change evalCyclo [1] (cWInv p) = cone p
  simp only [evalCyclo, cmul_zero, cadd_zero, cofQ_one]

theorem cconj_cofQ {p : Nat} (hp : 1 ≤ p) (hodd : p % 2 = 1) (c : Q) :
    cconj hp hodd (cofQ p c) = cofQ p c := by
  change evalCyclo [c] (cWInv p) = cofQ p c
  simp only [evalCyclo, cmul_zero, cadd_zero]

theorem cconj_cW {p : Nat} (hp : 1 ≤ p) (hodd : p % 2 = 1) :
    cconj hp hodd (cW p) = cWInv p := by
  change evalCyclo [0, 1] (cWInv p) = cWInv p
  simp only [evalCyclo, cofQ_zero, cofQ_one, cmul_zero, cadd_zero, cmul_one, czero_add]

theorem cconj_cpow {p : Nat} (hp : 1 ≤ p) (hodd : p % 2 = 1) (a : Cyclo4p p) (n : Nat) :
    cconj hp hodd (cpow a n) = cpow (cconj hp hodd a) n := by
  induction n with
  | zero => exact cconj_one hp hodd
  | succ n ih => rw [cpow, cconj_mul, ih, cpow]

theorem cconj_sumFinC {p N : Nat} (hp : 1 ≤ p) (hodd : p % 2 = 1) (f : Fin N → Cyclo4p p) :
    cconj hp hodd (sumFinC f) = sumFinC (fun i => cconj hp hodd (f i)) :=
  sumFin_hom (czero p) cadd (czero p) cadd (cconj hp hodd) (cconj_zero hp hodd) (cconj_add hp hodd) f

theorem cpow_cneg_one {p : Nat} (n : Nat) :
    cpow (cneg (cone p)) n = if n % 2 = 0 then cone p else cneg (cone p) := by
  induction n with
  | zero => simp [cpow]
  | succ n ih =>
    rw [cpow, ih]
    by_cases hn : n % 2 = 0
    · have hn1 : (n + 1) % 2 ≠ 0 := by omega
      rw [if_pos hn, if_neg hn1, cone_mul]
    · have hn1 : (n + 1) % 2 = 0 := by omega
      rw [if_neg hn, if_pos hn1, cneg_mul, cmul_neg, cone_mul, cneg_neg]

theorem cZ_pow_p {p : Nat} (hp : 1 ≤ p) (hodd : p % 2 = 1) :
    cpow (cZ p) p = cone p := by
  rw [cZ, ← cpow_mul, cW_pow_4p hp hodd]

theorem cZ_pow_mod {p : Nat} (hp : 1 ≤ p) (hodd : p % 2 = 1) (n : Nat) :
    cpow (cZ p) n = cpow (cZ p) (n % p) := by
  calc cpow (cZ p) n
    _ = cpow (cZ p) (p * (n / p) + n % p) := congrArg (cpow (cZ p)) (Nat.div_add_mod n p).symm
    _ = cmul (cpow (cpow (cZ p) p) (n / p)) (cpow (cZ p) (n % p)) := by rw [cpow_add, cpow_mul]
    _ = cpow (cZ p) (n % p) := by rw [cZ_pow_p hp hodd, cpow_one, cone_mul]

theorem cZ_mul_cconj {p : Nat} (hp : 1 ≤ p) (hodd : p % 2 = 1) :
    cmul (cZ p) (cconj hp hodd (cZ p)) = cone p := by
  rw [cZ, cconj_cpow, cconj_cW, ← cpow_mul_distrib, cW_mul_cWInv hp hodd, cpow_one]

theorem cconj_cZ_eq_pow {p : Nat} (hp : 1 ≤ p) (hodd : p % 2 = 1) :
    cconj hp hodd (cZ p) = cpow (cZ p) (p - 1) := by
  have hp1 : (p - 1) + 1 = p := by omega
  have hpow : cpow (cZ p) p = cmul (cpow (cZ p) (p - 1)) (cZ p) := by
    calc cpow (cZ p) p = cpow (cZ p) ((p - 1) + 1) := congrArg (cpow (cZ p)) hp1.symm
      _ = cmul (cpow (cZ p) (p - 1)) (cZ p) := rfl
  calc cconj hp hodd (cZ p)
    _ = cmul (cone p) (cconj hp hodd (cZ p)) := (cone_mul _).symm
    _ = cmul (cpow (cZ p) p) (cconj hp hodd (cZ p)) := by rw [cZ_pow_p hp hodd]
    _ = cmul (cpow (cZ p) (p - 1)) (cmul (cZ p) (cconj hp hodd (cZ p))) := by
      rw [hpow, cmul_assoc]
    _ = cpow (cZ p) (p - 1) := by rw [cZ_mul_cconj hp hodd, cmul_one]

/-- `DER-15001` (2a): Exact cyclotomic carrier relations in `Q[w] / Phi_{4p}(w)` for odd `p >= 5`. -/
theorem der15001_cyclo_relations {p : Nat} (hp : 5 ≤ p) (hodd : p % 2 = 1) :
    cmul (cI p) (cI p) = cneg (cone p) ∧
    cconj (by omega) hodd (cI p) = cneg (cI p) ∧
    cpow (cZ p) p = cone p ∧
    cmul (cZ p) (cconj (by omega) hodd (cZ p)) = cone p ∧
    sumFinC (fun r : Fin p => cpow (cZ p) r.val) = czero p := by
  have hp1 : 1 ≤ p := by omega
  have hI2 : cmul (cI p) (cI p) = cneg (cone p) := by
    rw [cI, ← cpow_add]
    have h2 : p + p = 2 * p := by omega
    rw [h2, cW_pow_2p hp1 hodd]
  refine ⟨hI2, ?_, cZ_pow_p hp1 hodd, cZ_mul_cconj hp1 hodd, ?_⟩
  · have hprod1 : cmul (cI p) (cconj hp1 hodd (cI p)) = cone p := by
      rw [cI, cconj_cpow, cconj_cW, ← cpow_mul_distrib, cW_mul_cWInv hp1 hodd, cpow_one]
    have hprod2 : cmul (cI p) (cneg (cI p)) = cone p := by
      rw [cmul_neg, hI2, cneg_neg]
    calc cconj hp1 hodd (cI p)
      _ = cmul (cone p) (cconj hp1 hodd (cI p)) := (cone_mul _).symm
      _ = cmul (cmul (cneg (cI p)) (cI p)) (cconj hp1 hodd (cI p)) := by
        rw [cmul_comm (cneg (cI p)), hprod2]
      _ = cmul (cneg (cI p)) (cmul (cI p) (cconj hp1 hodd (cI p))) := cmul_assoc _ _ _
      _ = cneg (cI p) := by rw [hprod1, cmul_one]
  · let half : Nat := (p + 1) / 2
    let σ : Fin p → Fin p := fun j => ⟨(j.val * half) % p, Nat.mod_lt _ (by omega)⟩
    let τ : Fin p → Fin p := fun r => ⟨(2 * r.val) % p, Nat.mod_lt _ (by omega)⟩
    have hhalf2 : 2 * half = p + 1 := by dsimp [half]; omega
    have hστ : ∀ r : Fin p, σ (τ r) = r := by
      intro r; apply Fin.ext; dsimp [σ, τ]
      rw [Nat.mod_mul_mod]
      have heq : 2 * r.val * half = r.val * p + r.val := by
        calc 2 * r.val * half = r.val * (2 * half) := by nat_ring_core
          _ = r.val * (p + 1) := by rw [hhalf2]
          _ = r.val * p + r.val := by nat_ring_core
      rw [heq, Nat.mul_comm r.val p, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    have hτσ : ∀ j : Fin p, τ (σ j) = j := by
      intro j; apply Fin.ext; dsimp [σ, τ]
      rw [Nat.mul_mod_mod]
      have heq : 2 * (j.val * half) = j.val * p + j.val := by
        calc 2 * (j.val * half) = j.val * (2 * half) := by nat_ring_core
          _ = j.val * (p + 1) := by rw [hhalf2]
          _ = j.val * p + j.val := by nat_ring_core
      rw [heq, Nat.mul_comm j.val p, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    rw [← sumFinC_bij σ τ hστ hτσ (fun r : Fin p => cpow (cZ p) r.val)]
    have hterm : ∀ j : Fin p,
        cpow (cZ p) (σ j).val =
          cmul (if j.val % 2 = 0 then cone p else cneg (cone p)) (cpow (cW p) (2 * j.val)) := by
      intro j
      dsimp [σ]
      rw [← cZ_pow_mod hp1 hodd, cZ, ← cpow_mul]
      have hexp : 4 * (j.val * half) = (2 * p) * j.val + 2 * j.val := by
        have h4 : 4 = 2 * 2 := rfl
        calc 4 * (j.val * half) = 2 * j.val * (2 * half) := by rw [h4]; nat_ring_core
          _ = 2 * j.val * (p + 1) := by rw [hhalf2]
          _ = (2 * p) * j.val + 2 * j.val := by nat_ring_core
      rw [hexp, cpow_add, cpow_mul, cW_pow_2p hp1 hodd, cpow_cneg_one]
    rw [sumFinC_congr _ _ hterm, ← evalCyclo_phi4p_sum, evalCyclo_phi4p_cW]

/-! #### Gauss Sum `G * conj G = p` and Normalized Dense Operator `V = (1/p) conj(G) K` -/

theorem sumFinC_z_mul_zero {p c : Nat} (hp : IsOddPrime p) (hc : c % p ≠ 0) :
    sumFinC (fun s : Fin p => cpow (cZ p) (c * s.val)) = czero p := by
  have hp1 : 1 ≤ p := hp.ge1
  have hpPos : 0 < p := hp.pos
  let inv := modInv p c
  have hinv := modInv_spec hp hc
  let σ : Fin p → Fin p := fun s => ⟨(c * s.val) % p, Nat.mod_lt _ hpPos⟩
  let τ : Fin p → Fin p := fun r => ⟨(inv * r.val) % p, Nat.mod_lt _ hpPos⟩
  have hστ : ∀ r : Fin p, σ (τ r) = r := by
    intro r; apply Fin.ext; dsimp [σ, τ]
    rw [Nat.mul_mod_mod]
    have h1 : c * (inv * r.val) = (c * inv) * r.val := by cring
    rw [h1, Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt r.isLt]
  have hτσ : ∀ s : Fin p, τ (σ s) = s := by
    intro s; apply Fin.ext; dsimp [σ, τ]
    rw [Nat.mul_mod_mod]
    have h1 : inv * (c * s.val) = (c * inv) * s.val := by cring
    rw [h1, Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt s.isLt]
  rw [sumFinC_congr _ (fun s : Fin p => cpow (cZ p) (σ s).val) (fun s => cZ_pow_mod hp1 hp.odd _)]
  rw [sumFinC_bij σ τ hστ hτσ (fun r : Fin p => cpow (cZ p) r.val)]
  exact (der15001_cyclo_relations hp.ge5 hp.odd).2.2.2.2

/-- Quadratic Gauss sum `G = sum_{t < p} z^{a t^2}` in `Cyclo4p p`. -/
def gaussSumC (p a : Nat) : Cyclo4p p :=
  sumFinC (fun t : Fin p => cpow (cZ p) (a * t.val * t.val))

/-- `DER-15001` (2b): Exact Gauss sum norm `G * conj G = p` in `Q[w] / Phi_{4p}(w)` (zero square roots). -/
theorem der15001_gauss_sum_norm {p a : Nat} (hp : IsOddPrime p) (ha : a % p ≠ 0) :
    cmul (gaussSumC p a) (cconj hp.ge1 hp.odd (gaussSumC p a)) = cofQ p (natToQ p) := by
  have hp1 : 1 ≤ p := hp.ge1
  have hpPos : 0 < p := hp.pos
  have hp5 : 5 ≤ p := hp.ge5
  unfold gaussSumC
  rw [cconj_sumFinC, ← sumFinC_mul_right]
  rw [sumFinC_congr _ (fun t : Fin p =>
      sumFinC (fun s : Fin p => cmul (cpow (cZ p) (a * t.val * t.val))
                                     (cconj hp1 hp.odd (cpow (cZ p) (a * s.val * s.val)))))
    (fun t => (sumFinC_mul_left _ _).symm)]
  rw [sumFinC_swap]
  have hinner : ∀ s : Fin p,
      sumFinC (fun t : Fin p =>
        cmul (cpow (cZ p) (a * t.val * t.val)) (cconj hp1 hp.odd (cpow (cZ p) (a * s.val * s.val)))) =
      sumFinC (fun u : Fin p =>
        cmul (cpow (cZ p) (a * u.val * u.val)) (cpow (cZ p) (2 * a * u.val * s.val))) := by
    intro s
    let σ : Fin p → Fin p := fun u => ⟨(s.val + u.val) % p, Nat.mod_lt _ hpPos⟩
    let τ : Fin p → Fin p := fun t => ⟨(t.val + p - s.val) % p, Nat.mod_lt _ hpPos⟩
    have hστ : ∀ t : Fin p, σ (τ t) = t := by
      intro t; apply Fin.ext; dsimp [σ, τ]
      rw [Nat.add_mod_mod]
      have h1 : s.val + (t.val + p - s.val) = t.val + p := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
    have hτσ : ∀ u : Fin p, τ (σ u) = u := by
      intro u; apply Fin.ext; dsimp [σ, τ]
      by_cases hsu : s.val + u.val < p
      · rw [Nat.mod_eq_of_lt hsu]
        have h2 : s.val + u.val + p - s.val = u.val + p := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
      · have hlt : s.val + u.val - p < p := by omega
        have he : s.val + u.val = (s.val + u.val - p) + p := by omega
        have hmod : (s.val + u.val) % p = s.val + u.val - p :=
          calc (s.val + u.val) % p = ((s.val + u.val - p) + p) % p := congrArg (· % p) he
            _ = (s.val + u.val - p) % p := Nat.add_mod_right _ _
            _ = s.val + u.val - p := Nat.mod_eq_of_lt hlt
        rw [hmod]
        have h2 : s.val + u.val - p + p - s.val = u.val := by omega
        rw [h2, Nat.mod_eq_of_lt u.isLt]
    rw [← sumFinC_bij σ τ hστ hτσ]
    apply sumFinC_congr; intro u
    rw [cconj_cpow, cconj_cZ_eq_pow hp1 hp.odd, ← cpow_mul, ← cpow_add, ← cpow_add]
    have hExpMod : (a * (σ u).val * (σ u).val + (p - 1) * (a * s.val * s.val)) % p =
        (a * u.val * u.val + 2 * a * u.val * s.val) % p := by
      dsimp [σ]
      have hmodSq : (a * ((s.val + u.val) % p) * ((s.val + u.val) % p)) % p =
          (a * (s.val + u.val) * (s.val + u.val)) % p := by
        have h1 : (a * ((s.val + u.val) % p)) % p = (a * (s.val + u.val)) % p := Nat.mul_mod_mod _ _ _
        calc (a * ((s.val + u.val) % p) * ((s.val + u.val) % p)) % p
          _ = (((a * ((s.val + u.val) % p)) % p) * (((s.val + u.val) % p) % p)) % p := Nat.mul_mod _ _ _
          _ = (((a * (s.val + u.val)) % p) * ((s.val + u.val) % p)) % p := by rw [h1, Nat.mod_mod]
          _ = (a * (s.val + u.val) * (s.val + u.val)) % p := (Nat.mul_mod _ _ _).symm
      rw [Nat.add_mod, hmodSq, ← Nat.add_mod]
      have hident : a * (s.val + u.val) * (s.val + u.val) + (p - 1) * (a * s.val * s.val) =
          (a * u.val * u.val + 2 * a * u.val * s.val) + (a * s.val * s.val) * p := by
        have hp1' : (p - 1) + 1 = p := by omega
        calc a * (s.val + u.val) * (s.val + u.val) + (p - 1) * (a * s.val * s.val)
          _ = (a * u.val * u.val + 2 * a * u.val * s.val) + (a * s.val * s.val) * ((p - 1) + 1) := by
            simp only [Nat.two_mul, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
            omega
          _ = (a * u.val * u.val + 2 * a * u.val * s.val) + (a * s.val * s.val) * p := by
            rw [hp1']
      rw [hident, Nat.add_mul_mod_self_right]
    calc cpow (cZ p) (a * (σ u).val * (σ u).val + (p - 1) * (a * s.val * s.val))
      _ = cpow (cZ p) ((a * (σ u).val * (σ u).val + (p - 1) * (a * s.val * s.val)) % p) :=
        cZ_pow_mod hp1 hp.odd _
      _ = cpow (cZ p) ((a * u.val * u.val + 2 * a * u.val * s.val) % p) :=
        congrArg (cpow (cZ p)) hExpMod
      _ = cpow (cZ p) (a * u.val * u.val + 2 * a * u.val * s.val) :=
        (cZ_pow_mod hp1 hp.odd _).symm
  rw [sumFinC_congr _ _ hinner, sumFinC_swap]
  have huTerm : ∀ u : Fin p,
      sumFinC (fun s : Fin p => cmul (cpow (cZ p) (a * u.val * u.val)) (cpow (cZ p) (2 * a * u.val * s.val))) =
      if u = ⟨0, hpPos⟩ then cofQ p (natToQ p) else czero p := by
    intro u
    rw [sumFinC_mul_left]
    by_cases hu : u = ⟨0, hpPos⟩
    · subst hu
      rw [if_pos rfl]
      simp only [Nat.mul_zero, Nat.zero_mul, cpow, cone_mul]
      rw [sumFinC_const, cmul_one]
    · rw [if_neg hu]
      have huNe : u.val % p ≠ 0 := by
        rw [Nat.mod_eq_of_lt u.isLt]
        intro h0; exact hu (Fin.ext h0)
      have h2Ne : 2 % p ≠ 0 := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have h2a : (2 * a) % p ≠ 0 := mul_mod_ne_zero_of_isOddPrime hp h2Ne ha
      have h2au : (2 * a * u.val) % p ≠ 0 := mul_mod_ne_zero_of_isOddPrime hp h2a huNe
      rw [sumFinC_z_mul_zero hp h2au, cmul_zero]
  rw [sumFinC_congr _ _ huTerm, sumFinC_delta]

/-- Vectors over `Cyclo4p p`. -/
abbrev VecC (p : Nat) := Fin p → Cyclo4p p

def vscaleC {p : Nat} (c : Cyclo4p p) (v : VecC p) : VecC p := fun x => cmul c (v x)

def chiC (p : Nat) (k : Fin p) : VecC p := fun x => cpow (cZ p) (k.val * x.val)

def delta0C (p : Nat) : VecC p := fun x => if x.val = 0 then cone p else czero p

def denseKC (p a : Nat) (f : VecC p) : VecC p :=
  fun x => sumFinC (fun y : Fin p =>
    cmul (cpow (cZ p) (a * (x.val + p - y.val) * (x.val + p - y.val))) (f y))

/-- Normalized dense operator `V = (1/p) * conj(G) * K` over `Q[w] / Phi_{4p}(w)` (zero square roots). -/
def denseVC {p : Nat} (hp : 1 ≤ p) (hodd : p % 2 = 1) (a : Nat) (f : VecC p) : VecC p :=
  vscaleC (cmul (cofQ p (natToQ p)⁻¹) (cconj hp hodd (gaussSumC p a))) (denseKC p a f)

def iterOpC {p : Nat} (V : VecC p → VecC p) : Nat → VecC p → VecC p
  | 0, f => f
  | m + 1, f => V (iterOpC V m f)

/-- `DER-15001` (2c): Exact Fourier diagonalization `V chi_k = z^{-(4a)^{-1} k^2} chi_k`. -/
theorem der15001_dense_V_eigenvalue {p a : Nat} (hp : IsOddPrime p) (ha : a % p ≠ 0) (k : Fin p) :
    denseVC hp.ge1 hp.odd a (chiC p k) =
      vscaleC (cpow (cconj hp.ge1 hp.odd (cZ p)) (modInv p (4 * a) * k.val * k.val))
              (chiC p k) := by
  have hp1 : 1 ≤ p := hp.ge1
  have hpPos : 0 < p := hp.pos
  have hp5 : 5 ≤ p := hp.ge5
  have h4Ne : 4 % p ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h4aNe : (4 * a) % p ≠ 0 := mul_mod_ne_zero_of_isOddPrime hp h4Ne ha
  let inv4a := modInv p (4 * a)
  have hinv4a : (4 * a * inv4a) % p = 1 := modInv_spec hp h4aNe
  have hK : ∀ x : Fin p,
      denseKC p a (chiC p k) x =
        cmul (cmul (cpow (cconj hp1 hp.odd (cZ p)) (inv4a * k.val * k.val)) (gaussSumC p a))
             (chiC p k x) := by
    intro x
    dsimp [denseKC, chiC]
    let σ : Fin p → Fin p := fun u => ⟨(x.val + p - u.val) % p, Nat.mod_lt _ hpPos⟩
    let τ : Fin p → Fin p := fun y => ⟨(x.val + p - y.val) % p, Nat.mod_lt _ hpPos⟩
    have hinv_sub : ∀ v : Fin p, σ (τ v) = v := by
      intro v; apply Fin.ext; dsimp [σ, τ]
      by_cases hv : v.val ≤ x.val
      · have hlt : x.val - v.val < p := by omega
        have he : x.val + p - v.val = (x.val - v.val) + p := by omega
        have hm1 : (x.val + p - v.val) % p = x.val - v.val :=
          calc (x.val + p - v.val) % p = ((x.val - v.val) + p) % p := congrArg (· % p) he
            _ = (x.val - v.val) % p := Nat.add_mod_right _ _
            _ = x.val - v.val := Nat.mod_eq_of_lt hlt
        rw [hm1]
        have h2 : x.val + p - (x.val - v.val) = v.val + p := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
      · have hlt : x.val + p - v.val < p := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have h2 : x.val + p - (x.val + p - v.val) = v.val := by omega
        rw [h2, Nat.mod_eq_of_lt v.isLt]
    rw [← sumFinC_bij σ τ hinv_sub hinv_sub]
    let shift := (2 * inv4a * k.val) % p
    let σ2 : Fin p → Fin p := fun t => ⟨(t.val + shift) % p, Nat.mod_lt _ hpPos⟩
    let τ2 : Fin p → Fin p := fun u => ⟨(u.val + p - shift) % p, Nat.mod_lt _ hpPos⟩
    have hshiftLt : shift < p := Nat.mod_lt _ hpPos
    have hστ2 : ∀ u : Fin p, σ2 (τ2 u) = u := by
      intro u; apply Fin.ext; dsimp [σ2, τ2]
      rw [Nat.mod_add_mod]
      have h1 : u.val + p - shift + shift = u.val + p := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
    have hτσ2 : ∀ t : Fin p, τ2 (σ2 t) = t := by
      intro t; apply Fin.ext; dsimp [σ2, τ2]
      by_cases ht : t.val + shift < p
      · rw [Nat.mod_eq_of_lt ht]
        have h1 : t.val + shift + p - shift = t.val + p := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
      · have hlt : t.val + shift - p < p := by omega
        have he : t.val + shift = (t.val + shift - p) + p := by omega
        have hm1 : (t.val + shift) % p = t.val + shift - p :=
          calc (t.val + shift) % p = ((t.val + shift - p) + p) % p := congrArg (· % p) he
            _ = (t.val + shift - p) % p := Nat.add_mod_right _ _
            _ = t.val + shift - p := Nat.mod_eq_of_lt hlt
        rw [hm1]
        have h1 : t.val + shift - p + p - shift = t.val := by omega
        rw [h1, Nat.mod_eq_of_lt t.isLt]
    rw [← sumFinC_bij σ2 τ2 hστ2 hτσ2]
    have hRrewrite : cmul (cmul (cpow (cconj hp1 hp.odd (cZ p)) (inv4a * k.val * k.val)) (gaussSumC p a))
                          (cpow (cZ p) (k.val * x.val)) =
        sumFinC (fun t : Fin p =>
          cmul (cmul (cpow (cZ p) (k.val * x.val))
                     (cpow (cconj hp1 hp.odd (cZ p)) (inv4a * k.val * k.val)))
               (cpow (cZ p) (a * t.val * t.val))) := by
      rw [sumFinC_mul_left]
      dsimp [gaussSumC]
      rw [cmul_assoc, cmul_comm (sumFinC _) (cpow (cZ p) (k.val * x.val)),
        ← cmul_assoc, cmul_comm (cpow (cconj hp1 hp.odd (cZ p)) _) (cpow (cZ p) (k.val * x.val))]
    rw [hRrewrite]
    apply sumFinC_congr; intro t
    rw [cconj_cZ_eq_pow hp1 hp.odd, ← cpow_mul, ← cpow_add, ← cpow_add, ← cpow_add]
    let u := (σ2 t).val
    let y := (σ (σ2 t)).val
    have hExpMod : (a * (x.val + p - y) * (x.val + p - y) + k.val * y) % p =
        (k.val * x.val + (p - 1) * (inv4a * k.val * k.val) + a * t.val * t.val) % p := by
      have hpI : (0 : Int) < (p : Int) := Int.natCast_pos.mpr hpPos
      have huModNat : u % p = (t.val + 2 * inv4a * k.val) % p := by
        dsimp [u, σ2, shift]
        rw [Nat.mod_mod, Nat.add_mod_mod]
      have huMod : ((u : Nat) : Int) % (p : Int) = ((t.val : Int) + 2 * (inv4a : Int) * (k.val : Int)) % (p : Int) := by
        have hc := congrArg (fun n : Nat => (n : Int)) huModNat
        simp only [Int.natCast_emod, Int.natCast_add, Int.natCast_mul] at hc
        have h2c : ((2 : Nat) : Int) = 2 := rfl
        rw [h2c] at hc; exact hc
      have hxyMod : (((x.val + p - y : Nat) : Int)) % (p : Int) = ((u : Nat) : Int) % (p : Int) := by
        dsimp [y, σ]
        have hinv := congrArg Fin.val (hinv_sub (σ2 t))
        dsimp [σ, τ] at hinv
        have h2 : (((x.val + p - (x.val + p - u) % p) % p : Nat) : Int) = ((u % p : Nat) : Int) := by
          rw [hinv, Nat.mod_eq_of_lt (σ2 t).isLt]
        simpa only [Int.natCast_emod] using h2
      have hyMod : ((y : Nat) : Int) % (p : Int) = ((x.val : Int) - (u : Int)) % (p : Int) := by
        have hle : u ≤ x.val + p := by dsimp [u]; omega
        have hcast : ((x.val + p - u : Nat) : Int) = ((x.val : Int) - (u : Int)) + (p : Int) := by omega
        calc ((y : Nat) : Int) % (p : Int)
          _ = (((x.val + p - u) % p : Nat) : Int) % (p : Int) := rfl
          _ = (((x.val + p - u : Nat) : Int) % (p : Int)) % (p : Int) := by rw [Int.natCast_emod]
          _ = ((x.val + p - u : Nat) : Int) % (p : Int) := Int.emod_emod _ _
          _ = ((x.val : Int) - (u : Int)) % (p : Int) := by rw [hcast, Int.add_emod_right]
      have h4aI : (4 * (a : Int) * (inv4a : Int)) % (p : Int) = 1 % (p : Int) := by
        have hcast : (((4 * a * inv4a) % p : Nat) : Int) = 1 := by rw [hinv4a]; rfl
        rw [Int.natCast_emod] at hcast
        simp only [Int.natCast_mul] at hcast
        have h4c : ((4 : Nat) : Int) = 4 := rfl
        rw [h4c] at hcast
        have hp2 : (1 : Int) < (p : Int) := by omega
        rw [Int.emod_eq_of_lt (by omega) hp2]
        exact hcast
      have hp1I : ((p - 1 : Nat) : Int) % (p : Int) = (-1 : Int) % (p : Int) := by
        have h1 : ((p - 1 : Nat) : Int) = -1 + (p : Int) := by omega
        rw [h1, Int.add_emod_right]
      have hIntEq :
          (((a * (x.val + p - y) * (x.val + p - y) + k.val * y : Nat) : Int)) % (p : Int) =
          (((k.val * x.val + (p - 1) * (inv4a * k.val * k.val) + a * t.val * t.val : Nat) : Int)) % (p : Int) := by
        let A : Int := (a : Int)
        let I4 : Int := (inv4a : Int)
        let K : Int := (k.val : Int)
        let T : Int := (t.val : Int)
        let X : Int := (x.val : Int)
        let W : Int := T + 2 * I4 * K
        have hu' : ((x.val + p - y : Nat) : Int) % (p : Int) = W % (p : Int) := by
          rw [hxyMod, huMod]
        have hy' : ((y : Nat) : Int) % (p : Int) = (X - W) % (p : Int) := by
          rw [hyMod, Int.sub_emod, huMod, ← Int.sub_emod]
        have hL : (((a * (x.val + p - y) * (x.val + p - y) + k.val * y : Nat) : Int)) % (p : Int) =
            (A * W * W + K * (X - W)) % (p : Int) := by
          simp only [Int.natCast_add, Int.natCast_mul]
          have hstep1 : (A * ((x.val + p - y : Nat) : Int) * ((x.val + p - y : Nat) : Int)) % (p : Int) =
              (A * W * W) % (p : Int) := by
            calc (A * ((x.val + p - y : Nat) : Int) * ((x.val + p - y : Nat) : Int)) % (p : Int)
              _ = (((A * ((x.val + p - y : Nat) : Int)) % (p : Int)) * (((x.val + p - y : Nat) : Int) % (p : Int))) % (p : Int) :=
                Int.mul_emod _ _ _
              _ = (((A % (p : Int) * (W % (p : Int))) % (p : Int)) * (W % (p : Int))) % (p : Int) := by
                rw [Int.mul_emod A, hu']
              _ = (((A * W) % (p : Int)) * (W % (p : Int))) % (p : Int) := by
                rw [← Int.mul_emod A W]
              _ = (A * W * W) % (p : Int) := (Int.mul_emod _ _ _).symm
          have hstep2 : (K * (y : Int)) % (p : Int) = (K * (X - W)) % (p : Int) := by
            rw [Int.mul_emod, hy', ← Int.mul_emod]
          rw [Int.add_emod, hstep1, hstep2, ← Int.add_emod]
        have hR : (((k.val * x.val + (p - 1) * (inv4a * k.val * k.val) + a * t.val * t.val : Nat) : Int)) % (p : Int) =
            (K * X - I4 * K * K + A * T * T) % (p : Int) := by
          simp only [Int.natCast_add, Int.natCast_mul]
          have hmul : (((p - 1 : Nat) : Int) * (I4 * K * K)) % (p : Int) = (-(I4 * K * K)) % (p : Int) := by
            calc (((p - 1 : Nat) : Int) * (I4 * K * K)) % (p : Int)
              _ = ((((p - 1 : Nat) : Int) % (p : Int)) * ((I4 * K * K) % (p : Int))) % (p : Int) := Int.mul_emod _ _ _
              _ = (((-1 : Int) % (p : Int)) * ((I4 * K * K) % (p : Int))) % (p : Int) := by rw [hp1I]
              _ = ((-1 : Int) * (I4 * K * K)) % (p : Int) := (Int.mul_emod _ _ _).symm
              _ = (-(I4 * K * K)) % (p : Int) := by congr 1; cring
          calc (K * X + ((p - 1 : Nat) : Int) * (I4 * K * K) + A * T * T) % (p : Int)
            _ = (((K * X + ((p - 1 : Nat) : Int) * (I4 * K * K)) % (p : Int)) + (A * T * T) % (p : Int)) % (p : Int) :=
              Int.add_emod _ _ _
            _ = ((((K * X) % (p : Int) + (((p - 1 : Nat) : Int) * (I4 * K * K)) % (p : Int)) % (p : Int)) + (A * T * T) % (p : Int)) % (p : Int) := by
              rw [Int.add_emod (K * X)]
            _ = ((((K * X) % (p : Int) + (-(I4 * K * K)) % (p : Int)) % (p : Int)) + (A * T * T) % (p : Int)) % (p : Int) := by
              rw [hmul]
            _ = (((K * X + -(I4 * K * K)) % (p : Int)) + (A * T * T) % (p : Int)) % (p : Int) := by
              rw [← Int.add_emod (K * X)]
            _ = (K * X + -(I4 * K * K) + A * T * T) % (p : Int) := (Int.add_emod _ _ _).symm
            _ = (K * X - I4 * K * K + A * T * T) % (p : Int) := by
              have hsub : K * X + -(I4 * K * K) + A * T * T = K * X - I4 * K * K + A * T * T := by cring
              rw [hsub]
        rw [hL, hR]
        have hpoly : A * W * W + K * (X - W) =
            (K * X - I4 * K * K + A * T * T) + (4 * A * I4 - 1) * (K * T + I4 * K * K) := by
          dsimp [W]
          have h22 : (2 : Int) + 2 = 4 := rfl
          have h2m2 : (2 : Int) * 2 = 4 := rfl
          have h11 : (1 : Int) + 1 = 2 := rfl
          have hsq : A * (T + 2 * I4 * K) * (T + 2 * I4 * K) =
              A * T * T + 4 * A * I4 * K * T + 4 * A * I4 * I4 * K * K := by
            calc A * (T + 2 * I4 * K) * (T + 2 * I4 * K)
              _ = A * T * T + (2 + 2) * A * I4 * K * T + (2 * 2) * A * I4 * I4 * K * K := by f_ac
              _ = A * T * T + 4 * A * I4 * K * T + 4 * A * I4 * I4 * K * K := by rw [h22, h2m2]
          have hlin : K * (X - (T + 2 * I4 * K)) = K * X - K * T - I4 * K * K - I4 * K * K := by
            calc K * (X - (T + 2 * I4 * K))
              _ = K * X - K * T - (1 + 1) * I4 * K * K := by rw [h11]; f_ac
              _ = K * X - K * T - I4 * K * K - I4 * K * K := by f_ac
          have hrhs : (4 * A * I4 - 1) * (K * T + I4 * K * K) =
              4 * A * I4 * K * T + 4 * A * I4 * I4 * K * K - K * T - I4 * K * K := by f_ac
          have hrearr : ∀ a1 a2 a3 b1 b2 b3 : Int,
              (a1 + a2 + a3) + (b1 - b2 - b3 - b3) = (b1 - b3 + a1) + (a2 + a3 - b2 - b3) := by
            intro a1 a2 a3 b1 b2 b3; omega
          rw [hsq, hlin, hrhs]
          exact hrearr (A * T * T) (4 * A * I4 * K * T) (4 * A * I4 * I4 * K * K) (K * X) (K * T) (I4 * K * K)
        rw [hpoly, Int.add_emod, Int.mul_emod (4 * A * I4 - 1)]
        have hzero : (4 * A * I4 - 1) % (p : Int) = 0 := by
          dsimp [A, I4]
          rw [Int.sub_emod, h4aI, Int.sub_self, Int.zero_emod]
        rw [hzero, Int.zero_mul, Int.zero_emod, Int.add_zero, Int.emod_emod]
      have hNatEq : (((a * (x.val + p - y) * (x.val + p - y) + k.val * y) % p : Nat) : Int) =
          (((k.val * x.val + (p - 1) * (inv4a * k.val * k.val) + a * t.val * t.val) % p : Nat) : Int) := by
        simpa only [Int.natCast_emod] using hIntEq
      exact Int.ofNat.inj hNatEq
    calc cpow (cZ p) (a * (x.val + p - y) * (x.val + p - y) + k.val * y)
      _ = cpow (cZ p) ((a * (x.val + p - y) * (x.val + p - y) + k.val * y) % p) := cZ_pow_mod hp1 hp.odd _
      _ = cpow (cZ p) ((k.val * x.val + (p - 1) * (inv4a * k.val * k.val) + a * t.val * t.val) % p) :=
        congrArg (cpow (cZ p)) hExpMod
      _ = cpow (cZ p) (k.val * x.val + (p - 1) * (inv4a * k.val * k.val) + a * t.val * t.val) :=
        (cZ_pow_mod hp1 hp.odd _).symm
  funext x
  dsimp [denseVC, vscaleC]
  rw [hK x]
  have hpQ : natToQ p ≠ 0 := natToQ_ne_zero hpPos
  have hcancel : cmul (cmul (cofQ p (natToQ p)⁻¹) (cconj hp1 hp.odd (gaussSumC p a))) (gaussSumC p a) =
      cone p := by
    rw [cmul_assoc, cmul_comm (cconj hp1 hp.odd (gaussSumC p a)),
      der15001_gauss_sum_norm hp ha, ← cofQ_mul, Q.inv_mul_cancel _ hpQ, cofQ_one]
  calc cmul (cmul (cofQ p (natToQ p)⁻¹) (cconj hp1 hp.odd (gaussSumC p a)))
            (cmul (cmul (cpow (cconj hp1 hp.odd (cZ p)) (inv4a * k.val * k.val)) (gaussSumC p a))
                  (chiC p k x))
    _ = cmul (cmul (cmul (cofQ p (natToQ p)⁻¹) (cconj hp1 hp.odd (gaussSumC p a))) (gaussSumC p a))
             (cmul (cpow (cconj hp1 hp.odd (cZ p)) (inv4a * k.val * k.val)) (chiC p k x)) := by
      rw [← cmul_assoc, ← cmul_assoc, ← cmul_assoc]
      congr 1
      rw [cmul_assoc, cmul_comm (cpow (cconj hp1 hp.odd (cZ p)) _) (gaussSumC p a),
        ← cmul_assoc, cmul_assoc _ (gaussSumC p a)]
    _ = cmul (cpow (cconj hp1 hp.odd (cZ p)) (inv4a * k.val * k.val)) (chiC p k x) := by
      rw [hcancel, cone_mul]

theorem denseVC_add {p : Nat} (hp : 1 ≤ p) (hodd : p % 2 = 1) (a : Nat) (f g : VecC p) :
    denseVC hp hodd a (fun x => cadd (f x) (g x)) =
      fun x => cadd (denseVC hp hodd a f x) (denseVC hp hodd a g x) := by
  funext x
  dsimp [denseVC, vscaleC, denseKC]
  rw [← cmul_add, ← sumFinC_add]
  congr 1
  apply sumFinC_congr; intro y
  rw [cmul_add]

theorem denseVC_scale {p : Nat} (hp : 1 ≤ p) (hodd : p % 2 = 1) (a : Nat) (c : Cyclo4p p) (f : VecC p) :
    denseVC hp hodd a (vscaleC c f) = vscaleC c (denseVC hp hodd a f) := by
  funext x
  dsimp [denseVC, vscaleC, denseKC]
  let s := cmul (cofQ p (natToQ p)⁻¹) (cconj hp hodd (gaussSumC p a))
  have h1 : sumFinC (fun y : Fin p =>
      cmul (cpow (cZ p) (a * (x.val + p - y.val) * (x.val + p - y.val))) (cmul c (f y))) =
      cmul c (sumFinC (fun y : Fin p =>
        cmul (cpow (cZ p) (a * (x.val + p - y.val) * (x.val + p - y.val))) (f y))) := by
    rw [← sumFinC_mul_left]
    apply sumFinC_congr; intro y
    rw [← cmul_assoc, cmul_comm (cpow (cZ p) _) c, cmul_assoc]
  change cmul s (sumFinC (fun y : Fin p =>
      cmul (cpow (cZ p) (a * (x.val + p - y.val) * (x.val + p - y.val))) (cmul c (f y)))) =
      cmul c (cmul s (sumFinC (fun y : Fin p =>
        cmul (cpow (cZ p) (a * (x.val + p - y.val) * (x.val + p - y.val))) (f y))))
  rw [h1, ← cmul_assoc, cmul_comm s c, cmul_assoc]

theorem denseVC_sum {p N : Nat} (hp : 1 ≤ p) (hodd : p % 2 = 1) (a : Nat) (F : Fin N → VecC p) :
    denseVC hp hodd a (fun x => sumFinC (fun i => F i x)) =
      fun x => sumFinC (fun i => denseVC hp hodd a (F i) x) := by
  funext x
  dsimp [denseVC, vscaleC, denseKC]
  let s := cmul (cofQ p (natToQ p)⁻¹) (cconj hp hodd (gaussSumC p a))
  change cmul s (sumFinC (fun y : Fin p =>
      cmul (cpow (cZ p) (a * (x.val + p - y.val) * (x.val + p - y.val))) (sumFinC (fun i => F i y)))) =
      sumFinC (fun i => cmul s (sumFinC (fun y : Fin p =>
        cmul (cpow (cZ p) (a * (x.val + p - y.val) * (x.val + p - y.val))) (F i y))))
  rw [sumFinC_mul_left]
  congr 1
  calc sumFinC (fun y : Fin p =>
        cmul (cpow (cZ p) (a * (x.val + p - y.val) * (x.val + p - y.val))) (sumFinC (fun i => F i y)))
    _ = sumFinC (fun y : Fin p => sumFinC (fun i =>
          cmul (cpow (cZ p) (a * (x.val + p - y.val) * (x.val + p - y.val))) (F i y))) :=
      sumFinC_congr _ _ (fun y => (sumFinC_mul_left _ _).symm)
    _ = sumFinC (fun i => sumFinC (fun y : Fin p =>
          cmul (cpow (cZ p) (a * (x.val + p - y.val) * (x.val + p - y.val))) (F i y))) :=
      sumFinC_swap _

theorem iterOpC_denseVC_sum {p N : Nat} (hp : 1 ≤ p) (hodd : p % 2 = 1) (a m : Nat) (F : Fin N → VecC p) :
    iterOpC (denseVC hp hodd a) m (fun x => sumFinC (fun i => F i x)) =
      fun x => sumFinC (fun i => iterOpC (denseVC hp hodd a) m (F i) x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [iterOpC]
    rw [ih, denseVC_sum]

theorem iterOpC_denseVC_scale {p : Nat} (hp : 1 ≤ p) (hodd : p % 2 = 1) (a m : Nat) (c : Cyclo4p p) (f : VecC p) :
    iterOpC (denseVC hp hodd a) m (vscaleC c f) = vscaleC c (iterOpC (denseVC hp hodd a) m f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [iterOpC]
    rw [ih, denseVC_scale]

theorem iterOpC_denseVC_chi {p a : Nat} (hp : IsOddPrime p) (ha : a % p ≠ 0) (k : Fin p) (m : Nat) :
    iterOpC (denseVC hp.ge1 hp.odd a) m (chiC p k) =
      vscaleC (cpow (cpow (cconj hp.ge1 hp.odd (cZ p)) (modInv p (4 * a) * k.val * k.val)) m)
              (chiC p k) := by
  induction m with
  | zero =>
    funext x; dsimp [iterOpC, vscaleC, cpow]; rw [cone_mul]
  | succ m ih =>
    dsimp [iterOpC]
    rw [ih, denseVC_scale, der15001_dense_V_eigenvalue hp ha k]
    funext x; dsimp [vscaleC, cpow]; rw [cmul_assoc]

/-- Exact finite Fourier inversion on `Fin p → Cyclo4p p` for odd primes `p >= 5`. -/
theorem fourier_inversion_C {p : Nat} (hp : IsOddPrime p) (psi : VecC p) :
    psi = fun x => sumFinC (fun k : Fin p =>
      vscaleC (cmul (cofQ p (natToQ p)⁻¹)
                    (sumFinC (fun y : Fin p => cmul (cconj hp.ge1 hp.odd (chiC p k y)) (psi y))))
              (chiC p k) x) := by
  have hp1 : 1 ≤ p := hp.ge1
  have hpPos : 0 < p := hp.pos
  have hpQ : natToQ p ≠ 0 := natToQ_ne_zero hpPos
  funext x
  dsimp [vscaleC, chiC]
  rw [sumFinC_congr _ (fun k : Fin p =>
      cmul (cofQ p (natToQ p)⁻¹)
           (sumFinC (fun y : Fin p =>
              cmul (cmul (cconj hp1 hp.odd (cpow (cZ p) (k.val * y.val))) (cpow (cZ p) (k.val * x.val)))
                   (psi y))))
    (fun k => by
      rw [cmul_assoc, cmul_comm _ (cpow (cZ p) (k.val * x.val)), ← sumFinC_mul_left]
      congr 1; apply sumFinC_congr; intro y
      rw [← cmul_assoc, cmul_comm (cpow (cZ p) (k.val * x.val)), cmul_assoc])]
  rw [sumFinC_mul_left, sumFinC_swap]
  have hyTerm : ∀ y : Fin p,
      sumFinC (fun k : Fin p =>
        cmul (cmul (cconj hp1 hp.odd (cpow (cZ p) (k.val * y.val))) (cpow (cZ p) (k.val * x.val)))
             (psi y)) =
      if y = x then cmul (cofQ p (natToQ p)) (psi x) else czero p := by
    intro y
    rw [sumFinC_mul_right]
    by_cases hy : y = x
    · subst hy
      rw [if_pos rfl]
      rw [sumFinC_congr _ (fun _ : Fin p => cone p) (fun k => by
        rw [cconj_cpow, ← cpow_mul_distrib, cmul_comm, cZ_mul_cconj hp1 hp.odd, cpow_one])]
      rw [sumFinC_const, cmul_one]
    · rw [if_neg hy]
      have hdiff : (x.val + p - y.val) % p ≠ 0 := by
        intro h0
        apply hy; apply Fin.ext
        by_cases hle : y.val ≤ x.val
        · have he : x.val + p - y.val = (x.val - y.val) + p := by omega
          have hm : (x.val + p - y.val) % p = x.val - y.val :=
            calc (x.val + p - y.val) % p = ((x.val - y.val) + p) % p := congrArg (· % p) he
              _ = (x.val - y.val) % p := Nat.add_mod_right _ _
              _ = x.val - y.val := Nat.mod_eq_of_lt (by omega)
          rw [hm] at h0; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
      have hterm : ∀ k : Fin p,
          cmul (cconj hp1 hp.odd (cpow (cZ p) (k.val * y.val))) (cpow (cZ p) (k.val * x.val)) =
          cpow (cZ p) ((x.val + p - y.val) * k.val) := by
        intro k
        rw [cconj_cpow, cconj_cZ_eq_pow hp1 hp.odd, ← cpow_mul, ← cpow_add]
        have hExpMod : ((p - 1) * (k.val * y.val) + k.val * x.val) % p =
            ((x.val + p - y.val) * k.val) % p := by
          have hle : y.val ≤ x.val + p := by omega
          have hnat : (p - 1) * (k.val * y.val) + k.val * x.val + p * k.val =
              (x.val + p - y.val) * k.val + p * (k.val * y.val) := by
            have hsub : (x.val + p - y.val) * k.val + y.val * k.val = (x.val + p) * k.val := by
              rw [← Nat.add_mul, Nat.sub_add_cancel hle]
            have hp1' : (p - 1) + 1 = p := by omega
            have hadd : ((p - 1) * (k.val * y.val) + k.val * x.val + p * k.val) + y.val * k.val =
                ((x.val + p - y.val) * k.val + p * (k.val * y.val)) + y.val * k.val := by
              calc ((p - 1) * (k.val * y.val) + k.val * x.val + p * k.val) + y.val * k.val
                _ = ((p - 1) + 1) * (k.val * y.val) + (x.val + p) * k.val := by nat_ring_core
                _ = p * (k.val * y.val) + ((x.val + p - y.val) * k.val + y.val * k.val) := by rw [hp1', ← hsub]
                _ = ((x.val + p - y.val) * k.val + p * (k.val * y.val)) + y.val * k.val := by nat_ring_core
            exact Nat.add_right_cancel hadd
          have hI : (((p - 1) * (k.val * y.val) + k.val * x.val : Nat) : Int) % (p : Int) =
              (((x.val + p - y.val) * k.val : Nat) : Int) % (p : Int) := by
            have hc := congrArg (fun n : Nat => (n : Int)) hnat
            simp only [Int.natCast_add, Int.natCast_mul] at hc
            have h1 : (((p - 1) * (k.val * y.val) + k.val * x.val : Nat) : Int) =
                (((x.val + p - y.val) * k.val : Nat) : Int) + (p : Int) * (((k.val * y.val : Nat) : Int) - (k.val : Int)) := by
              simp only [Int.natCast_add, Int.natCast_mul]
              apply f_eq_of_add_right ((p : Int) * (k.val : Int))
              rw [hc]; cring
            rw [h1, Int.add_mul_emod_self_left]
          have hN : ((((p - 1) * (k.val * y.val) + k.val * x.val) % p : Nat) : Int) =
              ((((x.val + p - y.val) * k.val) % p : Nat) : Int) := by
            simpa only [Int.natCast_emod] using hI
          exact Int.ofNat.inj hN
        calc cpow (cZ p) ((p - 1) * (k.val * y.val) + k.val * x.val)
          _ = cpow (cZ p) (((p - 1) * (k.val * y.val) + k.val * x.val) % p) := cZ_pow_mod hp1 hp.odd _
          _ = cpow (cZ p) (((x.val + p - y.val) * k.val) % p) := congrArg (cpow (cZ p)) hExpMod
          _ = cpow (cZ p) ((x.val + p - y.val) * k.val) := (cZ_pow_mod hp1 hp.odd _).symm
      rw [sumFinC_congr _ _ hterm, sumFinC_z_mul_zero hp hdiff, czero_mul]
  rw [sumFinC_congr _ _ hyTerm, sumFinC_delta, ← cmul_assoc, ← cofQ_mul,
    Q.inv_mul_cancel _ hpQ, cofQ_one, cone_mul]

/-- `DER-15001` (2d): Exact `p`-periodicity `V^p = I` on all `psi : Fin p → Cyclo4p p`. -/
theorem der15001_dense_V_pow_p_eq_id {p a : Nat} (hp : IsOddPrime p) (ha : a % p ≠ 0) (psi : VecC p) :
    iterOpC (denseVC hp.ge1 hp.odd a) p psi = psi := by
  have hp1 : 1 ≤ p := hp.ge1
  have hinv := fourier_inversion_C hp psi
  calc iterOpC (denseVC hp1 hp.odd a) p psi
    _ = iterOpC (denseVC hp1 hp.odd a) p
          (fun x => sumFinC (fun k : Fin p =>
            vscaleC (cmul (cofQ p (natToQ p)⁻¹)
                          (sumFinC (fun y : Fin p => cmul (cconj hp1 hp.odd (chiC p k y)) (psi y))))
                    (chiC p k) x)) := congrArg (iterOpC (denseVC hp1 hp.odd a) p) hinv
    _ = fun x => sumFinC (fun k : Fin p =>
          iterOpC (denseVC hp1 hp.odd a) p
            (vscaleC (cmul (cofQ p (natToQ p)⁻¹)
                           (sumFinC (fun y : Fin p => cmul (cconj hp1 hp.odd (chiC p k y)) (psi y))))
                     (chiC p k)) x) := iterOpC_denseVC_sum hp1 hp.odd a p _
    _ = fun x => sumFinC (fun k : Fin p =>
          vscaleC (cmul (cofQ p (natToQ p)⁻¹)
                        (sumFinC (fun y : Fin p => cmul (cconj hp1 hp.odd (chiC p k y)) (psi y))))
                  (chiC p k) x) := by
        funext x
        apply sumFinC_congr; intro k
        rw [iterOpC_denseVC_scale, iterOpC_denseVC_chi hp ha k p]
        have hpow1 : cpow (cpow (cconj hp1 hp.odd (cZ p)) (modInv p (4 * a) * k.val * k.val)) p = cone p := by
          rw [← cpow_mul, Nat.mul_comm, cpow_mul, ← cconj_cpow, cZ_pow_p hp1 hp.odd,
            cconj_one, cpow_one]
        rw [hpow1]
        dsimp [vscaleC]; rw [cone_mul]
    _ = psi := hinv.symm

/-- `DER-15001` (2e): Site-zero dense probability mass `|(V delta_0)_0|^2 = 1 / p` in `Cyclo4p p`. -/
theorem der15001_dense_V_delta0_site0_norm {p a : Nat} (hp : IsOddPrime p) (ha : a % p ≠ 0) :
    cmul (denseVC hp.ge1 hp.odd a (delta0C p) ⟨0, hp.pos⟩)
         (cconj hp.ge1 hp.odd (denseVC hp.ge1 hp.odd a (delta0C p) ⟨0, hp.pos⟩)) =
      cofQ p (natToQ p)⁻¹ := by
  have hp1 : 1 ≤ p := hp.ge1
  have hpPos : 0 < p := hp.pos
  have hpQ : natToQ p ≠ 0 := natToQ_ne_zero hpPos
  have hK0 : denseKC p a (delta0C p) ⟨0, hpPos⟩ = cone p := by
    dsimp [denseKC, delta0C]
    rw [sumFinC_congr _ (fun y : Fin p => if y = ⟨0, hpPos⟩ then cone p else czero p) (fun y => by
      by_cases hy : y.val = 0
      · have hEq : y = ⟨0, hpPos⟩ := Fin.ext hy
        subst hEq
        simp only [↓reduceIte, Nat.zero_add, Nat.sub_zero, cmul_one]
        rw [cZ_pow_mod hp1 hp.odd]
        have hmod : (a * p * p) % p = 0 := by
          have h1 : a * p * p = (a * p) * p := rfl
          rw [h1, Nat.mul_mod_left]
        rw [hmod, cpow]
      · have hNe : y ≠ ⟨0, hpPos⟩ := fun e => hy (congrArg Fin.val e)
        rw [if_neg hy, if_neg hNe, cmul_zero])]
    exact sumFinC_delta ⟨0, hpPos⟩ (cone p)
  have hV0 : denseVC hp1 hp.odd a (delta0C p) ⟨0, hpPos⟩ =
      cmul (cofQ p (natToQ p)⁻¹) (cconj hp1 hp.odd (gaussSumC p a)) := by
    dsimp [denseVC, vscaleC]
    rw [hK0, cmul_one]
  have hccZ : cconj hp1 hp.odd (cconj hp1 hp.odd (cZ p)) = cZ p := by
    have h1 : cmul (cconj hp1 hp.odd (cZ p)) (cconj hp1 hp.odd (cconj hp1 hp.odd (cZ p))) = cone p := by
      rw [← cconj_mul, cZ_mul_cconj hp1 hp.odd, cconj_one]
    calc cconj hp1 hp.odd (cconj hp1 hp.odd (cZ p))
      _ = cmul (cone p) (cconj hp1 hp.odd (cconj hp1 hp.odd (cZ p))) := (cone_mul _).symm
      _ = cmul (cmul (cZ p) (cconj hp1 hp.odd (cZ p))) (cconj hp1 hp.odd (cconj hp1 hp.odd (cZ p))) := by
        rw [cZ_mul_cconj hp1 hp.odd]
      _ = cmul (cZ p) (cmul (cconj hp1 hp.odd (cZ p)) (cconj hp1 hp.odd (cconj hp1 hp.odd (cZ p)))) :=
        cmul_assoc _ _ _
      _ = cZ p := by rw [h1, cmul_one]
  have hccG : cconj hp1 hp.odd (cconj hp1 hp.odd (gaussSumC p a)) = gaussSumC p a := by
    unfold gaussSumC
    rw [cconj_sumFinC, cconj_sumFinC]
    apply sumFinC_congr; intro t
    rw [cconj_cpow, cconj_cpow, hccZ]
  rw [hV0, cconj_mul, cconj_cofQ, hccG]
  calc cmul (cmul (cofQ p (natToQ p)⁻¹) (cconj hp1 hp.odd (gaussSumC p a)))
            (cmul (cofQ p (natToQ p)⁻¹) (gaussSumC p a))
    _ = cmul (cmul (cofQ p (natToQ p)⁻¹) (cofQ p (natToQ p)⁻¹))
             (cmul (gaussSumC p a) (cconj hp1 hp.odd (gaussSumC p a))) := by
      rw [cmul_assoc, ← cmul_assoc (cconj hp1 hp.odd (gaussSumC p a)),
        cmul_comm (cconj hp1 hp.odd (gaussSumC p a)) (cofQ p (natToQ p)⁻¹),
        cmul_assoc (cofQ p (natToQ p)⁻¹), cmul_comm (cconj hp1 hp.odd (gaussSumC p a)),
        ← cmul_assoc]
    _ = cmul (cofQ p ((natToQ p)⁻¹ * (natToQ p)⁻¹)) (cofQ p (natToQ p)) := by
      rw [der15001_gauss_sum_norm hp ha, cofQ_mul]
    _ = cofQ p (natToQ p)⁻¹ := by
      rw [← cofQ_mul, Q.mul_assoc, Q.inv_mul_cancel _ hpQ, Q.mul_one]

/-! ### `DER-15001` (3): Rough Site-Mass Negative on `delta_0` (`L = 1, tau = 1/(4 p^2)`, All `p >= 5`) -/

def delta0G (p : Nat) : VecN p := fun x => if x.val = 0 then gone else gzero

theorem countNormSq_delta0G {p : Nat} (hp : 0 < p) :
    countNormSq (delta0G p) = 1 := by
  unfold countNormSq
  rw [sumFinQ_congr _ (fun x : Fin p => if x = ⟨0, hp⟩ then (1 : Q) else 0) (fun x => by
    dsimp [delta0G]
    by_cases hx : x.val = 0
    · have hEq : x = ⟨0, hp⟩ := Fin.ext hx
      rw [if_pos hx, if_pos hEq]; simp [gone, gnorm]; decide
    · have hNe : x ≠ ⟨0, hp⟩ := fun e => hx (congrArg Fin.val e)
      rw [if_neg hx, if_neg hNe]; simp [gzero, gnorm]; decide)]
  exact sumFinQ_delta ⟨0, hp⟩ 1

theorem countNormSq_lapOp_delta0G {p : Nat} (hp : 5 ≤ p) :
    countNormSq (lapOp (by omega) 1 (delta0G p)) = (3 / 2) * powQ (natToQ p) 4 := by
  have hpPos : 0 < p := by omega
  have hpQ : natToQ p ≠ 0 := natToQ_ne_zero hpPos
  have hcoeff : lapCoeff p 1 = (natToQ p * natToQ p) / 2 := by
    unfold lapCoeff
    have h1 : (1 : Q) / natToQ p = (natToQ p)⁻¹ := by rw [Q.div_def, Q.one_mul]
    rw [h1]
    have h2 : (2 * (natToQ p)⁻¹ * (natToQ p)⁻¹) * ((natToQ p * natToQ p) / 2) = 1 := by
      have hne2 : (2 : Q) ≠ 0 := by decide
      calc (2 * (natToQ p)⁻¹ * (natToQ p)⁻¹) * ((natToQ p * natToQ p) / 2)
        _ = (2 * (2 : Q)⁻¹) * ((natToQ p)⁻¹ * natToQ p) * ((natToQ p)⁻¹ * natToQ p) := by
          rw [Q.div_def]; cring
        _ = 1 := by rw [Q.mul_inv_cancel 2 hne2, Q.inv_mul_cancel _ hpQ]; decide
    have hden : 2 * (natToQ p)⁻¹ * (natToQ p)⁻¹ ≠ 0 := by
      intro hz
      rw [hz, Q.zero_mul] at h2
      exact (by decide : (0 : Q) ≠ 1) h2
    calc 1 / (2 * (natToQ p)⁻¹ * (natToQ p)⁻¹)
      _ = (2 * (natToQ p)⁻¹ * (natToQ p)⁻¹)⁻¹ := by rw [Q.div_def, Q.one_mul]
      _ = (2 * (natToQ p)⁻¹ * (natToQ p)⁻¹)⁻¹ *
            ((2 * (natToQ p)⁻¹ * (natToQ p)⁻¹) * ((natToQ p * natToQ p) / 2)) := by
        rw [h2, Q.mul_one]
      _ = (natToQ p * natToQ p) / 2 := by
        rw [← Q.mul_assoc, Q.inv_mul_cancel _ hden, Q.one_mul]
  let i0 : Fin p := ⟨0, hpPos⟩
  let i1 : Fin p := ⟨1, by omega⟩
  let im : Fin p := ⟨p - 1, by omega⟩
  have hterm : ∀ x : Fin p,
      gnorm (lapOp hpPos 1 (delta0G p) x) =
        (if x = i0 then powQ (natToQ p) 4 else 0) +
        (if x = i1 then powQ (natToQ p) 4 / 4 else 0) +
        (if x = im then powQ (natToQ p) 4 / 4 else 0) := by
    intro x
    dsimp [lapOp, delta0G]
    rw [hcoeff]
    have hsR0 : (shiftR hpPos x).val = 0 ↔ x = im := by
      constructor
      · intro h
        apply Fin.ext
        dsimp [shiftR] at h
        dsimp [im]
        by_cases hx : x.val + 1 = p
        · omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
      · intro h; subst h; dsimp [shiftR, im]
        have h1 : p - 1 + 1 = p := by omega
        rw [h1, Nat.mod_self]
    have hsL0 : (shiftL hpPos x).val = 0 ↔ x = i1 := by
      constructor
      · intro h
        apply Fin.ext
        dsimp [shiftL] at h
        dsimp [i1]
        by_cases hx : x.val = 0
        · rw [hx, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at h; omega
        · have h1 : x.val + p - 1 = (x.val - 1) + p := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h; omega
      · intro h; subst h; dsimp [shiftL, i1]
        have h1 : 1 + p - 1 = p := by omega
        rw [h1, Nat.mod_self]
    have hx0 : x.val = 0 ↔ x = i0 := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    by_cases h0 : x = i0
    · subst h0
      have hne1 : i0 ≠ i1 := by intro e; have := congrArg Fin.val e; dsimp [i0, i1] at this; omega
      have hnem : i0 ≠ im := by intro e; have := congrArg Fin.val e; dsimp [i0, im] at this; omega
      rw [if_pos (hx0.mpr rfl), if_neg (fun h => hnem (hsR0.mp h)), if_neg (fun h => hne1 (hsL0.mp h)),
        if_pos rfl, if_neg hne1, if_neg hnem]
      have h2i : (2 : Q)⁻¹ * 2 = 1 := by decide
      simp only [gscale, gsub, gadd, gone, gzero, gnorm, powQ]
      calc (natToQ p * natToQ p / 2 * (2 * 1 - (0 + 0))) * (natToQ p * natToQ p / 2 * (2 * 1 - (0 + 0))) +
           (natToQ p * natToQ p / 2 * (2 * 0 - (0 + 0))) * (natToQ p * natToQ p / 2 * (2 * 0 - (0 + 0)))
        _ = ((2 : Q)⁻¹ * 2) * ((2 : Q)⁻¹ * 2) * (natToQ p * natToQ p * natToQ p * natToQ p) := by
          q_ac
        _ = 1 * natToQ p * natToQ p * natToQ p * natToQ p + 0 + 0 := by rw [h2i]; q_ac
    · by_cases h1 : x = i1
      · subst h1
        have hnem : i1 ≠ im := by intro e; have := congrArg Fin.val e; dsimp [i1, im] at this; omega
        rw [if_neg (fun h => h0 (hx0.mp h)), if_neg (fun h => hnem (hsR0.mp h)), if_pos (hsL0.mpr rfl),
          if_neg h0, if_pos rfl, if_neg hnem]
        have h4 : (2 : Q)⁻¹ * (2 : Q)⁻¹ = (4 : Q)⁻¹ := by decide
        simp only [gscale, gsub, gadd, gone, gzero, gnorm, powQ]
        calc (natToQ p * natToQ p / 2 * (2 * 0 - (0 + 1))) * (natToQ p * natToQ p / 2 * (2 * 0 - (0 + 1))) +
             (natToQ p * natToQ p / 2 * (2 * 0 - (0 + 0))) * (natToQ p * natToQ p / 2 * (2 * 0 - (0 + 0)))
          _ = ((2 : Q)⁻¹ * (2 : Q)⁻¹) * (natToQ p * natToQ p * natToQ p * natToQ p) := by
            q_expand; ac_rfl
          _ = 0 + 1 * natToQ p * natToQ p * natToQ p * natToQ p / 4 + 0 := by rw [h4]; q_expand; ac_rfl
      · by_cases hm : x = im
        · subst hm
          rw [if_neg (fun h => h0 (hx0.mp h)), if_pos (hsR0.mpr rfl), if_neg (fun h => h1 (hsL0.mp h)),
            if_neg h0, if_neg h1, if_pos rfl]
          have h4 : (2 : Q)⁻¹ * (2 : Q)⁻¹ = (4 : Q)⁻¹ := by decide
          simp only [gscale, gsub, gadd, gone, gzero, gnorm, powQ]
          calc (natToQ p * natToQ p / 2 * (2 * 0 - (1 + 0))) * (natToQ p * natToQ p / 2 * (2 * 0 - (1 + 0))) +
               (natToQ p * natToQ p / 2 * (2 * 0 - (0 + 0))) * (natToQ p * natToQ p / 2 * (2 * 0 - (0 + 0)))
            _ = ((2 : Q)⁻¹ * (2 : Q)⁻¹) * (natToQ p * natToQ p * natToQ p * natToQ p) := by
              q_expand; ac_rfl
            _ = 0 + 0 + 1 * natToQ p * natToQ p * natToQ p * natToQ p / 4 := by rw [h4]; q_expand; ac_rfl
        · rw [if_neg (fun h => h0 (hx0.mp h)), if_neg (fun h => hm (hsR0.mp h)),
            if_neg (fun h => h1 (hsL0.mp h)), if_neg h0, if_neg h1, if_neg hm]
          simp only [gscale, gsub, gadd, gone, gzero, gnorm]; cring
  unfold countNormSq
  rw [sumFinQ_congr _ _ hterm, sumFinQ_add, sumFinQ_add,
    sumFinQ_delta i0 _, sumFinQ_delta i1 _, sumFinQ_delta im _]
  have h32 : (1 : Q) + (4 : Q)⁻¹ + (4 : Q)⁻¹ = 3 / 2 := by decide
  calc powQ (natToQ p) 4 + powQ (natToQ p) 4 / 4 + powQ (natToQ p) 4 / 4
    _ = ((1 : Q) + (4 : Q)⁻¹ + (4 : Q)⁻¹) * powQ (natToQ p) 4 := by q_expand; ac_rfl
    _ = 3 / 2 * powQ (natToQ p) 4 := by rw [h32]

/-- Time slice `tau = 1 / (4 p^2)` for the rough site-mass negative on `delta_0`. -/
def roughTau (p : Nat) : Q := (4 * natToQ p * natToQ p)⁻¹

/-- `DER-15001` (3): Rough site-mass negative on `delta_0` (`L = 1, tau = 1/(4 p^2)`):
for every `p >= 5`, `||(U - I) delta_0||^2 <= 3/32`, Cayley site-0 mass `|(U delta_0)_0|^2 >= 29/32`,
and site-0 discrepancy against dense mass `1/p` is `>= 113/160` uniformly in `p >= 5`. -/
theorem der15001_rough_site0_discrepancy {p : Nat} (hp : 5 ≤ p) :
    countNormSq (vsubG (cayleyStep (by omega) 1 (roughTau p) (delta0G p)) (delta0G p)) ≤ 3 / 32 ∧
    (29 / 32 : Q) ≤ gnorm (cayleyStep (by omega) 1 (roughTau p) (delta0G p) ⟨0, by omega⟩) ∧
    (113 / 160 : Q) ≤ gnorm (cayleyStep (by omega) 1 (roughTau p) (delta0G p) ⟨0, by omega⟩) - (natToQ p)⁻¹ := by
  have hpPos : 0 < p := by omega
  have hpQ : natToQ p ≠ 0 := natToQ_ne_zero hpPos
  let tau : Q := roughTau p
  let u : VecN p := cayleyStep hpPos 1 tau (delta0G p)
  change countNormSq (vsubG u (delta0G p)) ≤ 3 / 32 ∧
    (29 / 32 : Q) ≤ gnorm (u ⟨0, hpPos⟩) ∧
    (113 / 160 : Q) ≤ gnorm (u ⟨0, hpPos⟩) - (natToQ p)⁻¹
  -- Exact identity `U psi - psi = -2 * A (I + A)^{-1} psi = -i tau (I + A)^{-1} (H_p psi)`:
  have hdiff : vsubG u (delta0G p) =
      vscaleG ⟨0, -tau⟩ (cayleyResolventOp hpPos 1 tau (lapOp hpPos 1 (delta0G p))) := by
    have h1 : vsubG u (delta0G p) =
        vscaleG ⟨-2, 0⟩ (cayleyGenOp hpPos 1 tau (cayleyResolventOp hpPos 1 tau (delta0G p))) := by
      dsimp [u]
      rw [cayleyStep_eq_sub_resolvent]
      have hres := cayleyResolvent_right hpPos 1 tau (delta0G p)
      funext x
      have hx := congrFun hres x
      dsimp [vsubG, vaddG, vscaleG] at hx ⊢
      rw [← hx]
      simp only [gsub, gadd, gmul]
      apply gaussian_ext <;> cring
    rw [h1, ← lapOp_comm_resolvent hpPos 1 tau (delta0G p)]
    funext x
    dsimp [vscaleG, cayleyGenOp, gscale]
    simp only [gmul]
    have h2i : (2 : Q) * (2 : Q)⁻¹ = 1 := by decide
    let w := lapOp hpPos 1 (cayleyResolventOp hpPos 1 tau (delta0G p)) x
    apply gaussian_ext <;> dsimp only
    · change -2 * (0 * w.re - tau / 2 * w.im) - 0 * (0 * w.im + tau / 2 * w.re) = 0 * w.re - -tau * w.im
      calc -2 * (0 * w.re - tau / 2 * w.im) - 0 * (0 * w.im + tau / 2 * w.re)
        _ = (2 * (2 : Q)⁻¹) * tau * w.im := by q_ac
        _ = 0 * w.re - -tau * w.im := by rw [h2i]; q_ac
    · change -2 * (0 * w.im + tau / 2 * w.re) + 0 * (0 * w.re - tau / 2 * w.im) = 0 * w.im + -tau * w.re
      calc -2 * (0 * w.im + tau / 2 * w.re) + 0 * (0 * w.re - tau / 2 * w.im)
        _ = -(2 * (2 : Q)⁻¹) * tau * w.re := by q_ac
        _ = 0 * w.im + -tau * w.re := by rw [h2i]; q_ac
  have hdiffBound : countNormSq (vsubG u (delta0G p)) ≤ 3 / 32 := by
    rw [hdiff]
    have hsc : countNormSq (vscaleG ⟨0, -tau⟩ (cayleyResolventOp hpPos 1 tau (lapOp hpPos 1 (delta0G p)))) =
        gnorm ⟨0, -tau⟩ * countNormSq (cayleyResolventOp hpPos 1 tau (lapOp hpPos 1 (delta0G p))) := by
      unfold countNormSq vscaleG
      rw [sumFinQ_congr _ _ (fun x => gnorm_mul _ _), sumFinQ_mul_left]
    rw [hsc]
    have hgn : gnorm ⟨0, -tau⟩ = tau * tau := by simp only [gnorm]; cring
    rw [hgn]
    have htau2 : 0 ≤ tau * tau := rat_square_nonnegative tau
    have hcontr := resolvent_contraction_count hpPos 1 tau (lapOp hpPos 1 (delta0G p))
    have hle := q_mul_le_mul_of_nonneg_left htau2 hcontr
    rw [countNormSq_lapOp_delta0G hp] at hle
    have hEq : tau * tau * ((3 / 2) * powQ (natToQ p) 4) = 3 / 32 := by
      dsimp [tau, powQ]
      have h4 : (4 : Q) ≠ 0 := by decide
      have hprod : (4 * natToQ p * natToQ p) ≠ 0 := by
        intro hz
        have h1 : 4 * (natToQ p * natToQ p) = 0 := by rw [← Q.mul_assoc]; exact hz
        have h2 := Q.mul_eq_zero.mp h1
        cases h2 with
        | inl h => exact h4 h
        | inr h =>
          cases Q.mul_eq_zero.mp h with
          | inl hp0 => exact hpQ hp0
          | inr hp0 => exact hpQ hp0
      have hinv : (4 * natToQ p * natToQ p)⁻¹ * (4 * natToQ p * natToQ p) = 1 :=
        Q.inv_mul_cancel _ hprod
      have h332 : (3 / 2 : Q) = (3 / 32) * (4 * 4) := by decide
      calc (4 * natToQ p * natToQ p)⁻¹ * (4 * natToQ p * natToQ p)⁻¹ *
            ((3 / 2) * (1 * natToQ p * natToQ p * natToQ p * natToQ p))
        _ = (3 / 32) * (((4 * natToQ p * natToQ p)⁻¹ * (4 * natToQ p * natToQ p)) *
                        ((4 * natToQ p * natToQ p)⁻¹ * (4 * natToQ p * natToQ p))) := by
          rw [h332]; q_expand; ac_rfl
        _ = 3 / 32 := by rw [hinv, Q.one_mul, Q.mul_one]
    rw [hEq] at hle
    exact hle
  -- Site-0 lower bound: `1 - |u 0|^2 = sum_{x != 0} |u x|^2 <= countNormSq (u - delta_0) <= 3/32`:
  have hsite0 : (29 / 32 : Q) ≤ gnorm (u ⟨0, hpPos⟩) := by
    have hnormU : countNormSq u = 1 := by
      dsimp [u]
      rw [cayley_countNormSq_preserving, countNormSq_delta0G hpPos]
    have hsub : countNormSq u - gnorm (u ⟨0, hpPos⟩) ≤ countNormSq (vsubG u (delta0G p)) := by
      have hsplit : countNormSq u - gnorm (u ⟨0, hpPos⟩) =
          sumFinQ (fun x : Fin p => if x = ⟨0, hpPos⟩ then (0 : Q) else gnorm (u x)) := by
        have hadd : sumFinQ (fun x : Fin p => if x = ⟨0, hpPos⟩ then gnorm (u ⟨0, hpPos⟩) else 0) +
            sumFinQ (fun x : Fin p => if x = ⟨0, hpPos⟩ then (0 : Q) else gnorm (u x)) =
            countNormSq u := by
          rw [← sumFinQ_add]
          unfold countNormSq
          apply sumFinQ_congr; intro x
          by_cases hx : x = ⟨0, hpPos⟩
          · subst hx; simp [Q.add_zero]
          · simp [hx, Q.zero_add]
        rw [sumFinQ_delta ⟨0, hpPos⟩ _] at hadd
        rw [← hadd]; cring
      rw [hsplit]
      unfold countNormSq
      apply sumFinQ_le_sumFinQ; intro x
      by_cases hx : x = ⟨0, hpPos⟩
      · rw [if_pos hx]; exact gnorm_nonnegative _
      · rw [if_neg hx]
        have hx0 : x.val ≠ 0 := fun h => hx (Fin.ext h)
        dsimp [vsubG, delta0G]
        rw [if_neg hx0]
        have hsub0 : gsub (u x) gzero = u x := by
          simp only [gsub, gzero]; apply gaussian_ext <;> cring
        rw [hsub0]
        exact ConstructiveRationalHost.le_refl _
    rw [hnormU] at hsub
    have htrans := ConstructiveRationalHost.le_trans hsub hdiffBound
    have h1 := (Q.le_iff_sub_nonneg _ _).mp htrans
    apply (Q.le_iff_sub_nonneg _ _).mpr
    have heq : gnorm (u ⟨0, hpPos⟩) - 29 / 32 = 3 / 32 - (1 - gnorm (u ⟨0, hpPos⟩)) := by
      have h29 : (3 / 32 : Q) - 1 = -(29 / 32) := by decide
      calc gnorm (u ⟨0, hpPos⟩) - 29 / 32 = gnorm (u ⟨0, hpPos⟩) + -(29 / 32) := Q.sub_eq_add_neg _ _
        _ = gnorm (u ⟨0, hpPos⟩) + (3 / 32 - 1) := by rw [h29]
        _ = 3 / 32 - (1 - gnorm (u ⟨0, hpPos⟩)) := by q_expand; ac_rfl
    rw [heq]; exact h1
  have hinv5 : (natToQ p)⁻¹ ≤ (1 / 5 : Q) := by
    have h5le : (5 : Q) ≤ natToQ p := natToQ_le_natToQ hp
    have h5pos : (0 : Q) < 5 := by decide
    have hpPosQ : (0 : Q) < natToQ p := natToQ_pos hpPos
    have hinvP : (0 : Q) < (natToQ p)⁻¹ := ConstructiveOrderedField.inv_pos hpPosQ
    have hinv5pos : (0 : Q) < (5 : Q)⁻¹ := ConstructiveOrderedField.inv_pos h5pos
    have h1 := q_mul_le_mul_of_nonneg_left (Lean.Grind.Preorder.le_of_lt hinvP) h5le
    rw [Q.inv_mul_cancel _ hpQ] at h1
    have h2 := q_mul_le_mul_of_nonneg_right (Lean.Grind.Preorder.le_of_lt hinv5pos) h1
    have h3 : (natToQ p)⁻¹ * 5 * (5 : Q)⁻¹ = (natToQ p)⁻¹ := by
      rw [Q.mul_assoc, Q.mul_inv_cancel 5 (by decide : (5 : Q) ≠ 0), Q.mul_one]
    have h4 : (1 : Q) * (5 : Q)⁻¹ = 1 / 5 := by rw [Q.div_def]
    rw [h3, h4] at h2
    exact h2
  have hdisc : (113 / 160 : Q) ≤ gnorm (u ⟨0, hpPos⟩) - (natToQ p)⁻¹ := by
    have h1 := (Q.le_iff_sub_nonneg _ _).mp hsite0
    have h2 := (Q.le_iff_sub_nonneg _ _).mp hinv5
    apply (Q.le_iff_sub_nonneg _ _).mpr
    have heq : (gnorm (u ⟨0, hpPos⟩) - (natToQ p)⁻¹) - 113 / 160 =
        (gnorm (u ⟨0, hpPos⟩) - 29 / 32) + (1 / 5 - (natToQ p)⁻¹) := by
      have h113 : -(113 / 160 : Q) = -(29 / 32) + 1 / 5 := by decide
      calc (gnorm (u ⟨0, hpPos⟩) - (natToQ p)⁻¹) - 113 / 160
        _ = gnorm (u ⟨0, hpPos⟩) + -(natToQ p)⁻¹ + -(113 / 160) := by q_ac
        _ = gnorm (u ⟨0, hpPos⟩) + -(natToQ p)⁻¹ + (-(29 / 32) + 1 / 5) := by rw [h113]
        _ = (gnorm (u ⟨0, hpPos⟩) - 29 / 32) + (1 / 5 - (natToQ p)⁻¹) := by q_ac
    rw [heq]
    exact Q.add_nonneg h1 h2
  exact ⟨hdiffBound, hsite0, hdisc⟩

/-! ### `DER-15001` (4): Generic Ordered-Field Complex Arithmetic, Constructive Quadratic Extensions,
Smooth Two-Mode Positive vs Fixed-Time Negative, and Concrete `p = 5` Inhabitation -/

section GenericOrderedField

open Lean.Grind Std WitnessedDifference.ConstructiveOrderedField
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F] [DecidableLE F]

def natToF (F : Type) [Field F] (n : Nat) : F :=
  OfNat.ofNat n

theorem natToF_zero (F : Type) [Field F] : natToF F 0 = 0 := rfl

theorem natToF_succ (F : Type) [Field F] (n : Nat) : natToF F (n + 1) = natToF F n + 1 :=
  Semiring.ofNat_succ n

def powF {F : Type} [Field F] (x : F) : Nat → F
  | 0 => 1
  | n + 1 => powF x n * x

theorem f_mul_eq_zero {a b : F} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 := congrArg (fun t => a⁻¹ * t) h
    have hL : a⁻¹ * (a * b) = b := by
      rw [← Semiring.mul_assoc, CommRing.mul_comm a⁻¹, Field.mul_inv_cancel ha, Semiring.one_mul]
    rw [hL, Semiring.mul_zero] at h1
    exact h1

theorem f_add_le_add {a b c d : F} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have h1' := OrderedAdd.add_le_left h1 c
  have h2' := OrderedAdd.add_le_left h2 b
  rw [Semiring.add_comm c b, Semiring.add_comm d b] at h2'
  exact Std.IsPreorder.le_trans _ _ _ h1' h2'

theorem f_add_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := f_add_le_add ha hb
  rw [AddCommMonoid.add_zero] at h
  exact h

theorem f_add_pos_of_pos_of_nonneg {a b : F} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h1 : a ≤ a + b := by
    have h := f_add_le_add (Std.IsPreorder.le_refl a) hb
    rw [AddCommMonoid.add_zero] at h; exact h
  exact Preorder.lt_of_lt_of_le ha h1

theorem f_sq_nonneg (x : F) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact mul_nonneg hx hx
  · exact mul_nonneg_of_nonpos_of_nonpos (Preorder.le_of_lt (lt_of_not_le hx)) (Preorder.le_of_lt (lt_of_not_le hx))

theorem f_sq_pos {x : F} (hx : x ≠ 0) : 0 < x * x := by
  by_cases h : 0 ≤ x
  · have hpos : 0 < x := ConstructiveOrderedField.lt_of_le_of_ne h hx.symm
    exact OrderedRing.mul_pos hpos hpos
  · have hneg : x < 0 := lt_of_not_le h
    have hpos : 0 < -x := OrderedAdd.neg_pos_iff.mpr hneg
    have hprod := OrderedRing.mul_pos hpos hpos
    have heq : (-x) * (-x) = x * x := by cring
    rw [heq] at hprod; exact hprod

theorem f_le_of_sq_le_sq {a b : F} (_ha : 0 ≤ a) (hb : 0 ≤ b) (hsq : a * a ≤ b * b) : a ≤ b := by
  by_cases hba : a ≤ b
  · exact hba
  · have hlt : b < a := lt_of_not_le hba
    have hpos1 : 0 < a - b := OrderedAdd.sub_pos_iff.mpr hlt
    have hpos2 : 0 < a + b := f_add_pos_of_pos_of_nonneg (Preorder.lt_of_le_of_lt hb hlt) hb
    have hprod : 0 < (a - b) * (a + b) := OrderedRing.mul_pos hpos1 hpos2
    have hdiff : (a - b) * (a + b) = a * a - b * b := by cring
    rw [hdiff] at hprod
    have hlt2 : b * b < a * a := OrderedAdd.sub_pos_iff.mp hprod
    exact False.elim (not_lt_of_le hsq hlt2)

theorem f_le_of_mul_le_mul_left {c a b : F} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  have hinv := Preorder.le_of_lt (inv_pos hc)
  have h1 := mul_le_left h hinv
  have hne : c ≠ 0 := Preorder.ne_of_gt hc
  have hL : c⁻¹ * (c * a) = a := by rw [← Semiring.mul_assoc, CommRing.mul_comm c⁻¹, Field.mul_inv_cancel hne, Semiring.one_mul]
  have hR : c⁻¹ * (c * b) = b := by rw [← Semiring.mul_assoc, CommRing.mul_comm c⁻¹, Field.mul_inv_cancel hne, Semiring.one_mul]
  rw [hL, hR] at h1
  exact h1

theorem f_le_of_mul_le_mul_right {c a b : F} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  apply f_le_of_mul_le_mul_left hc
  rw [CommRing.mul_comm c a, CommRing.mul_comm c b]
  exact h

theorem f_div_le_div_of_nonneg {a b c : F} (hc : 0 < c) (hab : a ≤ b) : a / c ≤ b / c := by
  simp only [Field.div_eq_mul_inv]
  exact mul_le_right hab (Preorder.le_of_lt (inv_pos hc))

theorem f_le_div_iff {a b c : F} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  have hne : c ≠ 0 := Preorder.ne_of_gt hc
  constructor
  · intro h
    have h1 := mul_le_right h (Preorder.le_of_lt hc)
    have hR : b / c * c = b := by
      rw [Field.div_eq_mul_inv, Semiring.mul_assoc, CommRing.mul_comm c⁻¹, Field.mul_inv_cancel hne, Semiring.mul_one]
    rw [hR] at h1; exact h1
  · intro h
    have h1 := f_div_le_div_of_nonneg hc h
    have hL : a * c / c = a := by
      rw [Field.div_eq_mul_inv, Semiring.mul_assoc, Field.mul_inv_cancel hne, Semiring.mul_one]
    rw [hL] at h1; exact h1

theorem f_div_le_iff {a b c : F} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  have hne : c ≠ 0 := Preorder.ne_of_gt hc
  constructor
  · intro h
    have h1 := mul_le_right h (Preorder.le_of_lt hc)
    have hL : a / c * c = a := by
      rw [Field.div_eq_mul_inv, Semiring.mul_assoc, CommRing.mul_comm c⁻¹, Field.mul_inv_cancel hne, Semiring.mul_one]
    rw [hL] at h1; exact h1
  · intro h
    have h1 := f_div_le_div_of_nonneg hc h
    have hR : b * c / c = b := by
      rw [Field.div_eq_mul_inv, Semiring.mul_assoc, Field.mul_inv_cancel hne, Semiring.mul_one]
    rw [hR] at h1; exact h1

theorem natToF_pos {n : Nat} (hn : 0 < n) : (0 : F) < natToF F n := by
  induction n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ k ih =>
    cases k with
    | zero =>
      rw [natToF_succ, natToF_zero, AddCommMonoid.zero_add]
      exact OrderedRing.zero_lt_one
    | succ k =>
      rw [natToF_succ]
      have hk := ih (Nat.succ_pos k)
      exact f_add_pos_of_pos_of_nonneg hk (Preorder.le_of_lt OrderedRing.zero_lt_one)

theorem natToF_nonneg (n : Nat) : (0 : F) ≤ natToF F n := by
  cases n with
  | zero => rw [natToF_zero]; exact Std.IsPreorder.le_refl 0
  | succ k => exact Preorder.le_of_lt (natToF_pos (Nat.succ_pos k))

theorem natToF_add (m n : Nat) : natToF F (m + n) = natToF F m + natToF F n := by
  induction n with
  | zero => rw [Nat.add_zero, natToF_zero, AddCommMonoid.add_zero]
  | succ n ih =>
    change natToF F ((m + n) + 1) = natToF F m + natToF F (n + 1)
    rw [natToF_succ, natToF_succ, ih, Semiring.add_assoc]

theorem natToF_mul (m n : Nat) : natToF F (m * n) = natToF F m * natToF F n := by
  induction n with
  | zero => rw [Nat.mul_zero, natToF_zero, Semiring.mul_zero]
  | succ n ih =>
    rw [Nat.mul_succ, natToF_add, natToF_succ, ih]
    cring

theorem natToF_le {m n : Nat} (h : m ≤ n) : natToF F m ≤ natToF F n := by
  have heq : n = m + (n - m) := (Nat.add_sub_of_le h).symm
  rw [heq, natToF_add]
  have h0 := f_add_le_add (Std.IsPreorder.le_refl (natToF F m)) (natToF_nonneg (F := F) (n - m))
  rw [AddCommMonoid.add_zero] at h0; exact h0

theorem f_ofNat_eq_natToF (n : Nat) : (OfNat.ofNat n : F) = natToF F n := rfl

theorem f_two_pos : (0 : F) < 2 := natToF_pos (by decide)
theorem f_four_pos : (0 : F) < 4 := natToF_pos (by decide)

/-! #### Complex Pairs `ComplexOf F` over Any Linearly Ordered Field `F` -/

structure ComplexOf (F : Type) where
  re : F
  im : F

theorem complexOf_ext {x y : ComplexOf F} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp only at h1 h2; subst h1; subst h2; rfl

def czeroF : ComplexOf F := ⟨0, 0⟩
def coneF : ComplexOf F := ⟨1, 0⟩
def ciF : ComplexOf F := ⟨0, 1⟩
def cofF (r : F) : ComplexOf F := ⟨r, 0⟩

def caddF (x y : ComplexOf F) : ComplexOf F := ⟨x.re + y.re, x.im + y.im⟩
def cnegF (x : ComplexOf F) : ComplexOf F := ⟨-x.re, -x.im⟩
def csubF (x y : ComplexOf F) : ComplexOf F := ⟨x.re - y.re, x.im - y.im⟩
def cmulF (x y : ComplexOf F) : ComplexOf F := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def cscaleF (r : F) (x : ComplexOf F) : ComplexOf F := ⟨r * x.re, r * x.im⟩
def cconjF (x : ComplexOf F) : ComplexOf F := ⟨x.re, -x.im⟩
def cnormF (x : ComplexOf F) : F := x.re * x.re + x.im * x.im
def cinvF (x : ComplexOf F) : ComplexOf F := ⟨x.re / cnormF x, -x.im / cnormF x⟩

def cpowF (x : ComplexOf F) : Nat → ComplexOf F
  | 0 => coneF
  | n + 1 => cmulF (cpowF x n) x

theorem cnormF_nonneg (x : ComplexOf F) : 0 ≤ cnormF x :=
  f_add_nonneg (f_sq_nonneg x.re) (f_sq_nonneg x.im)

theorem cnormF_pos_of_ne_zero {x : ComplexOf F} (hx : x ≠ czeroF) : 0 < cnormF x := by
  by_cases hr : x.re = 0
  · have hi : x.im ≠ 0 := by
      intro h; apply hx; exact complexOf_ext hr h
    have hp := f_sq_pos hi
    simp only [cnormF, hr, Semiring.zero_mul, AddCommMonoid.zero_add]
    exact hp
  · exact f_add_pos_of_pos_of_nonneg (f_sq_pos hr) (f_sq_nonneg x.im)

theorem cnormF_mul (x y : ComplexOf F) : cnormF (cmulF x y) = cnormF x * cnormF y := by
  simp only [cnormF, cmulF]; cring

theorem cnormF_conj (x : ComplexOf F) : cnormF (cconjF x) = cnormF x := by
  simp only [cnormF, cconjF]; cring

theorem cnormF_pow (x : ComplexOf F) (n : Nat) : cnormF (cpowF x n) = powF (cnormF x) n := by
  induction n with
  | zero => simp only [cpowF, coneF, cnormF, powF]; cring
  | succ n ih => rw [cpowF, cnormF_mul, ih, powF]

theorem cnormF_pow_unit {x : ComplexOf F} (hx : cnormF x = 1) (n : Nat) :
    cnormF (cpowF x n) = 1 := by
  rw [cnormF_pow, hx]
  induction n with
  | zero => rfl
  | succ n ih => rw [powF, ih, Semiring.mul_one]

theorem cmulF_assoc (a b c : ComplexOf F) : cmulF (cmulF a b) c = cmulF a (cmulF b c) := by
  simp only [cmulF]; apply complexOf_ext <;> cring

theorem cmulF_comm (a b : ComplexOf F) : cmulF a b = cmulF b a := by
  simp only [cmulF]; apply complexOf_ext <;> cring

theorem caddF_assoc (a b c : ComplexOf F) : caddF (caddF a b) c = caddF a (caddF b c) := by
  simp only [caddF]; apply complexOf_ext <;> cring

theorem caddF_comm (a b : ComplexOf F) : caddF a b = caddF b a := by
  simp only [caddF]; apply complexOf_ext <;> cring

theorem caddF_zero (a : ComplexOf F) : caddF a czeroF = a := by
  simp only [caddF, czeroF]; apply complexOf_ext <;> cring

theorem czeroF_add (a : ComplexOf F) : caddF czeroF a = a := by
  simp only [caddF, czeroF]; apply complexOf_ext <;> cring

theorem cmulF_add (a b c : ComplexOf F) : cmulF a (caddF b c) = caddF (cmulF a b) (cmulF a c) := by
  simp only [cmulF, caddF]; apply complexOf_ext <;> cring

theorem cmulF_sub (a b c : ComplexOf F) : cmulF a (csubF b c) = csubF (cmulF a b) (cmulF a c) := by
  simp only [cmulF, csubF]; apply complexOf_ext <;> cring

theorem cmulF_one (a : ComplexOf F) : cmulF a coneF = a := by
  simp only [cmulF, coneF]; apply complexOf_ext <;> cring

theorem coneF_mul (a : ComplexOf F) : cmulF coneF a = a := by
  simp only [cmulF, coneF]; apply complexOf_ext <;> cring

theorem cmulF_zero (a : ComplexOf F) : cmulF a czeroF = czeroF := by
  simp only [cmulF, czeroF]; apply complexOf_ext <;> cring

theorem cmulF_cinvF_cancel {x : ComplexOf F} (hx : x ≠ czeroF) : cmulF x (cinvF x) = coneF := by
  have hn : cnormF x ≠ 0 := Preorder.ne_of_gt (cnormF_pos_of_ne_zero hx)
  simp only [cmulF, cinvF, coneF, Field.div_eq_mul_inv]
  apply complexOf_ext
  · have h1 : x.re * (x.re * (cnormF x)⁻¹) - x.im * (-x.im * (cnormF x)⁻¹) = cnormF x * (cnormF x)⁻¹ := by
      simp only [cnormF]; cring
    rw [h1, Field.mul_inv_cancel hn]
  · cring

theorem cpowF_add (x : ComplexOf F) (m n : Nat) :
    cpowF x (m + n) = cmulF (cpowF x m) (cpowF x n) := by
  induction n with
  | zero => rw [Nat.add_zero, cpowF, cmulF_one]
  | succ n ih => rw [Nat.add_succ, cpowF, ih, cpowF, cmulF_assoc]

theorem cpowF_mul (x : ComplexOf F) (m n : Nat) :
    cpowF x (m * n) = cpowF (cpowF x m) n := by
  induction n with
  | zero => rw [Nat.mul_zero, cpowF, cpowF]
  | succ n ih => rw [Nat.mul_succ, cpowF_add, ih, cpowF]

theorem cnormF_add_le_two_sum (a b : ComplexOf F) :
    cnormF (caddF a b) ≤ 2 * cnormF a + 2 * cnormF b := by
  have hdiff : (2 * cnormF a + 2 * cnormF b) - cnormF (caddF a b) = cnormF (csubF a b) := by
    have hpar : ∀ u v : F, (u - v) * (u - v) + (u + v) * (u + v) = 2 * (u * u) + 2 * (v * v) :=
      fun u v => by cring
    apply f_eq_of_add_right (cnormF (caddF a b))
    rw [Ring.sub_eq_add_neg, Semiring.add_assoc, AddCommGroup.neg_add_cancel, Semiring.add_zero]
    simp only [cnormF, caddF, csubF]
    calc 2 * (a.re * a.re + a.im * a.im) + 2 * (b.re * b.re + b.im * b.im)
      _ = (2 * (a.re * a.re) + 2 * (b.re * b.re)) + (2 * (a.im * a.im) + 2 * (b.im * b.im)) := by
        f_expand; ac_rfl
      _ = ((a.re - b.re) * (a.re - b.re) + (a.re + b.re) * (a.re + b.re)) +
          ((a.im - b.im) * (a.im - b.im) + (a.im + b.im) * (a.im + b.im)) := by
        rw [hpar a.re b.re, hpar a.im b.im]
      _ = ((a.re - b.re) * (a.re - b.re) + (a.im - b.im) * (a.im - b.im)) +
          ((a.re + b.re) * (a.re + b.re) + (a.im + b.im) * (a.im + b.im)) := by
        ac_rfl
  exact OrderedAdd.sub_nonneg_iff.mp (hdiff ▸ cnormF_nonneg (csubF a b))

/-- Finite sums over `F` and `ComplexOf F`. -/
def sumFinF {N : Nat} (f : Fin N → F) : F := sumFin (0 : F) (· + ·) f
def sumFinCF {N : Nat} (f : Fin N → ComplexOf F) : ComplexOf F := sumFin (czeroF (F := F)) caddF f

theorem sumFinF_congr {N : Nat} (f g : Fin N → F) (h : ∀ i, f i = g i) : sumFinF f = sumFinF g :=
  sumFin_congr 0 (· + ·) f g h

theorem sumFinF_succ {N : Nat} (f : Fin (N + 1) → F) :
    sumFinF f = sumFinF (fun i : Fin N => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨N, Nat.lt_succ_self N⟩ :=
  sumFin_succ (0 : F) (· + ·) f

theorem sumFinCF_congr {N : Nat} (f g : Fin N → ComplexOf F) (h : ∀ i, f i = g i) :
    sumFinCF f = sumFinCF g :=
  sumFin_congr (czeroF (F := F)) caddF f g h

theorem sumFinCF_add {N : Nat} (f g : Fin N → ComplexOf F) :
    sumFinCF (fun i => caddF (f i) (g i)) = caddF (sumFinCF f) (sumFinCF g) :=
  sumFin_add (czeroF (F := F)) caddF caddF_assoc caddF_comm (caddF_zero czeroF) f g

theorem sumFinCF_succ {N : Nat} (f : Fin (N + 1) → ComplexOf F) :
    sumFinCF f = caddF (sumFinCF (fun i : Fin N => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                       (f ⟨N, Nat.lt_succ_self N⟩) :=
  sumFin_succ (czeroF (F := F)) caddF f

theorem sumFinCF_re {N : Nat} (f : Fin N → ComplexOf F) :
    (sumFinCF f).re = sumFinF (fun i => (f i).re) :=
  sumFin_hom czeroF caddF 0 (· + ·) ComplexOf.re rfl (fun _ _ => rfl) f

theorem sumFinCF_im {N : Nat} (f : Fin N → ComplexOf F) :
    (sumFinCF f).im = sumFinF (fun i => (f i).im) :=
  sumFin_hom czeroF caddF 0 (· + ·) ComplexOf.im rfl (fun _ _ => rfl) f

theorem sumFinCF_mul_left {N : Nat} (c : ComplexOf F) (f : Fin N → ComplexOf F) :
    sumFinCF (fun i => cmulF c (f i)) = cmulF c (sumFinCF f) :=
  (sumFin_hom czeroF caddF czeroF caddF (cmulF c) (cmulF_zero c) (cmulF_add c) f).symm

theorem sumFinF_add {N : Nat} (f g : Fin N → F) :
    sumFinF (fun i => f i + g i) = sumFinF f + sumFinF g :=
  sumFin_add 0 (· + ·) Semiring.add_assoc Semiring.add_comm (AddCommMonoid.add_zero 0) f g

theorem sumFinF_mul_left {N : Nat} (c : F) (f : Fin N → F) :
    sumFinF (fun i => c * f i) = c * sumFinF f :=
  (sumFin_hom 0 (· + ·) 0 (· + ·) (fun x => c * x) (Semiring.mul_zero c) (Semiring.left_distrib c) f).symm

theorem sumFinF_nonneg {N : Nat} (f : Fin N → F) (h : ∀ i, 0 ≤ f i) : 0 ≤ sumFinF f := by
  induction N with
  | zero => exact Std.IsPreorder.le_refl 0
  | succ k ih =>
    rw [sumFinF_succ]
    exact f_add_nonneg (ih _ (fun i => h _)) (h _)

theorem sumFinF_le_sumFinF {N : Nat} (f g : Fin N → F) (h : ∀ i, f i ≤ g i) :
    sumFinF f ≤ sumFinF g := by
  induction N with
  | zero => exact Std.IsPreorder.le_refl 0
  | succ k ih =>
    rw [sumFinF_succ, sumFinF_succ]
    exact f_add_le_add (ih _ _ (fun i => h _)) (h _)

theorem sumFinF_const {N : Nat} (c : F) : sumFinF (fun _ : Fin N => c) = natToF F N * c := by
  induction N with
  | zero => simp only [sumFinF, sumFin, sumFinAux, natToF_zero, Semiring.zero_mul]
  | succ k ih =>
    rw [sumFinF_succ, ih, natToF_succ]
    cring

/-- Exact finite Cauchy-Schwarz in `F`: `(sum_{i < N} a_i)^2 <= N * sum_{i < N} a_i^2`. -/
theorem sumFinF_sq_le_mul_sum_sq {N : Nat} (a : Fin N → F) :
    sumFinF a * sumFinF a ≤ natToF F N * sumFinF (fun i => a i * a i) := by
  induction N with
  | zero =>
    simp only [sumFinF, sumFin, sumFinAux, natToF_zero, Semiring.zero_mul]
    exact Std.IsPreorder.le_refl 0
  | succ k ih =>
    rw [sumFinF_succ, sumFinF_succ]
    let f' : Fin k → F := fun i => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let S := sumFinF f'
    let Qs := sumFinF (fun i => f' i * f' i)
    let x := a ⟨k, Nat.lt_succ_self k⟩
    have hih : S * S ≤ natToF F k * Qs := ih f'
    have hcross : 0 ≤ sumFinF (fun i : Fin k => (f' i - x) * (f' i - x)) :=
      sumFinF_nonneg _ (fun i => f_sq_nonneg _)
    have hexp : sumFinF (fun i : Fin k => (f' i - x) * (f' i - x)) =
        Qs - 2 * x * S + natToF F k * (x * x) := by
      have hterm : ∀ i : Fin k, (f' i - x) * (f' i - x) = f' i * f' i + (-2 * x) * f' i + x * x := by
        intro i
        f_expand
        simp only [f_two_mul, f_mul_two, Semiring.left_distrib, Semiring.right_distrib,
          Ring.mul_neg, Ring.neg_mul, AddCommGroup.neg_add, AddCommGroup.neg_neg]
        f_ac
      rw [sumFinF_congr _ _ hterm, sumFinF_add, sumFinF_add, sumFinF_mul_left, sumFinF_const]
      dsimp [S, Qs]; f_ac
    rw [hexp] at hcross
    have hdiff : natToF F (k + 1) * (Qs + x * x) - (S + x) * (S + x) =
        (natToF F k * Qs - S * S) + (Qs - 2 * x * S + natToF F k * (x * x)) := by
      rw [natToF_succ]
      have h1 : (natToF F k + 1) * (Qs + x * x) = natToF F k * Qs + natToF F k * (x * x) + Qs + x * x := by f_ac
      have h2 : (S + x) * (S + x) = S * S + 2 * x * S + x * x := by
        rw [f_two_mul]; f_ac
      have hrearr : ∀ a1 a2 a3 a4 b1 b2 : F,
          (a1 + a2 + a3 + a4) - (b1 + b2 + a4) = (a1 - b1) + (a3 - b2 + a2) := by
        intro a1 a2 a3 a4 b1 b2
        calc (a1 + a2 + a3 + a4) - (b1 + b2 + a4)
          _ = (a4 + -a4) + ((a1 + -b1) + (a3 + -b2 + a2)) := by
            rw [Ring.sub_eq_add_neg, AddCommGroup.neg_add, AddCommGroup.neg_add]; ac_rfl
          _ = (a1 - b1) + (a3 - b2 + a2) := by
            rw [AddCommGroup.add_neg_cancel, AddCommMonoid.zero_add, ← Ring.sub_eq_add_neg, ← Ring.sub_eq_add_neg]
      rw [h1, h2]
      exact hrearr (natToF F k * Qs) (natToF F k * (x * x)) Qs (x * x) (S * S) (2 * x * S)
    apply OrderedAdd.sub_nonneg_iff.mp
    rw [hdiff]
    exact f_add_nonneg (OrderedAdd.sub_nonneg_iff.mpr hih) hcross

theorem cnormF_sumFinCF_le {N : Nat} (v : Fin N → ComplexOf F) :
    cnormF (sumFinCF v) ≤ natToF F N * sumFinF (fun i => cnormF (v i)) := by
  unfold cnormF
  rw [sumFinCF_re, sumFinCF_im, sumFinF_add, Semiring.left_distrib]
  exact f_add_le_add (sumFinF_sq_le_mul_sum_sq (fun i => (v i).re))
                     (sumFinF_sq_le_mul_sum_sq (fun i => (v i).im))

/-! #### 1-Mode Cayley Multiplier and Zero-Sqrt Telescoping Bound over Any Ordered Field `F` -/

def cayley1F (a : F) : ComplexOf F := cmulF ⟨2, -a⟩ (cinvF ⟨2, a⟩)

theorem cayley1F_denom_ne_zero (a : F) : (⟨2, a⟩ : ComplexOf F) ≠ czeroF := by
  intro h
  have hre : (2 : F) = 0 := congrArg ComplexOf.re h
  exact Preorder.ne_of_gt (f_two_pos (F := F)) hre

theorem cayley1F_norm_one (a : F) : cnormF (cayley1F a) = 1 := by
  have hne := cayley1F_denom_ne_zero a
  have hpos := cnormF_pos_of_ne_zero hne
  have hn : cnormF ⟨2, a⟩ ≠ 0 := Preorder.ne_of_gt hpos
  have h1 : cmulF ⟨2, a⟩ (cayley1F a) = ⟨2, -a⟩ := by
    dsimp [cayley1F]
    rw [← cmulF_assoc, cmulF_comm ⟨2, a⟩ ⟨2, -a⟩, cmulF_assoc, cmulF_cinvF_cancel hne, cmulF_one]
  have hn2 := congrArg cnormF h1
  rw [cnormF_mul] at hn2
  have heq : cnormF ⟨2, -a⟩ = cnormF ⟨2, a⟩ := by simp only [cnormF]; cring
  rw [heq] at hn2
  have hcancel := congrArg (fun t => (cnormF ⟨2, a⟩)⁻¹ * t) hn2
  have hL : (cnormF ⟨2, a⟩)⁻¹ * (cnormF ⟨2, a⟩ * cnormF (cayley1F a)) = cnormF (cayley1F a) := by
    rw [← Semiring.mul_assoc, CommRing.mul_comm (cnormF ⟨2, a⟩)⁻¹, Field.mul_inv_cancel hn, Semiring.one_mul]
  have hR : (cnormF ⟨2, a⟩)⁻¹ * cnormF ⟨2, a⟩ = 1 := by
    rw [CommRing.mul_comm, Field.mul_inv_cancel hn]
  rw [hL, hR] at hcancel
  exact hcancel

theorem cayley1F_one_sub_norm (a : F) :
    cnormF (csubF coneF (cayley1F a)) = (4 * a * a) / (4 + a * a) := by
  have hne := cayley1F_denom_ne_zero a
  have hden : cnormF ⟨2, a⟩ = 4 + a * a := by
    simp only [cnormF]; rw [f_ofNat_mul 2 2]
  have hdenPos : (0 : F) < 4 + a * a := by rw [← hden]; exact cnormF_pos_of_ne_zero hne
  have hdenNe : 4 + a * a ≠ 0 := Preorder.ne_of_gt hdenPos
  have hprod : cmulF ⟨2, a⟩ (csubF coneF (cayley1F a)) = ⟨0, 2 * a⟩ := by
    rw [cmulF_sub, cmulF_one]
    have h1 : cmulF ⟨2, a⟩ (cayley1F a) = ⟨2, -a⟩ := by
      dsimp [cayley1F]
      rw [← cmulF_assoc, cmulF_comm ⟨2, a⟩ ⟨2, -a⟩, cmulF_assoc, cmulF_cinvF_cancel hne, cmulF_one]
    rw [h1]
    simp only [csubF]; apply complexOf_ext <;> cring
  have hn := congrArg cnormF hprod
  rw [cnormF_mul, hden] at hn
  have hnum : cnormF (⟨0, 2 * a⟩ : ComplexOf F) = 4 * a * a := by
    simp only [cnormF]; rw [← f_ofNat_mul 2 2]; f_expand; ac_rfl
  rw [hnum] at hn
  have hc := congrArg (fun t => t / (4 + a * a)) hn
  have hL : (4 + a * a) * cnormF (csubF coneF (cayley1F a)) / (4 + a * a) =
      cnormF (csubF coneF (cayley1F a)) := by
    rw [Field.div_eq_mul_inv, CommRing.mul_comm (4 + a * a), Semiring.mul_assoc,
      Field.mul_inv_cancel hdenNe, Semiring.mul_one]
  rw [hL] at hc
  exact hc

theorem cayley1F_substep (a b : F) :
    16 * cnormF (csubF (cmulF (cayley1F a) (cayley1F b)) (cayley1F (a + b))) ≤
      (a * b * (a + b)) * (a * b * (a + b)) := by
  let da : ComplexOf F := ⟨2, a⟩
  let db : ComplexOf F := ⟨2, b⟩
  let dab : ComplexOf F := ⟨2, a + b⟩
  have hda := cayley1F_denom_ne_zero a
  have hdb := cayley1F_denom_ne_zero b
  have hdab := cayley1F_denom_ne_zero (a + b)
  have hprod : cmulF (cmulF (cmulF da db) dab) (csubF (cmulF (cayley1F a) (cayley1F b)) (cayley1F (a + b))) =
      ⟨0, -(2 * a * b * (a + b))⟩ := by
    haveI : Std.Associative (cmulF (F := F)) := ⟨cmulF_assoc⟩
    haveI : Std.Commutative (cmulF (F := F)) := ⟨cmulF_comm⟩
    have h1 : cmulF (cmulF da db) (cmulF (cayley1F a) (cayley1F b)) = cmulF ⟨2, -a⟩ ⟨2, -b⟩ := by
      dsimp [cayley1F, da, db]
      calc cmulF (cmulF ⟨2, a⟩ ⟨2, b⟩) (cmulF (cmulF ⟨2, -a⟩ (cinvF ⟨2, a⟩)) (cmulF ⟨2, -b⟩ (cinvF ⟨2, b⟩)))
        _ = cmulF (cmulF (cmulF ⟨2, a⟩ (cinvF ⟨2, a⟩)) ⟨2, -a⟩)
                  (cmulF (cmulF ⟨2, b⟩ (cinvF ⟨2, b⟩)) ⟨2, -b⟩) := by ac_rfl
        _ = cmulF ⟨2, -a⟩ ⟨2, -b⟩ := by
          rw [cmulF_cinvF_cancel hda, cmulF_cinvF_cancel hdb, coneF_mul, coneF_mul]
    have h2 : cmulF dab (cayley1F (a + b)) = ⟨2, -(a + b)⟩ := by
      dsimp [cayley1F, dab]
      rw [← cmulF_assoc, cmulF_comm ⟨2, a + b⟩ ⟨2, -(a + b)⟩, cmulF_assoc,
        cmulF_cinvF_cancel hdab, cmulF_one]
    rw [cmulF_sub]
    have hL : cmulF (cmulF (cmulF da db) dab) (cmulF (cayley1F a) (cayley1F b)) =
        cmulF dab (cmulF ⟨2, -a⟩ ⟨2, -b⟩) := by
      rw [← h1]; ac_rfl
    have hR : cmulF (cmulF (cmulF da db) dab) (cayley1F (a + b)) =
        cmulF (cmulF da db) ⟨2, -(a + b)⟩ := by
      rw [cmulF_assoc, h2]
    rw [hL, hR]
    simp only [da, db, dab, cmulF, csubF]
    apply complexOf_ext
    · have hAB : 2 * (2 * 2 - -a * -b) - (a + b) * (2 * -b + -a * 2) =
          (2 * 2 - a * b) * 2 - (2 * b + a * 2) * -(a + b) := by
        f_expand; ac_rfl
      rw [hAB, Ring.sub_eq_add_neg, AddCommGroup.add_neg_cancel]
    · have hA : 2 * (2 * -b + -a * 2) + (a + b) * (2 * 2 - -a * -b) = -(a * b * (a + b)) := by
        apply f_eq_of_add_right (2 * 2 * a + 2 * 2 * b)
        calc 2 * (2 * -b + -a * 2) + (a + b) * (2 * 2 - -a * -b) + (2 * 2 * a + 2 * 2 * b)
          _ = (-(2 * 2 * a) + 2 * 2 * a) + (-(2 * 2 * b) + 2 * 2 * b) + (-(a * b * (a + b)) + (2 * 2 * a + 2 * 2 * b)) := by
            f_expand; ac_rfl
          _ = -(a * b * (a + b)) + (2 * 2 * a + 2 * 2 * b) := by
            rw [AddCommGroup.neg_add_cancel, AddCommGroup.neg_add_cancel, AddCommMonoid.zero_add, AddCommMonoid.zero_add]
      have hB : (2 * 2 - a * b) * -(a + b) + (2 * b + a * 2) * 2 = a * b * (a + b) := by
        apply f_eq_of_add_right (2 * 2 * a + 2 * 2 * b)
        calc (2 * 2 - a * b) * -(a + b) + (2 * b + a * 2) * 2 + (2 * 2 * a + 2 * 2 * b)
          _ = (-(2 * 2 * a) + 2 * 2 * a) + (-(2 * 2 * b) + 2 * 2 * b) + (a * b * (a + b) + (2 * 2 * a + 2 * 2 * b)) := by
            f_ac
          _ = a * b * (a + b) + (2 * 2 * a + 2 * 2 * b) := by
            rw [AddCommGroup.neg_add_cancel, AddCommGroup.neg_add_cancel, AddCommMonoid.zero_add, AddCommMonoid.zero_add]
      rw [hA, hB]; cring
  have hnormEq : (cnormF da * cnormF db * cnormF dab) *
      cnormF (csubF (cmulF (cayley1F a) (cayley1F b)) (cayley1F (a + b))) =
      4 * ((a * b * (a + b)) * (a * b * (a + b))) := by
    have hn := congrArg cnormF hprod
    rw [cnormF_mul, cnormF_mul, cnormF_mul] at hn
    rw [hn]; simp only [cnormF]; rw [← f_ofNat_mul 2 2]; f_expand; ac_rfl
  have hge4 : ∀ x : F, (4 : F) ≤ cnormF ⟨2, x⟩ := by
    intro x
    have h1 := f_add_le_add (Std.IsPreorder.le_refl (4 : F)) (f_sq_nonneg x)
    have h2 : (4 : F) + x * x = cnormF ⟨2, x⟩ := by
      simp only [cnormF]; rw [f_ofNat_mul 2 2]
    rw [AddCommMonoid.add_zero, h2] at h1; exact h1
  have hden64 : (64 : F) ≤ cnormF da * cnormF db * cnormF dab := by
    have h4nn : (0 : F) ≤ 4 := Preorder.le_of_lt (f_four_pos (F := F))
    have h16 : (16 : F) ≤ cnormF da * cnormF db := by
      have h1 := mul_le_left (hge4 b) h4nn
      have h2 := mul_le_right (hge4 a) (cnormF_nonneg db)
      have h16e : (4 : F) * 4 = 16 := f_ofNat_mul 4 4
      rw [h16e] at h1
      exact Std.IsPreorder.le_trans _ _ _ h1 h2
    have h16nn : (0 : F) ≤ 16 := by
      have h16e : (16 : F) = 4 * 4 := (f_ofNat_mul 4 4).symm
      rw [h16e]; exact mul_nonneg h4nn h4nn
    have h1 := mul_le_left (hge4 (a + b)) h16nn
    have h2 := mul_le_right h16 (cnormF_nonneg dab)
    have h64e : (16 : F) * 4 = 64 := f_ofNat_mul 16 4
    rw [h64e] at h1
    exact Std.IsPreorder.le_trans _ _ _ h1 h2
  have h64le : 64 * cnormF (csubF (cmulF (cayley1F a) (cayley1F b)) (cayley1F (a + b))) ≤
      4 * ((a * b * (a + b)) * (a * b * (a + b))) := by
    rw [← hnormEq]
    exact mul_le_right hden64 (cnormF_nonneg _)
  apply f_le_of_mul_le_mul_left (f_four_pos (F := F))
  have h64 : (4 : F) * (16 * cnormF (csubF (cmulF (cayley1F a) (cayley1F b)) (cayley1F (a + b)))) =
      64 * cnormF (csubF (cmulF (cayley1F a) (cayley1F b)) (cayley1F (a + b))) := by
    rw [← Semiring.mul_assoc, f_ofNat_mul 4 16]
  rw [h64]; exact h64le

/-- Elementary algebraic sum bound `5 * sum_{k=0}^{M-1} k^2 (k + 1)^2 <= M^5` (zero square roots). -/
theorem sum_k2_k12_le_pow5 (M : Nat) :
    5 * sumFinF (fun k : Fin M => (natToF F k.val * natToF F k.val) *
                                  (natToF F (k.val + 1) * natToF F (k.val + 1))) ≤
      powF (natToF F M) 5 := by
  induction M with
  | zero =>
    simp only [sumFinF, sumFin, sumFinAux, powF, natToF_zero, Semiring.mul_zero, Semiring.zero_mul]
    exact Std.IsPreorder.le_refl 0
  | succ m ih =>
    rw [sumFinF_succ, Semiring.left_distrib]
    have hstep : 5 * ((natToF F m * natToF F m) * (natToF F (m + 1) * natToF F (m + 1))) ≤
        powF (natToF F (m + 1)) 5 - powF (natToF F m) 5 := by
      let x := natToF F m
      have hdiff : (powF (natToF F (m + 1)) 5 - powF (natToF F m) 5) -
          5 * ((natToF F m * natToF F m) * (natToF F (m + 1) * natToF F (m + 1))) =
          5 * (x * x) + 5 * x + 1 := by
        rw [natToF_succ]; simp only [powF, x]
        have hsq : (x + 1) * (x + 1) = x * x + 2 * x + 1 := by
          f_expand; rw [f_two_mul]; ac_rfl
        have hcu : (x + 1) * (x + 1) * (x + 1) = x * x * x + 3 * (x * x) + 3 * x + 1 := by
          rw [hsq]
          have h3 : (3 : F) = 2 + 1 := (f_ofNat_add 2 1).symm
          rw [h3]; f_expand; ac_rfl
        have hpos : 1 * (x + 1) * (x + 1) * (x + 1) * (x + 1) * (x + 1) =
            1 * x * x * x * x * x + 5 * (x * x * ((x + 1) * (x + 1))) + (5 * (x * x) + 5 * x + 1) := by
          have h5 : (5 : F) = 3 + 2 := (f_ofNat_add 3 2).symm
          have h10a : (10 : F) = 1 + (3 * 2 + 3) := by rw [f_ofNat_mul, f_ofNat_add, f_ofNat_add]
          have h10b : (10 : F) = 5 + 5 := (f_ofNat_add 5 5).symm
          have h10c : (5 : F) * 2 = 10 := f_ofNat_mul 5 2
          calc 1 * (x + 1) * (x + 1) * (x + 1) * (x + 1) * (x + 1)
            _ = ((x + 1) * (x + 1) * (x + 1)) * ((x + 1) * (x + 1)) := by
              rw [Semiring.one_mul, Semiring.mul_assoc]
            _ = (x * x * x + 3 * (x * x) + 3 * x + 1) * (x * x + 2 * x + 1) := by rw [hcu, hsq]
            _ = x * x * x * x * x + (3 + 2) * (x * x * x * x) +
                (1 + (3 * 2 + 3)) * (x * x * x) + (1 + (3 * 2 + 3)) * (x * x) +
                (3 + 2) * x + 1 := by f_expand; ac_rfl
            _ = x * x * x * x * x + 5 * (x * x * x * x) + (5 * 2) * (x * x * x) +
                (5 + 5) * (x * x) + 5 * x + 1 := by rw [← h5, ← h10a, h10c, ← h10b]
            _ = 1 * x * x * x * x * x + 5 * (x * x * (x * x + 2 * x + 1)) + (5 * (x * x) + 5 * x + 1) := by
              f_expand; ac_rfl
            _ = 1 * x * x * x * x * x + 5 * (x * x * ((x + 1) * (x + 1))) + (5 * (x * x) + 5 * x + 1) := by
              rw [← hsq]
        rw [hpos]
        let A := 1 * x * x * x * x * x
        let B := 5 * (x * x * ((x + 1) * (x + 1)))
        let C := 5 * (x * x) + 5 * x + 1
        change (A + B + C - A) - B = C
        calc (A + B + C - A) - B
          _ = (A + -A) + (B + -B) + C := by f_expand; ac_rfl
          _ = C := by rw [AddCommGroup.add_neg_cancel, AddCommGroup.add_neg_cancel, AddCommMonoid.zero_add, AddCommMonoid.zero_add]
      apply OrderedAdd.sub_nonneg_iff.mp
      rw [hdiff]
      have hxnn := natToF_nonneg (F := F) m
      have h5nn : (0 : F) ≤ 5 := natToF_nonneg 5
      exact f_add_nonneg (f_add_nonneg (mul_nonneg h5nn (f_sq_nonneg x)) (mul_nonneg h5nn hxnn))
                         (Preorder.le_of_lt OrderedRing.zero_lt_one)
    have hsum := f_add_le_add ih hstep
    have heq : powF (natToF F m) 5 + (powF (natToF F (m + 1)) 5 - powF (natToF F m) 5) =
        powF (natToF F (m + 1)) 5 := by
      rw [Ring.sub_eq_add_neg, Semiring.add_comm (powF (natToF F (m + 1)) 5),
        ← Semiring.add_assoc, AddCommGroup.add_neg_cancel, AddCommMonoid.zero_add]
    rw [heq] at hsum
    exact hsum

/-- Zero-sqrt Cayley telescoping bound over ANY linearly ordered field `F`:
`80 * |c(u)^M - c(M * u)|^2 <= (M * u)^6`. -/
theorem cayley1F_iter_telescope_bound (M : Nat) (u : F) :
    80 * cnormF (csubF (cpowF (cayley1F u) M) (cayley1F (natToF F M * u))) ≤
      powF (natToF F M * u) 6 := by
  have htele : ∀ n : Nat,
      csubF (cpowF (cayley1F u) n) (cayley1F (natToF F n * u)) =
      sumFinCF (fun k : Fin n =>
        cmulF (cpowF (cayley1F u) (n - 1 - k.val))
              (csubF (cmulF (cayley1F u) (cayley1F (natToF F k.val * u)))
                     (cayley1F (natToF F (k.val + 1) * u)))) := by
    intro n
    induction n with
    | zero =>
      simp only [cpowF, natToF_zero, Semiring.zero_mul, sumFinCF, sumFin, sumFinAux]
      have hc0 : cayley1F (0 : F) = coneF := by
        have hne := cayley1F_denom_ne_zero (0 : F)
        have h1 : cmulF ⟨2, (0 : F)⟩ (cayley1F (0 : F)) = ⟨2, 0⟩ := by
          dsimp [cayley1F]
          rw [← cmulF_assoc, cmulF_comm ⟨2, 0⟩ ⟨2, -0⟩, cmulF_assoc, cmulF_cinvF_cancel hne, cmulF_one]
          apply complexOf_ext <;> cring
        have h2 : cmulF ⟨2, (0 : F)⟩ coneF = ⟨2, 0⟩ := cmulF_one _
        have h3 : cmulF (cinvF ⟨2, (0 : F)⟩) (cmulF ⟨2, (0 : F)⟩ (cayley1F (0 : F))) =
                  cmulF (cinvF ⟨2, (0 : F)⟩) (cmulF ⟨2, (0 : F)⟩ coneF) := by
          rw [h1, h2]
        rw [← cmulF_assoc, ← cmulF_assoc, cmulF_comm (cinvF ⟨2, (0 : F)⟩),
          cmulF_cinvF_cancel hne, coneF_mul, coneF_mul] at h3
        exact h3
      rw [hc0]
      simp only [csubF, coneF, czeroF]; apply complexOf_ext <;> cring
    | succ n ih =>
      rw [sumFinCF_succ]
      have hterm0 : cmulF (cpowF (cayley1F u) (n + 1 - 1 - n))
          (csubF (cmulF (cayley1F u) (cayley1F (natToF F n * u))) (cayley1F (natToF F (n + 1) * u))) =
          csubF (cmulF (cayley1F u) (cayley1F (natToF F n * u))) (cayley1F (natToF F (n + 1) * u)) := by
        have h0 : n + 1 - 1 - n = 0 := by omega
        rw [h0, cpowF, coneF_mul]
      have hshift : sumFinCF (fun k : Fin n =>
            cmulF (cpowF (cayley1F u) (n + 1 - 1 - k.val))
                  (csubF (cmulF (cayley1F u) (cayley1F (natToF F k.val * u)))
                         (cayley1F (natToF F (k.val + 1) * u)))) =
          cmulF (cayley1F u) (csubF (cpowF (cayley1F u) n) (cayley1F (natToF F n * u))) := by
        rw [ih, ← sumFinCF_mul_left]
        apply sumFin_congr; intro k
        have hexp : n + 1 - 1 - k.val = (n - 1 - k.val) + 1 := by omega
        rw [hexp, cpowF, cmulF_comm _ (cayley1F u), cmulF_assoc]
      rw [hterm0, hshift, cmulF_sub, cpowF, cmulF_comm (cpowF (cayley1F u) n)]
      simp only [caddF, csubF]; apply complexOf_ext <;> cring
  rw [htele M]
  have hCS := cnormF_sumFinCF_le (fun k : Fin M =>
    cmulF (cpowF (cayley1F u) (M - 1 - k.val))
          (csubF (cmulF (cayley1F u) (cayley1F (natToF F k.val * u)))
                 (cayley1F (natToF F (k.val + 1) * u))))
  have h80nn : (0 : F) ≤ 80 := natToF_nonneg 80
  have h1 := mul_le_left hCS h80nn
  have htermBound : ∀ k : Fin M,
      16 * cnormF (cmulF (cpowF (cayley1F u) (M - 1 - k.val))
                         (csubF (cmulF (cayley1F u) (cayley1F (natToF F k.val * u)))
                                (cayley1F (natToF F (k.val + 1) * u)))) ≤
      powF u 6 * ((natToF F k.val * natToF F k.val) * (natToF F (k.val + 1) * natToF F (k.val + 1))) := by
    intro k
    rw [cnormF_mul, cnormF_pow_unit (cayley1F_norm_one u), Semiring.one_mul]
    have hsumU : u + natToF F k.val * u = natToF F (k.val + 1) * u := by
      rw [natToF_succ]; cring
    have hsub := cayley1F_substep u (natToF F k.val * u)
    rw [hsumU] at hsub
    have hrhs : (u * (natToF F k.val * u) * (natToF F (k.val + 1) * u)) *
                (u * (natToF F k.val * u) * (natToF F (k.val + 1) * u)) =
        powF u 6 * ((natToF F k.val * natToF F k.val) * (natToF F (k.val + 1) * natToF F (k.val + 1))) := by
      simp only [powF]; cring
    rw [hrhs] at hsub; exact hsub
  have hSum16 : 16 * sumFinF (fun k : Fin M =>
      cnormF (cmulF (cpowF (cayley1F u) (M - 1 - k.val))
                    (csubF (cmulF (cayley1F u) (cayley1F (natToF F k.val * u)))
                           (cayley1F (natToF F (k.val + 1) * u))))) ≤
      powF u 6 * sumFinF (fun k : Fin M =>
        (natToF F k.val * natToF F k.val) * (natToF F (k.val + 1) * natToF F (k.val + 1))) := by
    rw [← sumFinF_mul_left, ← sumFinF_mul_left]
    exact sumFinF_le_sumFinF _ _ htermBound
  have h5nn : (0 : F) ≤ 5 := natToF_nonneg 5
  have hMnn := natToF_nonneg (F := F) M
  have h2 := mul_le_left hSum16 (mul_nonneg h5nn hMnn)
  have hL2 : 5 * natToF F M * (16 * sumFinF (fun k : Fin M =>
      cnormF (cmulF (cpowF (cayley1F u) (M - 1 - k.val))
                    (csubF (cmulF (cayley1F u) (cayley1F (natToF F k.val * u)))
                           (cayley1F (natToF F (k.val + 1) * u)))))) =
      80 * (natToF F M * sumFinF (fun k : Fin M =>
      cnormF (cmulF (cpowF (cayley1F u) (M - 1 - k.val))
                    (csubF (cmulF (cayley1F u) (cayley1F (natToF F k.val * u)))
                           (cayley1F (natToF F (k.val + 1) * u)))))) := by
    rw [← f_ofNat_mul 5 16]; f_expand; ac_rfl
  rw [hL2] at h2
  have hu6nn : 0 ≤ powF u 6 := by
    have heq : powF u 6 = (u * u * u) * (u * u * u) := by simp only [powF]; cring
    rw [heq]; exact f_sq_nonneg _
  have h3 := mul_le_left (sum_k2_k12_le_pow5 (F := F) M) (mul_nonneg hMnn hu6nn)
  have hR2 : 5 * natToF F M * (powF u 6 * sumFinF (fun k : Fin M =>
        (natToF F k.val * natToF F k.val) * (natToF F (k.val + 1) * natToF F (k.val + 1)))) =
      natToF F M * powF u 6 * (5 * sumFinF (fun k : Fin M =>
        (natToF F k.val * natToF F k.val) * (natToF F (k.val + 1) * natToF F (k.val + 1)))) := by cring
  have hR3 : natToF F M * powF u 6 * powF (natToF F M) 5 = powF (natToF F M * u) 6 := by
    simp only [powF]; cring
  rw [hR2] at h2
  rw [hR3] at h3
  exact Std.IsPreorder.le_trans _ _ _ h1 (Std.IsPreorder.le_trans _ _ _ h2 h3)

/-! #### Full `p`-Site Smooth Two-Mode Vectors and Readout over `SmallAngleEmbedding p F` -/

/-- First-positive-turn small-angle embedding of the `p`-th root of unity into a linearly ordered field `F`. -/
structure SmallAngleEmbedding (p : Nat) (F : Type)
    [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] [DecidableLE F] where
  z : ComplexOf F
  hUnit : cnormF z = 1
  hPow : cpowF z p = coneF
  hSum : sumFinCF (fun r : Fin p => cpowF z r.val) = czeroF
  hLamLo : (1 : F) ≤ natToF F (p * p) * (1 - z.re)
  hLamHi : natToF F (p * p) * (1 - z.re) ≤ (64 : F)

abbrev VecF (F : Type) (p : Nat) := Fin p → ComplexOf F

def chiF {p : Nat} (E : SmallAngleEmbedding p F) (k : Nat) : VecF F p :=
  fun x => cpowF E.z (k * x.val)

/-- Smooth two-mode initial state `psi = (3 chi_0 + 4 chi_1) / 5` on `Fin p → ComplexOf F`. -/
def smoothPsiF {p : Nat} (E : SmallAngleEmbedding p F) : VecF F p :=
  fun x => cscaleF ((5 : F)⁻¹) (caddF (cscaleF 3 (chiF E 0 x)) (cscaleF 4 (chiF E 1 x)))

/-- Smooth two-mode orthogonal readout vector `w = (4 chi_0 - 3 chi_1) / 5`. -/
def smoothReadoutWF {p : Nat} (E : SmallAngleEmbedding p F) : VecF F p :=
  fun x => cscaleF ((5 : F)⁻¹) (csubF (cscaleF 4 (chiF E 0 x)) (cscaleF 3 (chiF E 1 x)))

/-- Normalized mean inner product `<f, g>_p = (1 / p) sum_{x < p} conj(f x) * g x`. -/
def meanInnerCF {p : Nat} (f g : VecF F p) : ComplexOf F :=
  cscaleF ((natToF F p)⁻¹) (sumFinCF (fun x : Fin p => cmulF (cconjF (f x)) (g x)))

/-- Quadratic readout probability `P_w(f) = |<w, f>_p|^2`. -/
def readoutProbF {p : Nat} (w f : VecF F p) : F :=
  cnormF (meanInnerCF w f)

/-- Mean squared norm `E_p(f) = (1 / p) sum_{x < p} |f x|^2`. -/
def meanNormSqF {p : Nat} (f : VecF F p) : F :=
  (natToF F p)⁻¹ * sumFinF (fun x : Fin p => cnormF (f x))

/-- Periodic discrete Laplacian `H_p` at `L = 1` (`h = 1/p`, `1/(2 h^2) = p^2 / 2`) over `ComplexOf F`. -/
def lapOpF {p : Nat} (hp : 0 < p) (f : VecF F p) : VecF F p :=
  fun x => cscaleF (natToF F (p * p) / 2)
    (csubF (cscaleF 2 (f x)) (caddF (f (shiftR hp x)) (f (shiftL hp x))))

def lapPowF {p : Nat} (hp : 0 < p) : Nat → VecF F p → VecF F p
  | 0, f => f
  | m + 1, f => lapOpF hp (lapPowF hp m f)

/-- Eigenvalue `lambda_1 = p^2 * (1 - Re z) = p^2 * |1 - z|^2 / 2`. -/
def embLambda {p : Nat} (E : SmallAngleEmbedding p F) : F :=
  natToF F (p * p) * (1 - E.z.re)

/-- Two-mode state with mode-0 multiplier `1` and mode-1 multiplier `mu`. -/
def twoModeStateF {p : Nat} (E : SmallAngleEmbedding p F) (mu : ComplexOf F) : VecF F p :=
  fun x => cscaleF ((5 : F)⁻¹) (caddF (cscaleF 3 (chiF E 0 x)) (cscaleF 4 (cmulF mu (chiF E 1 x))))

theorem cpowF_z_mod {p : Nat} (E : SmallAngleEmbedding p F) (_hp : 0 < p) (n : Nat) :
    cpowF E.z n = cpowF E.z (n % p) := by
  calc cpowF E.z n
    _ = cpowF E.z (p * (n / p) + n % p) := congrArg (cpowF E.z) (Nat.div_add_mod n p).symm
    _ = cmulF (cpowF (cpowF E.z p) (n / p)) (cpowF E.z (n % p)) := by rw [cpowF_add, cpowF_mul]
    _ = cpowF E.z (n % p) := by
      rw [E.hPow]
      have h1 : ∀ k, cpowF (coneF (F := F)) k = coneF := by
        intro k; induction k with
        | zero => rfl
        | succ k ih => rw [cpowF, ih, coneF_mul]
      rw [h1, coneF_mul]

theorem lapOpF_chi0 {p : Nat} (_hp : 0 < p) (E : SmallAngleEmbedding p F) :
    lapOpF _hp (chiF E 0) = fun _ => czeroF := by
  funext x
  simp only [lapOpF, chiF, Nat.zero_mul, cpowF, coneF, cscaleF, csubF, caddF, czeroF]
  apply complexOf_ext <;> cring

theorem lapOpF_chi1 {p : Nat} (hp : 0 < p) (E : SmallAngleEmbedding p F) :
    lapOpF hp (chiF E 1) = fun x => cscaleF (embLambda E) (chiF E 1 x) := by
  funext x
  dsimp [lapOpF, chiF, embLambda]
  rw [Nat.one_mul, Nat.one_mul, Nat.one_mul]
  have hR : cpowF E.z (shiftR hp x).val = cmulF (cpowF E.z x.val) E.z := by
    dsimp [shiftR]
    rw [← cpowF_z_mod E hp, cpowF]
  have hL : cpowF E.z (shiftL hp x).val = cmulF (cpowF E.z x.val) (cconjF E.z) := by
    dsimp [shiftL]
    have hinv : cmulF E.z (cconjF E.z) = coneF := by
      have hu := E.hUnit
      simp only [cmulF, cconjF, coneF, cnormF] at hu ⊢
      apply complexOf_ext
      · rw [Ring.mul_neg, Ring.sub_eq_add_neg, AddCommGroup.neg_neg]; exact hu
      · cring
    have h1 : cmulF E.z (cpowF E.z (x.val + p - 1)) = cpowF E.z x.val := by
      rw [cmulF_comm]
      change cpowF E.z ((x.val + p - 1) + 1) = cpowF E.z x.val
      have he : (x.val + p - 1) + 1 = x.val + p := by omega
      rw [he, cpowF_add, E.hPow, cmulF_one]
    rw [← cpowF_z_mod E hp]
    calc cpowF E.z (x.val + p - 1)
      _ = cmulF coneF (cpowF E.z (x.val + p - 1)) := (coneF_mul _).symm
      _ = cmulF (cmulF (cconjF E.z) E.z) (cpowF E.z (x.val + p - 1)) := by
        rw [cmulF_comm (cconjF E.z), hinv]
      _ = cmulF (cconjF E.z) (cmulF E.z (cpowF E.z (x.val + p - 1))) := cmulF_assoc _ _ _
      _ = cmulF (cpowF E.z x.val) (cconjF E.z) := by rw [h1, cmulF_comm]
  rw [hR, hL]
  have h2ne : (2 : F) ≠ 0 := Preorder.ne_of_gt (f_two_pos (F := F))
  simp only [cscaleF, csubF, caddF, cmulF, cconjF, Field.div_eq_mul_inv]
  have h22 : (2 : F)⁻¹ * 2 = 1 := by rw [CommRing.mul_comm, Field.mul_inv_cancel h2ne]
  apply complexOf_ext
  · have hinner : ((cpowF E.z x.val).re * E.z.re - (cpowF E.z x.val).im * E.z.im) +
        ((cpowF E.z x.val).re * E.z.re - (cpowF E.z x.val).im * -E.z.im) =
        2 * ((cpowF E.z x.val).re * E.z.re) := by cring
    rw [hinner]
    calc natToF F (p * p) * (2 : F)⁻¹ * (2 * (cpowF E.z x.val).re - 2 * ((cpowF E.z x.val).re * E.z.re))
      _ = natToF F (p * p) * ((2 : F)⁻¹ * 2) * (1 - E.z.re) * (cpowF E.z x.val).re := by f_ac
      _ = natToF F (p * p) * (1 - E.z.re) * (cpowF E.z x.val).re := by rw [h22]; f_ac
  · have hinner : ((cpowF E.z x.val).re * E.z.im + (cpowF E.z x.val).im * E.z.re) +
        ((cpowF E.z x.val).re * -E.z.im + (cpowF E.z x.val).im * E.z.re) =
        2 * ((cpowF E.z x.val).im * E.z.re) := by cring
    rw [hinner]
    calc natToF F (p * p) * (2 : F)⁻¹ * (2 * (cpowF E.z x.val).im - 2 * ((cpowF E.z x.val).im * E.z.re))
      _ = natToF F (p * p) * ((2 : F)⁻¹ * 2) * (1 - E.z.re) * (cpowF E.z x.val).im := by f_ac
      _ = natToF F (p * p) * (1 - E.z.re) * (cpowF E.z x.val).im := by rw [h22]; f_ac

theorem lapOpF_linear_comb {p : Nat} (hp : 0 < p) (a b : ComplexOf F) (f g : VecF F p) :
    lapOpF hp (fun x => caddF (cmulF a (f x)) (cmulF b (g x))) =
      fun x => caddF (cmulF a (lapOpF hp f x)) (cmulF b (lapOpF hp g x)) := by
  have hsc_add : ∀ (r : F) (u v : ComplexOf F), cscaleF r (caddF u v) = caddF (cscaleF r u) (cscaleF r v) := by
    intro r u v; simp only [cscaleF, caddF]; apply complexOf_ext <;> f_ac
  have hsc_sub : ∀ (r : F) (u v : ComplexOf F), cscaleF r (csubF u v) = csubF (cscaleF r u) (cscaleF r v) := by
    intro r u v; simp only [cscaleF, csubF]; apply complexOf_ext <;> f_ac
  have hsc_mul : ∀ (r : F) (u v : ComplexOf F), cscaleF r (cmulF u v) = cmulF u (cscaleF r v) := by
    intro r u v; simp only [cscaleF, cmulF]; apply complexOf_ext <;> f_ac
  have hsub_add : ∀ (u1 v1 u2 v2 : ComplexOf F),
      csubF (caddF u1 v1) (caddF u2 v2) = caddF (csubF u1 u2) (csubF v1 v2) := by
    intro u1 v1 u2 v2; simp only [caddF, csubF]; apply complexOf_ext <;> f_ac
  have hadd_rearr : ∀ (u1 v1 u2 v2 : ComplexOf F),
      caddF (caddF u1 v1) (caddF u2 v2) = caddF (caddF u1 u2) (caddF v1 v2) := by
    intro u1 v1 u2 v2; simp only [caddF]; apply complexOf_ext <;> f_ac
  funext x
  dsimp [lapOpF]
  rw [hsc_add, hadd_rearr, hsub_add, hsc_add, hsc_mul, hsc_mul,
    ← cmulF_add, ← cmulF_add, ← cmulF_sub, ← cmulF_sub, hsc_mul, hsc_mul]

theorem lapOpF_twoModeState {p : Nat} (hp : 0 < p) (E : SmallAngleEmbedding p F) (mu : ComplexOf F) :
    lapOpF hp (twoModeStateF E mu) =
      fun x => cscaleF ((5 : F)⁻¹ * 4 * embLambda E) (cmulF mu (chiF E 1 x)) := by
  have h1 : twoModeStateF E mu =
      fun x => caddF (cmulF (cofF ((5 : F)⁻¹ * 3)) (chiF E 0 x))
                     (cmulF (cmulF (cofF ((5 : F)⁻¹ * 4)) mu) (chiF E 1 x)) := by
    funext x
    simp only [twoModeStateF, cscaleF, caddF, cmulF, cofF]
    apply complexOf_ext <;> cring
  rw [h1, lapOpF_linear_comb hp, lapOpF_chi0 hp E, lapOpF_chi1 hp E]
  funext x
  simp only [cscaleF, caddF, cmulF, cofF, czeroF]
  apply complexOf_ext <;> cring

/-- Exact Cayley linear equation `(I + i tau H_p / 2) u = (I - i tau H_p / 2) v` on `Fin p → ComplexOf F`. -/
def IsCayleyStepF {p : Nat} (hp : 0 < p) (tau : F) (v u : VecF F p) : Prop :=
  ∀ x : Fin p,
    caddF (u x) (cmulF ⟨0, tau / 2⟩ (lapOpF hp u x)) =
    csubF (v x) (cmulF ⟨0, tau / 2⟩ (lapOpF hp v x))

/-- Exact `twoModeStateF` Cayley step certificate: `twoModeStateF E (cayley1F (tau * lambda) * mu)`
satisfies the full `p`-site Cayley equation `(I + i tau H_p / 2) u = (I - i tau H_p / 2) v`. -/
theorem isCayleyStepF_twoModeState {p : Nat} (hp : 0 < p) (E : SmallAngleEmbedding p F)
    (tau : F) (mu : ComplexOf F) :
    IsCayleyStepF hp tau (twoModeStateF E mu) (twoModeStateF E (cmulF (cayley1F (tau * embLambda E)) mu)) := by
  intro x
  rw [lapOpF_twoModeState hp E, lapOpF_twoModeState hp E]
  have h2ne : (2 : F) ≠ 0 := Preorder.ne_of_gt (f_two_pos (F := F))
  have hne := cayley1F_denom_ne_zero (tau * embLambda E)
  have hcEq : cmulF ⟨2, tau * embLambda E⟩ (cayley1F (tau * embLambda E)) = ⟨2, -(tau * embLambda E)⟩ := by
    dsimp [cayley1F]
    rw [← cmulF_assoc, cmulF_comm ⟨2, tau * embLambda E⟩ ⟨2, -(tau * embLambda E)⟩, cmulF_assoc,
      cmulF_cinvF_cancel hne, cmulF_one]
  have hre := congrArg ComplexOf.re hcEq
  have him := congrArg ComplexOf.im hcEq
  simp only [cmulF] at hre him
  have h22 : (2 : F)⁻¹ * 2 = 1 := by rw [CommRing.mul_comm, Field.mul_inv_cancel h2ne]
  have hre' : (cayley1F (tau * embLambda E)).re - (tau * (2 : F)⁻¹ * embLambda E) * (cayley1F (tau * embLambda E)).im = 1 := by
    calc (cayley1F (tau * embLambda E)).re - (tau * (2 : F)⁻¹ * embLambda E) * (cayley1F (tau * embLambda E)).im
      _ = (2 : F)⁻¹ * 2 * (cayley1F (tau * embLambda E)).re - (tau * (2 : F)⁻¹ * embLambda E) * (cayley1F (tau * embLambda E)).im := by
        rw [h22, Semiring.one_mul]
      _ = (2 : F)⁻¹ * (2 * (cayley1F (tau * embLambda E)).re - tau * embLambda E * (cayley1F (tau * embLambda E)).im) := by
        f_expand; ac_rfl
      _ = (2 : F)⁻¹ * 2 := by rw [hre]
      _ = 1 := h22
  have him' : (cayley1F (tau * embLambda E)).im + (tau * (2 : F)⁻¹ * embLambda E) * (cayley1F (tau * embLambda E)).re =
      -(tau * (2 : F)⁻¹ * embLambda E) := by
    calc (cayley1F (tau * embLambda E)).im + (tau * (2 : F)⁻¹ * embLambda E) * (cayley1F (tau * embLambda E)).re
      _ = (2 : F)⁻¹ * 2 * (cayley1F (tau * embLambda E)).im + (tau * (2 : F)⁻¹ * embLambda E) * (cayley1F (tau * embLambda E)).re := by
        rw [h22, Semiring.one_mul]
      _ = (2 : F)⁻¹ * (2 * (cayley1F (tau * embLambda E)).im + tau * embLambda E * (cayley1F (tau * embLambda E)).re) := by
        f_expand; ac_rfl
      _ = (2 : F)⁻¹ * (-(tau * embLambda E)) := by rw [him]
      _ = -(tau * (2 : F)⁻¹ * embLambda E) := by f_expand; ac_rfl
  simp only [twoModeStateF, cscaleF, caddF, csubF, cmulF, Field.div_eq_mul_inv]
  let a := (cayley1F (tau * embLambda E)).re
  let b := (cayley1F (tau * embLambda E)).im
  let s := tau * (2 : F)⁻¹ * embLambda E
  let X := mu.re * (chiF E 1 x).re - mu.im * (chiF E 1 x).im
  let Y := mu.re * (chiF E 1 x).im + mu.im * (chiF E 1 x).re
  have hr : a - s * b = 1 := hre'
  have hi : b + s * a = -s := him'
  have hU : (a * mu.re - b * mu.im) * (chiF E 1 x).re - (a * mu.im + b * mu.re) * (chiF E 1 x).im =
      a * X - b * Y := by dsimp [X, Y]; f_ac
  have hV : (a * mu.re - b * mu.im) * (chiF E 1 x).im + (a * mu.im + b * mu.re) * (chiF E 1 x).re =
      a * Y + b * X := by dsimp [X, Y]; f_ac
  apply complexOf_ext
  · have hL : (5 : F)⁻¹ * (3 * (chiF E 0 x).re + 4 * ((a * mu.re - b * mu.im) * (chiF E 1 x).re -
                (a * mu.im + b * mu.re) * (chiF E 1 x).im)) +
              (0 * ((5 : F)⁻¹ * 4 * embLambda E * ((a * mu.re - b * mu.im) * (chiF E 1 x).re -
                (a * mu.im + b * mu.re) * (chiF E 1 x).im)) -
               tau * (2 : F)⁻¹ * ((5 : F)⁻¹ * 4 * embLambda E * ((a * mu.re - b * mu.im) * (chiF E 1 x).im +
                (a * mu.im + b * mu.re) * (chiF E 1 x).re))) =
              (5 : F)⁻¹ * (3 * (chiF E 0 x).re + 4 * ((a - s * b) * X - (b + s * a) * Y)) := by
      rw [hU, hV]; dsimp [s]; f_expand; ac_rfl
    have hR : (5 : F)⁻¹ * (3 * (chiF E 0 x).re + 4 * X) -
              (0 * ((5 : F)⁻¹ * 4 * embLambda E * X) - tau * (2 : F)⁻¹ * ((5 : F)⁻¹ * 4 * embLambda E * Y)) =
              (5 : F)⁻¹ * (3 * (chiF E 0 x).re + 4 * (1 * X - (-s) * Y)) := by
      dsimp [s]; f_expand; ac_rfl
    change (5 : F)⁻¹ * (3 * (chiF E 0 x).re + 4 * ((a * mu.re - b * mu.im) * (chiF E 1 x).re -
                (a * mu.im + b * mu.re) * (chiF E 1 x).im)) +
              (0 * ((5 : F)⁻¹ * 4 * embLambda E * ((a * mu.re - b * mu.im) * (chiF E 1 x).re -
                (a * mu.im + b * mu.re) * (chiF E 1 x).im)) -
               tau * (2 : F)⁻¹ * ((5 : F)⁻¹ * 4 * embLambda E * ((a * mu.re - b * mu.im) * (chiF E 1 x).im +
                (a * mu.im + b * mu.re) * (chiF E 1 x).re))) =
           (5 : F)⁻¹ * (3 * (chiF E 0 x).re + 4 * X) -
              (0 * ((5 : F)⁻¹ * 4 * embLambda E * X) - tau * (2 : F)⁻¹ * ((5 : F)⁻¹ * 4 * embLambda E * Y))
    rw [hL, hR, hr, hi]
  · have hL : (5 : F)⁻¹ * (3 * (chiF E 0 x).im + 4 * ((a * mu.re - b * mu.im) * (chiF E 1 x).im +
                (a * mu.im + b * mu.re) * (chiF E 1 x).re)) +
              (0 * ((5 : F)⁻¹ * 4 * embLambda E * ((a * mu.re - b * mu.im) * (chiF E 1 x).im +
                (a * mu.im + b * mu.re) * (chiF E 1 x).re)) +
               tau * (2 : F)⁻¹ * ((5 : F)⁻¹ * 4 * embLambda E * ((a * mu.re - b * mu.im) * (chiF E 1 x).re -
                (a * mu.im + b * mu.re) * (chiF E 1 x).im))) =
              (5 : F)⁻¹ * (3 * (chiF E 0 x).im + 4 * ((a - s * b) * Y + (b + s * a) * X)) := by
      rw [hU, hV]; dsimp [s]; f_expand; ac_rfl
    have hR : (5 : F)⁻¹ * (3 * (chiF E 0 x).im + 4 * Y) -
              (0 * ((5 : F)⁻¹ * 4 * embLambda E * Y) + tau * (2 : F)⁻¹ * ((5 : F)⁻¹ * 4 * embLambda E * X)) =
              (5 : F)⁻¹ * (3 * (chiF E 0 x).im + 4 * (1 * Y + (-s) * X)) := by
      dsimp [s]; f_expand; ac_rfl
    change (5 : F)⁻¹ * (3 * (chiF E 0 x).im + 4 * ((a * mu.re - b * mu.im) * (chiF E 1 x).im +
                (a * mu.im + b * mu.re) * (chiF E 1 x).re)) +
              (0 * ((5 : F)⁻¹ * 4 * embLambda E * ((a * mu.re - b * mu.im) * (chiF E 1 x).im +
                (a * mu.im + b * mu.re) * (chiF E 1 x).re)) +
               tau * (2 : F)⁻¹ * ((5 : F)⁻¹ * 4 * embLambda E * ((a * mu.re - b * mu.im) * (chiF E 1 x).re -
                (a * mu.im + b * mu.re) * (chiF E 1 x).im))) =
           (5 : F)⁻¹ * (3 * (chiF E 0 x).im + 4 * Y) -
              (0 * ((5 : F)⁻¹ * 4 * embLambda E * Y) + tau * (2 : F)⁻¹ * ((5 : F)⁻¹ * 4 * embLambda E * X))
    rw [hL, hR, hr, hi]

/-- Exact readout probability formula on any two-mode state:
`P_w(twoModeStateF E mu) = (144 / 625) * |1 - mu|^2`. -/
theorem readoutProbF_twoModeState {p : Nat} (hp : 0 < p) (E : SmallAngleEmbedding p F) (mu : ComplexOf F) :
    readoutProbF (smoothReadoutWF E) (twoModeStateF E mu) =
      ((144 : F) / 625) * cnormF (csubF coneF mu) := by
  have hpPos : (0 : F) < natToF F p := natToF_pos hp
  have hpNe : natToF F p ≠ 0 := Preorder.ne_of_gt hpPos
  have h5Pos : (0 : F) < 5 := natToF_pos (by decide)
  have h5Ne : (5 : F) ≠ 0 := Preorder.ne_of_gt h5Pos
  -- Compute `meanInnerCF (smoothReadoutWF E) (twoModeStateF E mu) = (12 / 25) * (1 - mu)`:
  have hinner : meanInnerCF (smoothReadoutWF E) (twoModeStateF E mu) =
      cscaleF (12 * ((5 : F)⁻¹ * (5 : F)⁻¹)) (csubF coneF mu) := by
    unfold meanInnerCF
    have hsumZ : sumFinCF (fun x : Fin p => cpowF E.z x.val) = czeroF := E.hSum
    have hsumZconj : sumFinCF (fun x : Fin p => cconjF (cpowF E.z x.val)) = czeroF := by
      have h1 : sumFinCF (fun x : Fin p => cconjF (cpowF E.z x.val)) =
          cconjF (sumFinCF (fun x : Fin p => cpowF E.z x.val)) :=
        (sumFin_hom czeroF caddF czeroF caddF cconjF
          (by simp only [czeroF, cconjF]; apply complexOf_ext <;> cring)
          (fun a b => by simp only [caddF, cconjF]; apply complexOf_ext <;> cring) _).symm
      rw [h1, hsumZ]; simp only [czeroF, cconjF]; apply complexOf_ext <;> cring
    have hterm : ∀ x : Fin p,
        cmulF (cconjF (smoothReadoutWF E x)) (twoModeStateF E mu x) =
        caddF (cscaleF ((5 : F)⁻¹ * (5 : F)⁻¹) (cscaleF 12 (csubF coneF mu)))
              (cscaleF ((5 : F)⁻¹ * (5 : F)⁻¹)
                (caddF (cmulF (cscaleF 16 mu) (cpowF E.z x.val))
                       (cscaleF (-9) (cconjF (cpowF E.z x.val))))) := by
      intro x
      have hu : cnormF (cpowF E.z x.val) = 1 := cnormF_pow_unit E.hUnit x.val
      simp only [cnormF] at hu
      simp only [smoothReadoutWF, twoModeStateF, chiF, Nat.zero_mul, Nat.one_mul, cpowF, coneF,
        cscaleF, csubF, caddF, cmulF, cconjF]
      have h12 : (12 : F) = 4 * 3 := (f_ofNat_mul 4 3).symm
      have h16 : (16 : F) = 4 * 4 := (f_ofNat_mul 4 4).symm
      have h9 : (9 : F) = 3 * 3 := (f_ofNat_mul 3 3).symm
      let zr := (cpowF E.z x.val).re
      let zi := (cpowF E.z x.val).im
      let u := mu.re * zr - mu.im * zi
      let v := mu.re * zi + mu.im * zr
      have hu' : zr * zr + zi * zi = 1 := hu
      have hre_dot : zr * u + zi * v = mu.re := by
        dsimp [u, v]
        calc zr * (mu.re * zr - mu.im * zi) + zi * (mu.re * zi + mu.im * zr)
          _ = (-(mu.im * zr * zi) + mu.im * zr * zi) + mu.re * (zr * zr + zi * zi) := by f_ac
          _ = mu.re := by rw [AddCommGroup.neg_add_cancel, AddCommMonoid.zero_add, hu', Semiring.mul_one]
      have him_dot : zr * v - zi * u = mu.im := by
        dsimp [u, v]
        calc zr * (mu.re * zi + mu.im * zr) - zi * (mu.re * zr - mu.im * zi)
          _ = (-(mu.re * zr * zi) + mu.re * zr * zi) + mu.im * (zr * zr + zi * zi) := by f_ac
          _ = mu.im := by rw [AddCommGroup.neg_add_cancel, AddCommMonoid.zero_add, hu', Semiring.mul_one]
      apply complexOf_ext
      · change (5 : F)⁻¹ * (4 * 1 - 3 * zr) * ((5 : F)⁻¹ * (3 * 1 + 4 * u)) -
               -((5 : F)⁻¹ * (4 * 0 - 3 * zi)) * ((5 : F)⁻¹ * (3 * 0 + 4 * v)) =
               (5 : F)⁻¹ * (5 : F)⁻¹ * (12 * (1 - mu.re)) +
               (5 : F)⁻¹ * (5 : F)⁻¹ * (16 * mu.re * zr - 16 * mu.im * zi + -9 * zr)
        have hfac : (5 : F)⁻¹ * (4 * 1 - 3 * zr) * ((5 : F)⁻¹ * (3 * 1 + 4 * u)) -
                    -((5 : F)⁻¹ * (4 * 0 - 3 * zi)) * ((5 : F)⁻¹ * (3 * 0 + 4 * v)) =
                    (5 : F)⁻¹ * (5 : F)⁻¹ * ((4 - 3 * zr) * (3 + 4 * u) + (-3 * zi) * (4 * v)) := by f_ac
        have hinner : (4 - 3 * zr) * (3 + 4 * u) + (-3 * zi) * (4 * v) =
            12 * (1 - (zr * u + zi * v)) + (16 * u + (-9) * zr) := by
          have hA : (4 - 3 * zr) * (3 + 4 * u) = 12 + 16 * u + (-(9 * zr) + -(12 * (zr * u))) := by
            rw [h12, h16, h9]; f_ac
          have hB : (-3 * zi) * (4 * v) = -(12 * (zi * v)) := by
            rw [h12]; f_ac
          have hC : 12 * (1 - (zr * u + zi * v)) = 12 + (-(12 * (zr * u)) + -(12 * (zi * v))) := by f_ac
          have hD : (-9 : F) * zr = -(9 * zr) := Ring.neg_mul 9 zr
          rw [hA, hB, hC, hD]; ac_rfl
        have h16u : 16 * u = 16 * mu.re * zr - 16 * mu.im * zi := by dsimp [u]; f_ac
        rw [hfac, hinner, hre_dot, h16u, Semiring.left_distrib]
      · change (5 : F)⁻¹ * (4 * 1 - 3 * zr) * ((5 : F)⁻¹ * (3 * 0 + 4 * v)) +
               -((5 : F)⁻¹ * (4 * 0 - 3 * zi)) * ((5 : F)⁻¹ * (3 * 1 + 4 * u)) =
               (5 : F)⁻¹ * (5 : F)⁻¹ * (12 * (0 - mu.im)) +
               (5 : F)⁻¹ * (5 : F)⁻¹ * (16 * mu.re * zi + 16 * mu.im * zr + -9 * -zi)
        have hfac : (5 : F)⁻¹ * (4 * 1 - 3 * zr) * ((5 : F)⁻¹ * (3 * 0 + 4 * v)) +
                    -((5 : F)⁻¹ * (4 * 0 - 3 * zi)) * ((5 : F)⁻¹ * (3 * 1 + 4 * u)) =
                    (5 : F)⁻¹ * (5 : F)⁻¹ * ((4 - 3 * zr) * (4 * v) + (3 * zi) * (3 + 4 * u)) := by f_ac
        have hinner : (4 - 3 * zr) * (4 * v) + (3 * zi) * (3 + 4 * u) =
            12 * (0 - (zr * v - zi * u)) + (16 * v + (-9) * -zi) := by
          have hA : (4 - 3 * zr) * (4 * v) = 16 * v + -(12 * (zr * v)) := by
            rw [h12, h16]; f_ac
          have hB : (3 * zi) * (3 + 4 * u) = 9 * zi + 12 * (zi * u) := by
            rw [h12, h9]; f_ac
          have hC : 12 * (0 - (zr * v - zi * u)) = -(12 * (zr * v)) + 12 * (zi * u) := by f_ac
          have hD : (-9 : F) * -zi = 9 * zi := by
            rw [Ring.neg_mul, Ring.mul_neg, AddCommGroup.neg_neg]
          rw [hA, hB, hC, hD]; ac_rfl
        have h16v : 16 * v = 16 * mu.re * zi + 16 * mu.im * zr := by dsimp [v]; f_ac
        rw [hfac, hinner, him_dot, h16v, Semiring.left_distrib]
    rw [sumFinCF_congr _ _ hterm, sumFinCF_add]
    have hconst : sumFinCF (fun _ : Fin p => cscaleF ((5 : F)⁻¹ * (5 : F)⁻¹) (cscaleF 12 (csubF coneF mu))) =
        cscaleF (natToF F p) (cscaleF ((5 : F)⁻¹ * (5 : F)⁻¹) (cscaleF 12 (csubF coneF mu))) := by
      apply complexOf_ext
      · rw [sumFinCF_re, sumFinF_const]; rfl
      · rw [sumFinCF_im, sumFinF_const]; rfl
    have hzeroPart : sumFinCF (fun x : Fin p =>
        cscaleF ((5 : F)⁻¹ * (5 : F)⁻¹)
          (caddF (cmulF (cscaleF 16 mu) (cpowF E.z x.val)) (cscaleF (-9) (cconjF (cpowF E.z x.val))))) = czeroF := by
      have hsc : ∀ (r : F) (g : Fin p → ComplexOf F),
          sumFinCF (fun x => cscaleF r (g x)) = cscaleF r (sumFinCF g) := by
        intro r g
        apply complexOf_ext
        · rw [sumFinCF_re]; dsimp only [cscaleF]; rw [sumFinF_mul_left, ← sumFinCF_re]
        · rw [sumFinCF_im]; dsimp only [cscaleF]; rw [sumFinF_mul_left, ← sumFinCF_im]
      rw [hsc, sumFinCF_add, sumFinCF_mul_left, hsumZ, cmulF_zero, hsc, hsumZconj]
      simp only [cscaleF, caddF, czeroF]; apply complexOf_ext <;> cring
    rw [hconst, hzeroPart, caddF_zero]
    simp only [cscaleF]
    have hpp : (natToF F p)⁻¹ * natToF F p = 1 := by
      rw [CommRing.mul_comm, Field.mul_inv_cancel hpNe]
    apply complexOf_ext
    · calc (natToF F p)⁻¹ * (natToF F p * ((5 : F)⁻¹ * (5 : F)⁻¹ * (12 * (csubF coneF mu).re)))
        _ = ((natToF F p)⁻¹ * natToF F p) * (12 * ((5 : F)⁻¹ * (5 : F)⁻¹) * (csubF coneF mu).re) := by cring
        _ = 12 * ((5 : F)⁻¹ * (5 : F)⁻¹) * (csubF coneF mu).re := by rw [hpp, Semiring.one_mul]
    · calc (natToF F p)⁻¹ * (natToF F p * ((5 : F)⁻¹ * (5 : F)⁻¹ * (12 * (csubF coneF mu).im)))
        _ = ((natToF F p)⁻¹ * natToF F p) * (12 * ((5 : F)⁻¹ * (5 : F)⁻¹) * (csubF coneF mu).im) := by cring
        _ = 12 * ((5 : F)⁻¹ * (5 : F)⁻¹) * (csubF coneF mu).im := by rw [hpp, Semiring.one_mul]
  unfold readoutProbF
  rw [hinner]
  have h625 : ((5 : F)⁻¹ * (5 : F)⁻¹) * ((5 : F)⁻¹ * (5 : F)⁻¹) = (625 : F)⁻¹ := by
    have h54 : (5 : F) * 5 * 5 * 5 = 625 := by rw [f_ofNat_mul, f_ofNat_mul, f_ofNat_mul]
    have h625ne : (625 : F) ≠ 0 := by
      rw [← h54]
      intro hz
      cases f_mul_eq_zero hz with
      | inr h => exact h5Ne h
      | inl h =>
        cases f_mul_eq_zero h with
        | inr h => exact h5Ne h
        | inl h =>
          cases f_mul_eq_zero h with
          | inl h => exact h5Ne h
          | inr h => exact h5Ne h
    have hprod : ((5 : F)⁻¹ * (5 : F)⁻¹ * ((5 : F)⁻¹ * (5 : F)⁻¹)) * 625 = 1 := by
      rw [← h54]
      calc (5 : F)⁻¹ * (5 : F)⁻¹ * ((5 : F)⁻¹ * (5 : F)⁻¹) * (5 * 5 * 5 * 5)
        _ = ((5 : F)⁻¹ * 5) * ((5 : F)⁻¹ * 5) * ((5 : F)⁻¹ * 5) * ((5 : F)⁻¹ * 5) := by cring
        _ = 1 := by rw [CommRing.mul_comm (5 : F)⁻¹, Field.mul_inv_cancel h5Ne]; cring
    calc (5 : F)⁻¹ * (5 : F)⁻¹ * ((5 : F)⁻¹ * (5 : F)⁻¹)
      _ = ((5 : F)⁻¹ * (5 : F)⁻¹ * ((5 : F)⁻¹ * (5 : F)⁻¹)) * (625 * (625 : F)⁻¹) := by
        rw [Field.mul_inv_cancel h625ne, Semiring.mul_one]
      _ = (((5 : F)⁻¹ * (5 : F)⁻¹ * ((5 : F)⁻¹ * (5 : F)⁻¹)) * 625) * (625 : F)⁻¹ := by cring
      _ = (625 : F)⁻¹ := by rw [hprod, Semiring.one_mul]
  simp only [cnormF, cscaleF, Field.div_eq_mul_inv]
  calc (12 * ((5 : F)⁻¹ * (5 : F)⁻¹) * (csubF coneF mu).re) * (12 * ((5 : F)⁻¹ * (5 : F)⁻¹) * (csubF coneF mu).re) +
       (12 * ((5 : F)⁻¹ * (5 : F)⁻¹) * (csubF coneF mu).im) * (12 * ((5 : F)⁻¹ * (5 : F)⁻¹) * (csubF coneF mu).im)
    _ = 144 * (((5 : F)⁻¹ * (5 : F)⁻¹) * ((5 : F)⁻¹ * (5 : F)⁻¹)) *
        ((csubF coneF mu).re * (csubF coneF mu).re + (csubF coneF mu).im * (csubF coneF mu).im) := by
      rw [← f_ofNat_mul 12 12]; f_expand; ac_rfl
    _ = 144 * (625 : F)⁻¹ * ((csubF coneF mu).re * (csubF coneF mu).re + (csubF coneF mu).im * (csubF coneF mu).im) := by
      rw [h625]

/-- `DER-15001` (4a): Uniform regularity budget for the smooth two-mode test state
`psi = (3 chi_0 + 4 chi_1) / 5`: `E_p(H_p^3 psi) = (16 / 25) * lambda^6 <= (16 / 25) * 64^6`
for every `p >= 5` and any small-angle embedding `E`. -/
theorem der15001_smooth_regularity_budget {p : Nat} (hp : 5 ≤ p) (E : SmallAngleEmbedding p F) :
    meanNormSqF (lapPowF (by omega) 3 (smoothPsiF E)) = ((16 : F) / 25) * powF (embLambda E) 6 ∧
    meanNormSqF (lapPowF (by omega) 3 (smoothPsiF E)) ≤ ((16 : F) / 25) * powF (64 : F) 6 := by
  have hpPos : 0 < p := by omega
  have hpNe : natToF F p ≠ 0 := Preorder.ne_of_gt (natToF_pos hpPos)
  have h5Ne : (5 : F) ≠ 0 := Preorder.ne_of_gt (natToF_pos (F := F) (by decide))
  have hpsi : smoothPsiF E = twoModeStateF E coneF := by
    funext x; simp only [smoothPsiF, twoModeStateF, coneF_mul]
  have hlap1 : lapOpF hpPos (smoothPsiF E) =
      fun x => cscaleF ((5 : F)⁻¹ * 4 * embLambda E) (chiF E 1 x) := by
    rw [hpsi, lapOpF_twoModeState hpPos E coneF]
    funext x; rw [coneF_mul]
  have hlapScale : ∀ (c : F),
      lapOpF hpPos (fun x => cscaleF c (chiF E 1 x)) =
        fun x => cscaleF (c * embLambda E) (chiF E 1 x) := by
    intro c
    have h1 : (fun x => cscaleF c (chiF E 1 x)) =
        fun x => caddF (cmulF (cofF c) (chiF E 1 x)) (cmulF czeroF (chiF E 0 x)) := by
      funext x; simp only [cscaleF, caddF, cmulF, cofF, czeroF]; apply complexOf_ext <;> cring
    rw [h1, lapOpF_linear_comb hpPos, lapOpF_chi1 hpPos E, lapOpF_chi0 hpPos E]
    funext x; simp only [cscaleF, caddF, cmulF, cofF, czeroF]; apply complexOf_ext <;> cring
  have hlap3 : lapPowF hpPos 3 (smoothPsiF E) =
      fun x => cscaleF ((5 : F)⁻¹ * 4 * powF (embLambda E) 3) (chiF E 1 x) := by
    simp only [lapPowF, hlap1, hlapScale]
    funext x; simp only [powF, cscaleF]; apply complexOf_ext <;> cring
  have hEq : meanNormSqF (lapPowF hpPos 3 (smoothPsiF E)) = ((16 : F) / 25) * powF (embLambda E) 6 := by
    rw [hlap3]
    unfold meanNormSqF
    have hterm : ∀ x : Fin p,
        cnormF (cscaleF ((5 : F)⁻¹ * 4 * powF (embLambda E) 3) (chiF E 1 x)) =
        ((16 : F) / 25) * powF (embLambda E) 6 := by
      intro x
      have hu : cnormF (chiF E 1 x) = 1 := cnormF_pow_unit E.hUnit (1 * x.val)
      have h25 : (5 : F)⁻¹ * (5 : F)⁻¹ = (25 : F)⁻¹ := by
        have h25eq : (25 : F) = 5 * 5 := (f_ofNat_mul 5 5).symm
        have h25ne : (25 : F) ≠ 0 := by
          rw [h25eq]; intro hz; cases f_mul_eq_zero hz <;> exact h5Ne (by assumption)
        have hp1 : ((5 : F)⁻¹ * (5 : F)⁻¹) * 25 = 1 := by
          rw [h25eq]
          calc (5 : F)⁻¹ * (5 : F)⁻¹ * (5 * 5) = ((5 : F)⁻¹ * 5) * ((5 : F)⁻¹ * 5) := by f_expand; ac_rfl
            _ = 1 := by rw [CommRing.mul_comm (5 : F)⁻¹, Field.mul_inv_cancel h5Ne]; cring
        calc (5 : F)⁻¹ * (5 : F)⁻¹ = ((5 : F)⁻¹ * (5 : F)⁻¹) * (25 * (25 : F)⁻¹) := by
              rw [Field.mul_inv_cancel h25ne, Semiring.mul_one]
          _ = (((5 : F)⁻¹ * (5 : F)⁻¹) * 25) * (25 : F)⁻¹ := by cring
          _ = (25 : F)⁻¹ := by rw [hp1, Semiring.one_mul]
      simp only [cnormF] at hu
      simp only [cnormF, cscaleF, Field.div_eq_mul_inv, powF]
      calc (5 : F)⁻¹ * 4 * (1 * embLambda E * embLambda E * embLambda E) * (chiF E 1 x).re *
            ((5 : F)⁻¹ * 4 * (1 * embLambda E * embLambda E * embLambda E) * (chiF E 1 x).re) +
           (5 : F)⁻¹ * 4 * (1 * embLambda E * embLambda E * embLambda E) * (chiF E 1 x).im *
            ((5 : F)⁻¹ * 4 * (1 * embLambda E * embLambda E * embLambda E) * (chiF E 1 x).im)
        _ = 16 * ((5 : F)⁻¹ * (5 : F)⁻¹) * (1 * embLambda E * embLambda E * embLambda E * embLambda E * embLambda E * embLambda E) *
            ((chiF E 1 x).re * (chiF E 1 x).re + (chiF E 1 x).im * (chiF E 1 x).im) := by
          rw [← f_ofNat_mul 4 4]; f_expand; ac_rfl
        _ = 16 * (25 : F)⁻¹ * (1 * embLambda E * embLambda E * embLambda E * embLambda E * embLambda E * embLambda E) := by
          rw [h25, hu, Semiring.mul_one]
    rw [sumFinF_congr _ _ hterm, sumFinF_const, ← Semiring.mul_assoc,
      CommRing.mul_comm (natToF F p)⁻¹, Field.mul_inv_cancel hpNe, Semiring.one_mul]
  refine ⟨hEq, ?_⟩
  rw [hEq]
  have h16_25 : (0 : F) ≤ (16 : F) / 25 := by
    have h16 : (0 : F) ≤ 16 := natToF_nonneg 16
    have h25 : (0 : F) < 25 := natToF_pos (by decide)
    rw [Field.div_eq_mul_inv]
    exact mul_nonneg h16 (Preorder.le_of_lt (inv_pos h25))
  have hlam0 : (0 : F) ≤ embLambda E :=
    Std.IsPreorder.le_trans _ _ _ (Preorder.le_of_lt OrderedRing.zero_lt_one) E.hLamLo
  have h64k : ∀ k : Nat, (0 : F) ≤ powF (64 : F) k := by
    intro k
    induction k with
    | zero => exact Preorder.le_of_lt OrderedRing.zero_lt_one
    | succ j ihj =>
      rw [powF]
      have h64nn : (0 : F) ≤ 64 := Std.IsPreorder.le_trans _ _ _ hlam0 E.hLamHi
      exact mul_nonneg ihj h64nn
  have hpowLe : ∀ n, powF (embLambda E) n ≤ powF (64 : F) n := by
    intro n
    induction n with
    | zero => exact Std.IsPreorder.le_refl 1
    | succ k ih =>
      simp only [powF]
      exact Std.IsPreorder.le_trans _ _ _ (mul_le_right ih hlam0) (mul_le_left E.hLamHi (h64k k))
  exact mul_le_left (hpowLe 6) h16_25

/-- Fixed-time step size `tau = (1 / 64) / p^2 = (64 * p^2)^{-1}` for the smooth two-mode comparison. -/
def smoothTau (F : Type) [Field F] (p : Nat) : F :=
  ((64 : F) * natToF F (p * p))⁻¹

/-- `DER-15001` (4b): Smooth two-mode one-slice positive bound (`T = 1/64, M = p^2, tau = 1/(64 p^2)`):
at `a = 4^{-1} mod p` (`mu_V = conj z`) vs one Cayley step (`mu_U = cayley1F (tau * lambda)`),
`0 <= P(V psi) - P(U psi) <= 18432 / (625 p^2)` uniformly for all `p >= 5`. -/
theorem der15001_smooth_one_slice_positive {p : Nat} (hp : 5 ≤ p) (E : SmallAngleEmbedding p F) :
    (0 : F) ≤ readoutProbF (smoothReadoutWF E) (twoModeStateF E (cconjF E.z)) -
              readoutProbF (smoothReadoutWF E) (twoModeStateF E (cayley1F (smoothTau F p * embLambda E))) ∧
    readoutProbF (smoothReadoutWF E) (twoModeStateF E (cconjF E.z)) -
      readoutProbF (smoothReadoutWF E) (twoModeStateF E (cayley1F (smoothTau F p * embLambda E))) ≤
      (18432 : F) / ((625 : F) * natToF F (p * p)) := by
  have hpPos : 0 < p := by omega
  have hp2Pos : (0 : F) < natToF F (p * p) := natToF_pos (Nat.mul_pos hpPos hpPos)
  have hp2Ne : natToF F (p * p) ≠ 0 := Preorder.ne_of_gt hp2Pos
  have h5Pos : (0 : F) < 5 := natToF_pos (by decide)
  have h25Pos : (0 : F) < 25 := natToF_pos (by decide)
  have h64Pos : (0 : F) < 64 := natToF_pos (by decide)
  have h625Pos : (0 : F) < 625 := natToF_pos (by decide)
  have h144_625_nn : (0 : F) ≤ (144 : F) / 625 := by
    rw [Field.div_eq_mul_inv]
    exact mul_nonneg (natToF_nonneg 144) (Preorder.le_of_lt (inv_pos h625Pos))
  let tau : F := smoothTau F p
  let pV : F := readoutProbF (smoothReadoutWF E) (twoModeStateF E (cconjF E.z))
  let pU : F := readoutProbF (smoothReadoutWF E) (twoModeStateF E (cayley1F (tau * embLambda E)))
  change (0 : F) ≤ pV - pU ∧ pV - pU ≤ (18432 : F) / ((625 : F) * natToF F (p * p))
  have hpVEq : pV = ((144 : F) / 625) * (2 * embLambda E / natToF F (p * p)) := by
    dsimp [pV]
    rw [readoutProbF_twoModeState hpPos E (cconjF E.z)]
    congr 1
    have hu := E.hUnit
    simp only [cnormF] at hu
    have h1 : cnormF (csubF coneF (cconjF E.z)) = 2 * (1 - E.z.re) := by
      simp only [cnormF, csubF, coneF, cconjF]
      calc (1 - E.z.re) * (1 - E.z.re) + (0 - -E.z.im) * (0 - -E.z.im)
        _ = 1 - 2 * E.z.re + (E.z.re * E.z.re + E.z.im * E.z.im) := by cring
        _ = 2 * (1 - E.z.re) := by rw [hu, f_two_mul, f_two_mul]; f_ac
    rw [h1, embLambda, Field.div_eq_mul_inv]
    calc 2 * (1 - E.z.re)
      _ = 2 * (1 - E.z.re) * (natToF F (p * p) * (natToF F (p * p))⁻¹) := by
        rw [Field.mul_inv_cancel hp2Ne, Semiring.mul_one]
      _ = 2 * (natToF F (p * p) * (1 - E.z.re)) * (natToF F (p * p))⁻¹ := by cring
  have hpUEq : pU = ((144 : F) / 625) * (4 * (tau * embLambda E) * (tau * embLambda E) /
      (4 + (tau * embLambda E) * (tau * embLambda E))) := by
    dsimp [pU]
    rw [readoutProbF_twoModeState hpPos E, cayley1F_one_sub_norm]
  have hpUnn : (0 : F) ≤ pU := by
    dsimp [pU, readoutProbF]; exact cnormF_nonneg _
  have hpUleV : pU ≤ pV := by
    rw [hpUEq, hpVEq]
    apply mul_le_left _ h144_625_nn
    let a := tau * embLambda E
    have hdenGe4 : (4 : F) ≤ 4 + a * a := by
      have h := f_add_le_add (Std.IsPreorder.le_refl (4 : F)) (f_sq_nonneg a)
      rw [AddCommMonoid.add_zero] at h; exact h
    have hdenPos : (0 : F) < 4 + a * a := Preorder.lt_of_lt_of_le (f_four_pos (F := F)) hdenGe4
    have hstep1 : 4 * a * a / (4 + a * a) ≤ a * a := by
      rw [f_div_le_iff hdenPos]
      have h1 := mul_le_right hdenGe4 (f_sq_nonneg a)
      have heq1 : (4 : F) * (a * a) = 4 * a * a := by cring
      have heq2 : (4 + a * a) * (a * a) = a * a * (4 + a * a) := by cring
      rw [heq1, heq2] at h1; exact h1
    have hstep2 : a * a ≤ 2 * embLambda E / natToF F (p * p) := by
      rw [f_le_div_iff hp2Pos]
      have hlamNn : (0 : F) ≤ embLambda E :=
        Std.IsPreorder.le_trans _ _ _ (Preorder.le_of_lt OrderedRing.zero_lt_one) E.hLamLo
      have hp2Ge25 : (25 : F) ≤ natToF F (p * p) := natToF_le (Nat.mul_le_mul hp hp)
      have hdenPos2 : (0 : F) < 64 * natToF F (p * p) := OrderedRing.mul_pos h64Pos hp2Pos
      have hdenNe2 : 64 * natToF F (p * p) ≠ 0 := Preorder.ne_of_gt hdenPos2
      have hdenSqPos : (0 : F) < (64 * natToF F (p * p)) * (64 * natToF F (p * p)) :=
        OrderedRing.mul_pos hdenPos2 hdenPos2
      apply f_le_of_mul_le_mul_left hdenSqPos
      have hL : (64 * natToF F (p * p)) * (64 * natToF F (p * p)) * (a * a * natToF F (p * p)) =
          embLambda E * embLambda E * natToF F (p * p) := by
        dsimp [a, tau, smoothTau]
        have hinv : (64 * natToF F (p * p)) * (64 * natToF F (p * p))⁻¹ = 1 :=
          Field.mul_inv_cancel hdenNe2
        calc (64 * natToF F (p * p)) * (64 * natToF F (p * p)) *
              ((64 * natToF F (p * p))⁻¹ * embLambda E * ((64 * natToF F (p * p))⁻¹ * embLambda E) * natToF F (p * p))
          _ = ((64 * natToF F (p * p)) * (64 * natToF F (p * p))⁻¹) *
              ((64 * natToF F (p * p)) * (64 * natToF F (p * p))⁻¹) *
              (embLambda E * embLambda E * natToF F (p * p)) := by cring
          _ = embLambda E * embLambda E * natToF F (p * p) := by rw [hinv]; cring
      rw [hL]
      have hlam64 : embLambda E * embLambda E ≤ 64 * embLambda E := mul_le_right E.hLamHi hlamNn
      have hlam64' : embLambda E * embLambda E * natToF F (p * p) ≤ 64 * embLambda E * natToF F (p * p) :=
        mul_le_right hlam64 (Preorder.le_of_lt hp2Pos)
      have h1le : (1 : F) ≤ 128 * natToF F (p * p) := by
        have h128 : (1 : F) ≤ 128 := natToF_le (by decide)
        have h25ge1 : (1 : F) ≤ natToF F (p * p) := natToF_le (Nat.mul_pos hpPos hpPos)
        have hmul := mul_le_left h25ge1 (Preorder.le_of_lt (natToF_pos (F := F) (by decide : 0 < 128)))
        rw [Semiring.mul_one] at hmul
        exact Std.IsPreorder.le_trans _ _ _ h128 hmul
      have h2 := mul_le_right h1le (mul_nonneg (Preorder.le_of_lt h64Pos) (mul_nonneg hlamNn (Preorder.le_of_lt hp2Pos)))
      have hR : 128 * natToF F (p * p) * (64 * (embLambda E * natToF F (p * p))) =
          (64 * natToF F (p * p)) * (64 * natToF F (p * p)) * (2 * embLambda E) := by
        rw [← f_ofNat_mul 64 2]; f_expand; ac_rfl
      have hL' : 1 * (64 * (embLambda E * natToF F (p * p))) = 64 * embLambda E * natToF F (p * p) := by cring
      rw [hL', hR] at h2
      exact Std.IsPreorder.le_trans _ _ _ hlam64' h2
    exact Std.IsPreorder.le_trans _ _ _ hstep1 hstep2
  have hpVBound : pV ≤ (18432 : F) / ((625 : F) * natToF F (p * p)) := by
    rw [hpVEq]
    have h1 := f_div_le_div_of_nonneg hp2Pos (mul_le_left E.hLamHi (Preorder.le_of_lt (f_two_pos (F := F))))
    have h2 := mul_le_left h1 h144_625_nn
    have hEq : ((144 : F) / 625) * (2 * 64 / natToF F (p * p)) =
        (18432 : F) / ((625 : F) * natToF F (p * p)) := by
      have hprod : (625 : F) * natToF F (p * p) ≠ 0 :=
        Preorder.ne_of_gt (OrderedRing.mul_pos h625Pos hp2Pos)
      have hinvMul : (625 : F)⁻¹ * (natToF F (p * p))⁻¹ = ((625 : F) * natToF F (p * p))⁻¹ := by
        have h3 : ((625 : F)⁻¹ * (natToF F (p * p))⁻¹) * (625 * natToF F (p * p)) = 1 := by
          calc (625 : F)⁻¹ * (natToF F (p * p))⁻¹ * (625 * natToF F (p * p))
            _ = ((625 : F)⁻¹ * 625) * ((natToF F (p * p))⁻¹ * natToF F (p * p)) := by cring
            _ = 1 := by
              rw [CommRing.mul_comm (625 : F)⁻¹, Field.mul_inv_cancel (Preorder.ne_of_gt h625Pos),
                CommRing.mul_comm (natToF F (p * p))⁻¹, Field.mul_inv_cancel hp2Ne, Semiring.mul_one]
        calc (625 : F)⁻¹ * (natToF F (p * p))⁻¹
          _ = ((625 : F)⁻¹ * (natToF F (p * p))⁻¹) * ((625 * natToF F (p * p)) * (625 * natToF F (p * p))⁻¹) := by
            rw [Field.mul_inv_cancel hprod, Semiring.mul_one]
          _ = (((625 : F)⁻¹ * (natToF F (p * p))⁻¹) * (625 * natToF F (p * p))) * (625 * natToF F (p * p))⁻¹ := by cring
          _ = (625 * natToF F (p * p))⁻¹ := by rw [h3, Semiring.one_mul]
      simp only [Field.div_eq_mul_inv]
      have h18432 : (144 : F) * (2 * 64) = 18432 := by rw [f_ofNat_mul, f_ofNat_mul]
      calc 144 * (625 : F)⁻¹ * (2 * 64 * (natToF F (p * p))⁻¹)
        _ = 18432 * ((625 : F)⁻¹ * (natToF F (p * p))⁻¹) := by rw [← h18432]; f_expand; ac_rfl
        _ = 18432 * (625 * natToF F (p * p))⁻¹ := by rw [hinvMul]
    rw [hEq] at h2; exact h2
  refine ⟨OrderedAdd.sub_nonneg_iff.mpr hpUleV, ?_⟩
  have hsubLe : pV - pU ≤ pV := by
    have hneg : -pU ≤ 0 := by
      have h := OrderedAdd.add_le_left hpUnn (-pU)
      rw [AddCommMonoid.zero_add, AddCommGroup.add_neg_cancel] at h; exact h
    have h := f_add_le_add (Std.IsPreorder.le_refl pV) hneg
    rw [AddCommMonoid.add_zero, ← Ring.sub_eq_add_neg] at h; exact h
  exact Std.IsPreorder.le_trans _ _ _ hsubLe hpVBound

/-- `DER-15001` (4c): Smooth two-mode fixed-time negative (`T = 1/64, M = p^2`, all `p >= 5`):
since `V^{p^2} psi = psi` (from `V^p = I`), dense readout vanishes (`P(V^{p^2} psi) = 0`),
whereas `p^2`-step Cayley evolution satisfies `9 / 640000 <= P(U^{p^2} psi)` uniformly in `p >= 5`. -/
theorem der15001_smooth_fixed_time_negative {p : Nat} (hp : 5 ≤ p) (E : SmallAngleEmbedding p F) :
    readoutProbF (smoothReadoutWF E) (twoModeStateF E coneF) = 0 ∧
    (9 : F) / 640000 ≤
      readoutProbF (smoothReadoutWF E)
        (twoModeStateF E (cpowF (cayley1F (smoothTau F p * embLambda E)) (p * p))) := by
  have hpPos : 0 < p := by omega
  have hp2Pos : (0 : F) < natToF F (p * p) := natToF_pos (Nat.mul_pos hpPos hpPos)
  have hp2Ne : natToF F (p * p) ≠ 0 := Preorder.ne_of_gt hp2Pos
  have h64Pos : (0 : F) < 64 := natToF_pos (by decide)
  have h64Ne : (64 : F) ≠ 0 := Preorder.ne_of_gt h64Pos
  let tau : F := smoothTau F p
  change readoutProbF (smoothReadoutWF E) (twoModeStateF E coneF) = 0 ∧
    (9 : F) / 640000 ≤
      readoutProbF (smoothReadoutWF E) (twoModeStateF E (cpowF (cayley1F (tau * embLambda E)) (p * p)))
  constructor
  · rw [readoutProbF_twoModeState hpPos E coneF]
    have h0 : csubF (coneF (F := F)) coneF = czeroF := by
      simp only [csubF, coneF, czeroF]; apply complexOf_ext <;> cring
    rw [h0]; simp only [cnormF, czeroF]; cring
  · rw [readoutProbF_twoModeState hpPos E]
    let u : F := tau * embLambda E
    let s : F := embLambda E / 64
    have hMu : natToF F (p * p) * u = s := by
      dsimp [u, s, tau, smoothTau]
      have hprod : (64 : F) * natToF F (p * p) ≠ 0 := Preorder.ne_of_gt (OrderedRing.mul_pos h64Pos hp2Pos)
      have hinv : (64 : F) * natToF F (p * p) * ((64 : F) * natToF F (p * p))⁻¹ = 1 :=
        Field.mul_inv_cancel hprod
      rw [Field.div_eq_mul_inv]
      have hcancel : (64 : F) * (natToF F (p * p) * (((64 : F) * natToF F (p * p))⁻¹ * embLambda E)) =
          (64 : F) * (embLambda E * (64 : F)⁻¹) := by
        calc 64 * (natToF F (p * p) * ((64 * natToF F (p * p))⁻¹ * embLambda E))
          _ = (64 * natToF F (p * p) * (64 * natToF F (p * p))⁻¹) * embLambda E := by cring
          _ = embLambda E := by rw [hinv, Semiring.one_mul]
          _ = (64 * (64 : F)⁻¹) * embLambda E := by rw [Field.mul_inv_cancel h64Ne, Semiring.one_mul]
          _ = 64 * (embLambda E * (64 : F)⁻¹) := by cring
      have hmul := congrArg (fun t => (64 : F)⁻¹ * t) hcancel
      have hL : (64 : F)⁻¹ * (64 * (natToF F (p * p) * (((64 : F) * natToF F (p * p))⁻¹ * embLambda E))) =
          natToF F (p * p) * (((64 : F) * natToF F (p * p))⁻¹ * embLambda E) := by
        rw [← Semiring.mul_assoc, CommRing.mul_comm (64 : F)⁻¹, Field.mul_inv_cancel h64Ne, Semiring.one_mul]
      have hR : (64 : F)⁻¹ * (64 * (embLambda E * (64 : F)⁻¹)) = embLambda E * (64 : F)⁻¹ := by
        rw [← Semiring.mul_assoc, CommRing.mul_comm (64 : F)⁻¹, Field.mul_inv_cancel h64Ne, Semiring.one_mul]
      rw [hL, hR] at hmul; exact hmul
    have hsLo : (1 : F) / 64 ≤ s := f_div_le_div_of_nonneg h64Pos E.hLamLo
    have hsHi : s ≤ 1 := by
      dsimp [s]; rw [f_div_le_iff h64Pos, Semiring.one_mul]; exact E.hLamHi
    have hsNn : (0 : F) ≤ s :=
      Std.IsPreorder.le_trans _ _ _ (by
        rw [Field.div_eq_mul_inv]
        exact mul_nonneg (Preorder.le_of_lt OrderedRing.zero_lt_one) (Preorder.le_of_lt (inv_pos h64Pos))) hsLo
    have htele := cayley1F_iter_telescope_bound (p * p) u
    rw [hMu] at htele
    have hs2Le1 : s * s ≤ 1 := by
      have h1 := mul_le_right hsHi hsNn
      rw [Semiring.one_mul] at h1
      exact Std.IsPreorder.le_trans _ _ _ h1 hsHi
    have h4s2Le5 : 4 + s * s ≤ 5 := by
      have h := f_add_le_add (Std.IsPreorder.le_refl (4 : F)) hs2Le1
      have h41 : (4 : F) + 1 = 5 := f_ofNat_add 4 1
      rw [h41] at h; exact h
    have h4s2Pos : (0 : F) < 4 + s * s := f_add_pos_of_pos_of_nonneg (f_four_pos (F := F)) (f_sq_nonneg s)
    have h5Pos : (0 : F) < 5 := natToF_pos (by decide)
    have hcsLower : 4 * (s * s) ≤ 5 * cnormF (csubF coneF (cayley1F s)) := by
      rw [cayley1F_one_sub_norm s]
      have hmul : 4 * (s * s) * (4 + s * s) ≤ 5 * (4 * s * s) := by
        have h := mul_le_left h4s2Le5 (mul_nonneg (Preorder.le_of_lt (f_four_pos (F := F))) (f_sq_nonneg s))
        have hR : 4 * (s * s) * 5 = 5 * (4 * s * s) := by cring
        rw [hR] at h; exact h
      have hdiv := f_div_le_div_of_nonneg h4s2Pos hmul
      have hL : 4 * (s * s) * (4 + s * s) / (4 + s * s) = 4 * (s * s) := by
        rw [Field.div_eq_mul_inv, Semiring.mul_assoc, Field.mul_inv_cancel (Preorder.ne_of_gt h4s2Pos), Semiring.mul_one]
      have hR : 5 * (4 * s * s) / (4 + s * s) = 5 * (4 * s * s / (4 + s * s)) := by
        simp only [Field.div_eq_mul_inv]; cring
      rw [hL, hR] at hdiv; exact hdiv
    have hsplit : csubF coneF (cayley1F s) =
        caddF (csubF coneF (cpowF (cayley1F u) (p * p)))
              (csubF (cpowF (cayley1F u) (p * p)) (cayley1F s)) := by
      simp only [caddF, csubF]; apply complexOf_ext <;> cring
    have htri := cnormF_add_le_two_sum (csubF coneF (cpowF (cayley1F u) (p * p)))
                                       (csubF (cpowF (cayley1F u) (p * p)) (cayley1F s))
    rw [← hsplit] at htri
    have h40nn : (0 : F) ≤ 40 := natToF_nonneg 40
    have h8nn : (0 : F) ≤ 8 := natToF_nonneg 8
    have h40tri := mul_le_left htri h40nn
    have h32 : 32 * (s * s) ≤ 40 * cnormF (csubF coneF (cayley1F s)) := by
      have h := mul_le_left hcsLower h8nn
      have hL : 8 * (4 * (s * s)) = 32 * (s * s) := by rw [← Semiring.mul_assoc, f_ofNat_mul 8 4]
      have hR : 8 * (5 * cnormF (csubF coneF (cayley1F s))) = 40 * cnormF (csubF coneF (cayley1F s)) := by
        rw [← Semiring.mul_assoc, f_ofNat_mul 8 5]
      rw [hL, hR] at h; exact h
    have hchain := Std.IsPreorder.le_trans _ _ _ h32 h40tri
    have hR40 : 40 * (2 * cnormF (csubF coneF (cpowF (cayley1F u) (p * p))) +
                      2 * cnormF (csubF (cpowF (cayley1F u) (p * p)) (cayley1F s))) =
        80 * cnormF (csubF coneF (cpowF (cayley1F u) (p * p))) +
        80 * cnormF (csubF (cpowF (cayley1F u) (p * p)) (cayley1F s)) := by
      rw [Semiring.left_distrib, ← Semiring.mul_assoc, ← Semiring.mul_assoc, f_ofNat_mul 40 2]
    rw [hR40] at hchain
    have hs6LeS2 : powF s 6 ≤ s * s := by
      have hs4 : s * s * (s * s) ≤ 1 := by
        have h := mul_le_right hs2Le1 (f_sq_nonneg s)
        rw [Semiring.one_mul] at h
        exact Std.IsPreorder.le_trans _ _ _ h hs2Le1
      have h := mul_le_right hs4 (f_sq_nonneg s)
      have hL : s * s * (s * s) * (s * s) = powF s 6 := by simp only [powF]; cring
      rw [hL, Semiring.one_mul] at h; exact h
    have htele2 := Std.IsPreorder.le_trans _ _ _ htele hs6LeS2
    have h31s2 : 31 * (s * s) ≤ 80 * cnormF (csubF coneF (cpowF (cayley1F u) (p * p))) := by
      have h := f_add_le_add hchain htele2
      have h1 := OrderedAdd.sub_nonneg_iff.mpr h
      apply OrderedAdd.sub_nonneg_iff.mp
      have heq : 80 * cnormF (csubF coneF (cpowF (cayley1F u) (p * p))) - 31 * (s * s) =
          (80 * cnormF (csubF coneF (cpowF (cayley1F u) (p * p))) +
           80 * cnormF (csubF (cpowF (cayley1F u) (p * p)) (cayley1F s)) + s * s) -
          (32 * (s * s) + 80 * cnormF (csubF (cpowF (cayley1F u) (p * p)) (cayley1F s))) := by
        let A := 80 * cnormF (csubF coneF (cpowF (cayley1F u) (p * p)))
        let B := 80 * cnormF (csubF (cpowF (cayley1F u) (p * p)) (cayley1F s))
        change A - 31 * (s * s) = (A + B + s * s) - (32 * (s * s) + B)
        have h32eq : (32 : F) = 31 + 1 := (f_ofNat_add 31 1).symm
        apply f_eq_of_add_right (32 * (s * s) + B)
        have hR : (A + B + s * s) - (32 * (s * s) + B) + (32 * (s * s) + B) = A + B + s * s := by
          rw [Ring.sub_eq_add_neg, Semiring.add_assoc, AddCommGroup.neg_add_cancel, Semiring.add_zero]
        rw [hR]
        calc A - 31 * (s * s) + (32 * (s * s) + B)
          _ = A + (-(31 * (s * s)) + 31 * (s * s)) + B + s * s := by rw [h32eq]; f_ac
          _ = A + B + s * s := by rw [AddCommGroup.neg_add_cancel, Semiring.add_zero]
      rw [heq]; exact h1
    have h64s : (1 : F) ≤ 64 * s := by
      have h := (f_div_le_iff h64Pos).mp hsLo
      rw [CommRing.mul_comm] at h; exact h
    have h4096s2 : (1 : F) ≤ 4096 * (s * s) := by
      have h1 := mul_le_right h64s (Preorder.le_of_lt OrderedRing.zero_lt_one)
      have h2 := mul_le_left h64s (Std.IsPreorder.le_trans _ _ _ (Preorder.le_of_lt OrderedRing.zero_lt_one) h64s)
      have h := Std.IsPreorder.le_trans _ _ _ (by rw [Semiring.mul_one] at h1; exact h1) h2
      have hEq : (64 * s) * (64 * s) = 4096 * (s * s) := by
        rw [← f_ofNat_mul 64 64]; f_expand; ac_rfl
      rw [hEq] at h; exact h
    have h640kPos : (0 : F) < 640000 := natToF_pos (by decide)
    have h625Pos : (0 : F) < 625 := natToF_pos (by decide)
    have h80Pos : (0 : F) < 80 := natToF_pos (by decide)
    have h4096Pos : (0 : F) < 4096 := natToF_pos (by decide)
    have hScalePos : (0 : F) < 640000 * 625 * 80 * 4096 :=
      OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos h640kPos h625Pos) h80Pos) h4096Pos
    apply f_le_of_mul_le_mul_left hScalePos
    have hL : 640000 * 625 * 80 * 4096 * ((9 : F) / 640000) = 9 * 625 * 80 * 4096 := by
      rw [Field.div_eq_mul_inv]
      calc 640000 * 625 * 80 * 4096 * (9 * (640000 : F)⁻¹)
        _ = (640000 * (640000 : F)⁻¹) * (9 * 625 * 80 * 4096) := by cring
        _ = 9 * 625 * 80 * 4096 := by rw [Field.mul_inv_cancel (Preorder.ne_of_gt h640kPos), Semiring.one_mul]
    have hR : 640000 * 625 * 80 * 4096 * (((144 : F) / 625) * cnormF (csubF coneF (cpowF (cayley1F u) (p * p)))) =
        (640000 * 144 * 4096) * (80 * cnormF (csubF coneF (cpowF (cayley1F u) (p * p)))) := by
      rw [Field.div_eq_mul_inv]
      calc 640000 * 625 * 80 * 4096 * (144 * (625 : F)⁻¹ * cnormF (csubF coneF (cpowF (cayley1F u) (p * p))))
        _ = (625 * (625 : F)⁻¹) * ((640000 * 144 * 4096) * (80 * cnormF (csubF coneF (cpowF (cayley1F u) (p * p))))) := by cring
        _ = (640000 * 144 * 4096) * (80 * cnormF (csubF coneF (cpowF (cayley1F u) (p * p)))) := by
          rw [Field.mul_inv_cancel (Preorder.ne_of_gt h625Pos), Semiring.one_mul]
    rw [hL, hR]
    have hCoeffNn : (0 : F) ≤ 640000 * 144 * 4096 :=
      mul_nonneg (mul_nonneg (Preorder.le_of_lt h640kPos) (natToF_nonneg 144)) (Preorder.le_of_lt h4096Pos)
    have hstepA := mul_le_left h31s2 hCoeffNn
    have h31CoeffNn : (0 : F) ≤ 640000 * 144 * 31 :=
      mul_nonneg (mul_nonneg (Preorder.le_of_lt h640kPos) (natToF_nonneg 144)) (natToF_nonneg 31)
    have hstepB := mul_le_left h4096s2 h31CoeffNn
    have hEqB : 640000 * 144 * 31 * (4096 * (s * s)) = 640000 * 144 * 4096 * (31 * (s * s)) := by cring
    rw [Semiring.mul_one, hEqB] at hstepB
    have hNum : (9 : F) * 625 * 80 * 4096 ≤ 640000 * 144 * 31 := by
      have hdiff : (640000 : F) * 144 * 31 - 9 * 625 * 80 * 4096 = 99 * (3200 * 3200) := by
        apply f_eq_of_add_right ((9 : F) * 625 * 80 * 4096)
        rw [Ring.sub_eq_add_neg, Semiring.add_assoc, AddCommGroup.neg_add_cancel, Semiring.add_zero,
          f_ofNat_mul 640000 144, f_ofNat_mul,
          f_ofNat_mul 3200 3200, f_ofNat_mul 99,
          f_ofNat_mul 9 625, f_ofNat_mul, f_ofNat_mul,
          f_ofNat_add]
      apply OrderedAdd.sub_nonneg_iff.mp
      rw [hdiff]
      exact mul_nonneg (natToF_nonneg 99) (f_sq_nonneg 3200)
    exact Std.IsPreorder.le_trans _ _ _ hNum (Std.IsPreorder.le_trans _ _ _ hstepB hstepA)

/-! #### Section 4: `DER-15002` — Explicit-Gap Action Cancellation vs First-Quadrant Countermodel -/

/-- Linear-action phase sum `D = sum_{j < K} z^{s0 + j * d}` over `ComplexOf F`. -/
def actionPhaseSum (z : ComplexOf F) (s0 d K : Nat) : ComplexOf F :=
  sumFinCF (fun j : Fin K => cpowF z (s0 + j.val * d))

/-- `DER-15002` (1): Exact telescoping identity `(q - 1) * D = z^{s0} * (q^K - 1)` for `q = z^d`. -/
theorem der15002_geometric_sum_identity (z : ComplexOf F) (s0 d K : Nat) :
    cmulF (csubF (cpowF z d) coneF) (actionPhaseSum z s0 d K) =
      cmulF (cpowF z s0) (csubF (cpowF (cpowF z d) K) coneF) := by
  induction K with
  | zero =>
    simp only [actionPhaseSum, sumFinCF, sumFin, sumFinAux, cpowF, cmulF_zero]
    have h0 : csubF (coneF (F := F)) coneF = czeroF := by
      simp only [csubF, coneF, czeroF]; apply complexOf_ext <;> cring
    rw [h0, cmulF_zero]
  | succ k ih =>
    unfold actionPhaseSum
    rw [sumFinCF_succ, cmulF_add]
    change caddF (cmulF (csubF (cpowF z d) coneF) (actionPhaseSum z s0 d k))
                 (cmulF (csubF (cpowF z d) coneF) (cpowF z (s0 + k * d))) =
           cmulF (cpowF z s0) (csubF (cpowF (cpowF z d) (k + 1)) coneF)
    rw [ih]
    have hterm : cpowF z (s0 + k * d) = cmulF (cpowF z s0) (cpowF (cpowF z d) k) := by
      rw [cpowF_add, Nat.mul_comm k d, cpowF_mul]
    rw [hterm, cpowF]
    let A := cpowF z s0
    let B := cpowF (cpowF z d) k
    let q := cpowF z d
    change caddF (cmulF A (csubF B coneF)) (cmulF (csubF q coneF) (cmulF A B)) =
      cmulF A (csubF (cmulF B q) coneF)
    have hcancel : ∀ u v w : ComplexOf F, caddF (csubF u v) (csubF w u) = csubF w v := by
      intro u v w; simp only [caddF, csubF]; apply complexOf_ext <;> cring
    have h2 : cmulF (csubF q coneF) (cmulF A B) = csubF (cmulF A (cmulF B q)) (cmulF A B) := by
      rw [cmulF_comm, cmulF_sub, cmulF_one, cmulF_assoc]
    rw [cmulF_sub, cmulF_one, h2, hcancel, cmulF_sub, cmulF_one]

/-- `DER-15002` (2): Exact parallelogram identity `|(q - 1) D|^2 + |q^K + 1|^2 = 4` on `|z|^2 = 1`. -/
theorem der15002_parallelogram_identity {z : ComplexOf F} (hz : cnormF z = 1) (s0 d K : Nat) :
    cnormF (cmulF (csubF (cpowF z d) coneF) (actionPhaseSum z s0 d K)) +
    cnormF (caddF (cpowF (cpowF z d) K) coneF) = (4 : F) := by
  rw [der15002_geometric_sum_identity, cnormF_mul, cnormF_pow_unit hz s0, Semiring.one_mul]
  have hu : cnormF (cpowF (cpowF z d) K) = 1 :=
    cnormF_pow_unit (cnormF_pow_unit hz d) K
  simp only [cnormF, csubF, caddF, coneF] at hu ⊢
  calc ((cpowF (cpowF z d) K).re - 1) * ((cpowF (cpowF z d) K).re - 1) +
       ((cpowF (cpowF z d) K).im - 0) * ((cpowF (cpowF z d) K).im - 0) +
       (((cpowF (cpowF z d) K).re + 1) * ((cpowF (cpowF z d) K).re + 1) +
        ((cpowF (cpowF z d) K).im + 0) * ((cpowF (cpowF z d) K).im + 0))
    _ = 2 * ((cpowF (cpowF z d) K).re * (cpowF (cpowF z d) K).re +
             (cpowF (cpowF z d) K).im * (cpowF (cpowF z d) K).im) + 2 := by
      have h2 : (2 : F) = 1 + 1 := (f_ofNat_add 1 1).symm
      rw [h2]; cring
    _ = 4 := by rw [hu, Semiring.mul_one, f_ofNat_add 2 2]

/-- `DER-15002` (3): Explicit-gap action cancellation `|D / K|^2 <= 4 / (g K^2)` under
certified gap `0 < g <= |z^d - 1|^2` and `0 < K`. -/
theorem der15002_explicit_gap_cancellation {z : ComplexOf F} (hz : cnormF z = 1)
    (s0 d K : Nat) (hK : 0 < K) {g : F} (hgPos : 0 < g)
    (hgLe : g ≤ cnormF (csubF (cpowF z d) coneF)) :
    cnormF (actionPhaseSum z s0 d K) / (natToF F K * natToF F K) ≤
      (4 : F) / (g * (natToF F K * natToF F K)) := by
  have hKpos : (0 : F) < natToF F K := natToF_pos hK
  have hK2pos : (0 : F) < natToF F K * natToF F K := OrderedRing.mul_pos hKpos hKpos
  have hgK2pos : (0 : F) < g * (natToF F K * natToF F K) := OrderedRing.mul_pos hgPos hK2pos
  have hpara := der15002_parallelogram_identity hz s0 d K
  have hle4 : cnormF (csubF (cpowF z d) coneF) * cnormF (actionPhaseSum z s0 d K) ≤ 4 := by
    rw [← cnormF_mul]
    have hnn := cnormF_nonneg (caddF (cpowF (cpowF z d) K) coneF)
    have h1 := f_add_le_add (Std.IsPreorder.le_refl (cnormF (cmulF (csubF (cpowF z d) coneF) (actionPhaseSum z s0 d K)))) hnn
    rw [AddCommMonoid.add_zero, hpara] at h1; exact h1
  have hgD4 : g * cnormF (actionPhaseSum z s0 d K) ≤ 4 :=
    Std.IsPreorder.le_trans _ _ _ (mul_le_right hgLe (cnormF_nonneg _)) hle4
  rw [f_div_le_iff hK2pos]
  apply f_le_of_mul_le_mul_left hgPos
  have hR : g * (4 / (g * (natToF F K * natToF F K)) * (natToF F K * natToF F K)) = 4 := by
    rw [Field.div_eq_mul_inv]
    calc g * (4 * (g * (natToF F K * natToF F K))⁻¹ * (natToF F K * natToF F K))
      _ = 4 * ((g * (natToF F K * natToF F K)) * (g * (natToF F K * natToF F K))⁻¹) := by cring
      _ = 4 := by rw [Field.mul_inv_cancel (Preorder.ne_of_gt hgK2pos), Semiring.mul_one]
  rw [hR]; exact hgD4

/-- `DER-15002` (4): First-quadrant no-fixed-gap countermodel (`N = 4K, d = 1`, `z^K = i`,
all `z^j` for `j < K` in the first quadrant): `1/2 <= |D / K|^2` AND `|z - 1|^2 <= 4 / K^2`. -/
theorem der15002_first_quadrant_countermodel {z : ComplexOf F} (hz : cnormF z = 1)
    {K : Nat} (hK : 0 < K) (hzK : cpowF z K = ciF)
    (hquad : ∀ j : Fin K, 0 ≤ (cpowF z j.val).re ∧ 0 ≤ (cpowF z j.val).im) :
    (1 : F) / 2 ≤ cnormF (actionPhaseSum z 0 1 K) / (natToF F K * natToF F K) ∧
    cnormF (csubF z coneF) ≤ (4 : F) / (natToF F K * natToF F K) := by
  have hKpos : (0 : F) < natToF F K := natToF_pos hK
  have hK2pos : (0 : F) < natToF F K * natToF F K := OrderedRing.mul_pos hKpos hKpos
  -- Step 1: On the unit circle in the first quadrant, `(c + s)^2 = 1 + 2 c s >= 1`, so `c + s >= 1`:
  have htermGe1 : ∀ j : Fin K, (1 : F) ≤ (cpowF z j.val).re + (cpowF z j.val).im := by
    intro j
    have ⟨hre, him⟩ := hquad j
    have hu : (cpowF z j.val).re * (cpowF z j.val).re + (cpowF z j.val).im * (cpowF z j.val).im = 1 :=
      cnormF_pow_unit hz j.val
    have hsq : (1 : F) * 1 ≤ ((cpowF z j.val).re + (cpowF z j.val).im) *
                             ((cpowF z j.val).re + (cpowF z j.val).im) := by
      have hexp : ((cpowF z j.val).re + (cpowF z j.val).im) * ((cpowF z j.val).re + (cpowF z j.val).im) =
          ((cpowF z j.val).re * (cpowF z j.val).re + (cpowF z j.val).im * (cpowF z j.val).im) +
          2 * ((cpowF z j.val).re * (cpowF z j.val).im) := by cring
      rw [hexp, hu, Semiring.one_mul]
      have hnn := mul_nonneg (Preorder.le_of_lt (f_two_pos (F := F))) (mul_nonneg hre him)
      have h1 := f_add_le_add (Std.IsPreorder.le_refl (1 : F)) hnn
      rw [AddCommMonoid.add_zero] at h1; exact h1
    exact f_le_of_sq_le_sq (Preorder.le_of_lt OrderedRing.zero_lt_one) (f_add_nonneg hre him) hsq
  -- Step 2: Sum over `j < K` gives `K <= D.re + D.im`, hence `K^2 <= (D.re + D.im)^2 <= 2 |D|^2`:
  let D := actionPhaseSum z 0 1 K
  have hsumGeK : natToF F K ≤ D.re + D.im := by
    have hD : D.re + D.im = sumFinF (fun j : Fin K => (cpowF z j.val).re + (cpowF z j.val).im) := by
      dsimp [D, actionPhaseSum]
      rw [sumFinCF_re, sumFinCF_im, ← sumFinF_add]
      apply sumFinF_congr; intro j
      rw [Nat.zero_add, Nat.mul_one]
    rw [hD]
    have h1 := sumFinF_le_sumFinF (fun _ : Fin K => (1 : F)) _ htermGe1
    rw [sumFinF_const, Semiring.mul_one] at h1; exact h1
  have hK2le2D : natToF F K * natToF F K ≤ 2 * cnormF D := by
    have hDnn : (0 : F) ≤ D.re + D.im := Std.IsPreorder.le_trans _ _ _ (Preorder.le_of_lt hKpos) hsumGeK
    have hsq1 := mul_le_right hsumGeK (Preorder.le_of_lt hKpos)
    have hsq2 := mul_le_left hsumGeK hDnn
    have hsq := Std.IsPreorder.le_trans _ _ _ hsq1 hsq2
    have h2D : (D.re + D.im) * (D.re + D.im) ≤ 2 * cnormF D := by
      have hdiff : 2 * cnormF D - (D.re + D.im) * (D.re + D.im) = (D.re - D.im) * (D.re - D.im) := by
        simp only [cnormF]; cring
      apply OrderedAdd.sub_nonneg_iff.mp
      rw [hdiff]; exact f_sq_nonneg _
    exact Std.IsPreorder.le_trans _ _ _ hsq h2D
  -- First conclusion: `1/2 <= |D|^2 / K^2`:
  have hPart1 : (1 : F) / 2 ≤ cnormF D / (natToF F K * natToF F K) := by
    rw [f_le_div_iff hK2pos]
    apply f_le_of_mul_le_mul_left (f_two_pos (F := F))
    have hL : 2 * ((1 : F) / 2 * (natToF F K * natToF F K)) = natToF F K * natToF F K := by
      rw [Field.div_eq_mul_inv]
      calc 2 * (1 * (2 : F)⁻¹ * (natToF F K * natToF F K))
        _ = (2 * (2 : F)⁻¹) * (natToF F K * natToF F K) := by cring
        _ = natToF F K * natToF F K := by
          rw [Field.mul_inv_cancel (Preorder.ne_of_gt (f_two_pos (F := F))), Semiring.one_mul]
    rw [hL]; exact hK2le2D
  -- Second conclusion: `|(z - 1) D|^2 = |z^K - 1|^2 = |i - 1|^2 = 2`, hence `|z - 1|^2 <= 4 / K^2`:
  have hPart2 : cnormF (csubF z coneF) ≤ (4 : F) / (natToF F K * natToF F K) := by
    have htele := der15002_geometric_sum_identity z 0 1 K
    have hz1 : cpowF z 1 = z := by simp only [cpowF, coneF_mul]
    rw [hz1] at htele
    have hnormEq : cnormF (csubF z coneF) * cnormF D = 2 := by
      rw [← cnormF_mul]
      dsimp [D]
      rw [htele, cnormF_mul, cpowF, hzK]
      simp only [cnormF, csubF, coneF, ciF]; f_expand; exact f_ofNat_add 1 1
    rw [f_le_div_iff hK2pos]
    have hmul := mul_le_left hK2le2D (cnormF_nonneg (csubF z coneF))
    have hR : cnormF (csubF z coneF) * (2 * cnormF D) = 4 := by
      calc cnormF (csubF z coneF) * (2 * cnormF D)
        _ = 2 * (cnormF (csubF z coneF) * cnormF D) := by cring
        _ = 2 * 2 := by rw [hnormEq]
        _ = 4 := f_ofNat_mul 2 2
    rw [hR] at hmul; exact hmul
  exact ⟨hPart1, hPart2⟩

end GenericOrderedField

/-! #### Constructive Linearly Ordered Quadratic Extensions `QuadExt F d` (`Q(sqrt 2)`, `Q(sqrt 5)`, `F5`) -/

section ConstructiveQuadExt

open Lean.Grind Std WitnessedDifference.ConstructiveOrderedField
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

class QuadRadicand (F : Type) [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F] [DecidableLE F] (d : F) : Prop where
  pos : 0 < d
  nosq : ∀ x : F, x * x ≠ d

/-- Constructive quadratic field extension `F(sqrt d)` represented as pairs `a + b sqrt(d)`. -/
structure QuadExt (F : Type) (d : F) where
  a : F
  b : F

theorem quadExt_ext {F : Type} {d : F} {x y : QuadExt F d} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp only at ha hb; subst ha; subst hb; rfl

def qNorm {F : Type} [Field F] {d : F} (x : QuadExt F d) : F := x.a * x.a - d * x.b * x.b
def qAdd {F : Type} [Field F] {d : F} (x y : QuadExt F d) : QuadExt F d := ⟨x.a + y.a, x.b + y.b⟩
def qNeg {F : Type} [Field F] {d : F} (x : QuadExt F d) : QuadExt F d := ⟨-x.a, -x.b⟩
def qSub {F : Type} [Field F] {d : F} (x y : QuadExt F d) : QuadExt F d := ⟨x.a - y.a, x.b - y.b⟩
def qMul {F : Type} [Field F] {d : F} (x y : QuadExt F d) : QuadExt F d :=
  ⟨x.a * y.a + d * x.b * y.b, x.a * y.b + x.b * y.a⟩
def qInv {F : Type} [Field F] {d : F} (x : QuadExt F d) : QuadExt F d :=
  ⟨x.a / qNorm x, -x.b / qNorm x⟩

def qNpow {F : Type} [Field F] {d : F} (x : QuadExt F d) : Nat → QuadExt F d
  | 0 => ⟨1, 0⟩
  | n + 1 => qMul (qNpow x n) x

def qZpow {F : Type} [Field F] {d : F} (x : QuadExt F d) : Int → QuadExt F d
  | .ofNat n => qNpow x n
  | .negSucc n => qInv (qNpow x (n + 1))

def qOfNat {F : Type} [Field F] {d : F} (n : Nat) : QuadExt F d := ⟨OfNat.ofNat n, 0⟩

def qOfInt {F : Type} [Field F] {d : F} : Int → QuadExt F d
  | .ofNat n => qOfNat n
  | .negSucc n => ⟨-(OfNat.ofNat (n + 1) : F), 0⟩

instance {F : Type} [Field F] {d : F} : Add (QuadExt F d) := ⟨qAdd⟩
instance {F : Type} [Field F] {d : F} : Neg (QuadExt F d) := ⟨qNeg⟩
instance {F : Type} [Field F] {d : F} : Sub (QuadExt F d) := ⟨qSub⟩
instance {F : Type} [Field F] {d : F} : Mul (QuadExt F d) := ⟨qMul⟩
instance {F : Type} [Field F] {d : F} : Inv (QuadExt F d) := ⟨qInv⟩
instance {F : Type} [Field F] {d : F} : Div (QuadExt F d) := ⟨fun x y => qMul x (qInv y)⟩
instance {F : Type} [Field F] {d : F} (n : Nat) : OfNat (QuadExt F d) n := ⟨qOfNat n⟩

variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F] [DecidableLE F] {d : F} [hr : QuadRadicand F d]

theorem qNorm_ne_zero {x : QuadExt F d} (hx : x ≠ ⟨0, 0⟩) : qNorm x ≠ 0 := by
  intro hz
  unfold qNorm at hz
  by_cases hb : x.b = 0
  · have ha : x.a ≠ 0 := fun h => hx (quadExt_ext h hb)
    have hpos : 0 < x.a * x.a := f_sq_pos ha
    have h0 : x.a * x.a = 0 := by
      have : x.a * x.a - d * 0 * 0 = x.a * x.a := by cring
      rw [hb, this] at hz; exact hz
    exact Preorder.ne_of_gt hpos h0
  · have hsq : (x.a / x.b) * (x.a / x.b) = d := by
      have h1 : x.a * x.a = d * (x.b * x.b) := by
        have h := f_eq_of_sub_eq_zero hz; rw [Semiring.mul_assoc] at h; exact h
      simp only [Field.div_eq_mul_inv]
      calc x.a * x.b⁻¹ * (x.a * x.b⁻¹)
        _ = (x.a * x.a) * (x.b⁻¹ * x.b⁻¹) := by cring
        _ = d * ((x.b * x.b⁻¹) * (x.b * x.b⁻¹)) := by rw [h1]; cring
        _ = d := by rw [Field.mul_inv_cancel hb]; cring
    exact hr.nosq (x.a / x.b) hsq

theorem qInv_mul_cancel {x : QuadExt F d} (hx : x ≠ 0) : qMul x (qInv x) = 1 := by
  have hn : qNorm x ≠ 0 := qNorm_ne_zero hx
  dsimp [qInv, qMul]
  simp only [Field.div_eq_mul_inv]
  apply quadExt_ext
  · change x.a * (x.a * (qNorm x)⁻¹) + d * x.b * (-x.b * (qNorm x)⁻¹) = 1
    have h1 : x.a * (x.a * (qNorm x)⁻¹) + d * x.b * (-x.b * (qNorm x)⁻¹) = qNorm x * (qNorm x)⁻¹ := by
      unfold qNorm; cring
    rw [h1, Field.mul_inv_cancel hn]
  · change x.a * (-x.b * (qNorm x)⁻¹) + x.b * (x.a * (qNorm x)⁻¹) = 0
    cring

theorem qInv_zero : qInv (0 : QuadExt F d) = 0 := by
  apply quadExt_ext
  · change (0 : F) / qNorm ⟨0, 0⟩ = 0
    rw [Field.div_eq_mul_inv, Semiring.zero_mul]
  · change -(0 : F) / qNorm ⟨0, 0⟩ = 0
    rw [Field.div_eq_mul_inv]; cring

theorem qext_add {F : Type} [Field F] {d : F} (x y : QuadExt F d) :
    x + y = ⟨x.a + y.a, x.b + y.b⟩ := rfl
theorem qext_sub {F : Type} [Field F] {d : F} (x y : QuadExt F d) :
    x - y = ⟨x.a - y.a, x.b - y.b⟩ := rfl
theorem qext_mul {F : Type} [Field F] {d : F} (x y : QuadExt F d) :
    x * y = ⟨x.a * y.a + d * x.b * y.b, x.a * y.b + x.b * y.a⟩ := rfl
theorem qext_neg {F : Type} [Field F] {d : F} (x : QuadExt F d) :
    -x = ⟨-x.a, -x.b⟩ := rfl
theorem qext_zero {F : Type} [Field F] {d : F} :
    (0 : QuadExt F d) = ⟨0, 0⟩ := rfl
theorem qext_one {F : Type} [Field F] {d : F} :
    (1 : QuadExt F d) = ⟨1, 0⟩ := rfl

macro "qext_ring" : tactic =>
  `(tactic| (
    apply quadExt_ext <;>
    (simp only [qext_add, qext_sub, qext_mul, qext_neg, qext_zero, qext_one,
                qAdd, qSub, qMul, qNeg, qOfNat]; cring)))

def quadExtDecEq {F : Type} [LE F] [Std.IsPartialOrder F] [DecidableLE F] {d : F} :
    DecidableEq (QuadExt F d) :=
  fun x y =>
    if h1 : x.a ≤ y.a ∧ y.a ≤ x.a then
      if h2 : x.b ≤ y.b ∧ y.b ≤ x.b then
        isTrue (quadExt_ext (Std.IsPartialOrder.le_antisymm _ _ h1.1 h1.2)
                            (Std.IsPartialOrder.le_antisymm _ _ h2.1 h2.2))
      else isFalse (fun e => h2 ⟨e ▸ Std.IsPreorder.le_refl _, e ▸ Std.IsPreorder.le_refl _⟩)
    else isFalse (fun e => h1 ⟨e ▸ Std.IsPreorder.le_refl _, e ▸ Std.IsPreorder.le_refl _⟩)

theorem qInv_inv (x : QuadExt F d) : qInv (qInv x) = x := by
  letI : DecidableEq (QuadExt F d) := quadExtDecEq
  by_cases hx : x = 0
  · subst hx; rw [qInv_zero, qInv_zero]
  · have hix : qInv x ≠ 0 := by
      intro h0
      have h1 := qInv_mul_cancel hx
      rw [h0] at h1
      have hre : (1 : F) = 0 := by
        have := congrArg QuadExt.a h1
        change x.a * 0 + d * x.b * 0 = 1 at this
        have h00 : x.a * 0 + d * x.b * 0 = 0 := by cring
        rw [h00] at this; exact this.symm
      exact Preorder.ne_of_gt (OrderedRing.zero_lt_one (R := F)) hre
    calc qInv (qInv x)
      _ = qMul (qInv (qInv x)) 1 := by qext_ring
      _ = qMul (qInv (qInv x)) (qMul (qInv x) x) := by
        have hcomm : qMul (qInv x) x = qMul x (qInv x) := by qext_ring
        rw [hcomm, qInv_mul_cancel hx]
      _ = qMul (qMul (qInv x) (qInv (qInv x))) x := by qext_ring
      _ = x := by
        rw [qInv_mul_cancel hix]
        qext_ring

theorem qOfInt_neg (i : Int) : qOfInt (F := F) (d := d) (-i) = qNeg (qOfInt i) := by
  cases i with
  | ofNat n =>
    cases n with
    | zero =>
      apply quadExt_ext
      · change (0 : F) = -0; cring
      · change (0 : F) = -0; cring
    | succ k =>
      apply quadExt_ext
      · rfl
      · change (0 : F) = -0; cring
  | negSucc k =>
    apply quadExt_ext
    · change (OfNat.ofNat (k + 1) : F) = -(-(OfNat.ofNat (k + 1) : F)); cring
    · change (0 : F) = -0; cring

instance quadExtField : Field (QuadExt F d) where
  natCast := ⟨qOfNat⟩
  intCast := ⟨qOfInt⟩
  nsmul := ⟨fun n x => qMul (qOfNat n) x⟩
  zsmul := ⟨fun i x => qMul (qOfInt i) x⟩
  npow := ⟨qNpow⟩
  zpow := ⟨qZpow⟩
  add_assoc a b c := by qext_ring
  add_comm a b := by qext_ring
  add_zero a := by qext_ring
  neg_add_cancel a := by qext_ring
  mul_assoc a b c := by qext_ring
  mul_comm a b := by qext_ring
  mul_one a := by qext_ring
  one_mul a := by qext_ring
  left_distrib a b c := by qext_ring
  right_distrib a b c := by qext_ring
  zero_mul a := by qext_ring
  mul_zero a := by qext_ring
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    apply quadExt_ext
    · change (OfNat.ofNat (n + 1) : F) = OfNat.ofNat n + 1
      exact Semiring.ofNat_succ n
    · change (0 : F) = 0 + 0; cring
  sub_eq_add_neg a b := by qext_ring
  intCast_neg := qOfInt_neg
  neg_zsmul i a := by
    change qMul (qOfInt (-i)) a = qNeg (qMul (qOfInt i) a)
    rw [qOfInt_neg]; qext_ring
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := by
    intro h
    have hre := congrArg QuadExt.a h
    change (0 : F) = 1 at hre
    exact Preorder.ne_of_gt (OrderedRing.zero_lt_one (R := F)) hre.symm
  inv_zero := qInv_zero
  mul_inv_cancel := fun {x} hx => qInv_mul_cancel hx
  zpow_zero _ := rfl
  zpow_succ _ _ := rfl
  zpow_neg x i := by
    cases i with
    | ofNat n =>
      cases n with
      | zero =>
        change (⟨1, 0⟩ : QuadExt F d) = qInv ⟨1, 0⟩
        apply quadExt_ext
        · change (1 : F) = (1 : F) / qNorm (⟨1, 0⟩ : QuadExt F d)
          have hn : qNorm (⟨1, 0⟩ : QuadExt F d) = 1 := by unfold qNorm; cring
          rw [hn, Field.div_eq_mul_inv, Field.mul_inv_cancel (Preorder.ne_of_gt OrderedRing.zero_lt_one)]
        · change (0 : F) = -(0 : F) / qNorm (⟨1, 0⟩ : QuadExt F d)
          rw [Field.div_eq_mul_inv]; cring
      | succ k => rfl
    | negSucc k => exact (qInv_inv (qNpow x (k + 1))).symm

/-- Constructive positive cone `0 <= a + b sqrt(d)` in `QuadExt F d`. -/
def quadNonneg (x : QuadExt F d) : Prop :=
  if 0 ≤ x.a then
    if 0 ≤ x.b then True else d * x.b * x.b ≤ x.a * x.a
  else
    0 ≤ x.b ∧ x.a * x.a ≤ d * x.b * x.b

instance decidableQuadNonneg (x : QuadExt F d) : Decidable (quadNonneg x) := by
  unfold quadNonneg
  infer_instance

theorem quadNonneg_zero : quadNonneg (0 : QuadExt F d) := by
  change quadNonneg ⟨0, 0⟩
  simp only [quadNonneg, Std.IsPreorder.le_refl, ↓reduceIte]

theorem quadNonneg_one : quadNonneg (1 : QuadExt F d) := by
  change quadNonneg ⟨1, 0⟩
  simp only [quadNonneg, Preorder.le_of_lt (OrderedRing.zero_lt_one (R := F)), Std.IsPreorder.le_refl, ↓reduceIte]

theorem quadNonneg_total (x : QuadExt F d) : quadNonneg x ∨ quadNonneg (-x) := by
  unfold quadNonneg
  change (if 0 ≤ x.a then if 0 ≤ x.b then True else d * x.b * x.b ≤ x.a * x.a else 0 ≤ x.b ∧ x.a * x.a ≤ d * x.b * x.b) ∨
         (if 0 ≤ -x.a then if 0 ≤ -x.b then True else d * (-x.b) * (-x.b) ≤ (-x.a) * (-x.a) else 0 ≤ -x.b ∧ (-x.a) * (-x.a) ≤ d * (-x.b) * (-x.b))
  have hsqA : (-x.a) * (-x.a) = x.a * x.a := by cring
  have hsqB : d * (-x.b) * (-x.b) = d * x.b * x.b := by cring
  by_cases ha : 0 ≤ x.a
  · by_cases hb : 0 ≤ x.b
    · left; simp [ha, hb]
    · have hbn : 0 ≤ -x.b := OrderedAdd.neg_nonneg_iff.mpr (Preorder.le_of_lt (lt_of_not_le hb))
      cases Std.IsLinearOrder.le_total (d * x.b * x.b) (x.a * x.a) with
      | inl h => left; simp [ha, hb, h]
      | inr h =>
        right
        by_cases hna : 0 ≤ -x.a
        · simp [hna, hbn]
        · simp [hna, hbn, hsqA, hsqB, h]
  · have han : 0 ≤ -x.a := OrderedAdd.neg_nonneg_iff.mpr (Preorder.le_of_lt (lt_of_not_le ha))
    by_cases hb : 0 ≤ x.b
    · cases Std.IsLinearOrder.le_total (x.a * x.a) (d * x.b * x.b) with
      | inl h => left; simp [ha, hb, h]
      | inr h =>
        right
        by_cases hnb : 0 ≤ -x.b
        · simp [han, hnb]
        · simp [han, hnb, hsqA, hsqB, h]
    · have hbn : 0 ≤ -x.b := OrderedAdd.neg_nonneg_iff.mpr (Preorder.le_of_lt (lt_of_not_le hb))
      right; simp [han, hbn]

theorem quadNonneg_antisymm {x : QuadExt F d} (hx : quadNonneg x) (hnx : quadNonneg (-x)) : x = 0 := by
  letI : DecidableEq (QuadExt F d) := quadExtDecEq
  by_cases hx0 : x = 0
  · exact hx0
  · exfalso
    have hnormNe : qNorm x ≠ 0 := qNorm_ne_zero hx0
    have hsqA : (-x.a) * (-x.a) = x.a * x.a := by cring
    have hsqB : d * (-x.b) * (-x.b) = d * x.b * x.b := by cring
    unfold quadNonneg at hx hnx
    change (if 0 ≤ -x.a then if 0 ≤ -x.b then True else d * (-x.b) * (-x.b) ≤ (-x.a) * (-x.a) else 0 ≤ -x.b ∧ (-x.a) * (-x.a) ≤ d * (-x.b) * (-x.b)) at hnx
    by_cases ha : 0 ≤ x.a
    · rw [if_pos ha] at hx
      by_cases hb : 0 ≤ x.b
      · by_cases hna : 0 ≤ -x.a
        · have ha0 : x.a = 0 := Std.IsPartialOrder.le_antisymm _ _ (OrderedAdd.neg_nonneg_iff.mp hna) ha
          rw [if_pos hna] at hnx
          by_cases hnb : 0 ≤ -x.b
          · have hb0 : x.b = 0 := Std.IsPartialOrder.le_antisymm _ _ (OrderedAdd.neg_nonneg_iff.mp hnb) hb
            exact hx0 (quadExt_ext ha0 hb0)
          · rw [if_neg hnb, hsqA, hsqB, ha0] at hnx
            have hbpos : 0 < x.b := ConstructiveOrderedField.lt_of_le_of_ne hb (fun e => hnb (by
              have h0 : -(0 : F) = 0 := by cring
              rw [← e, h0]; exact Std.IsPreorder.le_refl 0))
            have hpos : 0 < d * x.b * x.b := OrderedRing.mul_pos (OrderedRing.mul_pos hr.pos hbpos) hbpos
            have h0 : (0 : F) * 0 = 0 := by cring
            rw [h0] at hnx
            exact not_lt_of_le hnx hpos
        · rw [if_neg hna, hsqA, hsqB] at hnx
          have hbn := hnx.1
          have hb0 : x.b = 0 := Std.IsPartialOrder.le_antisymm _ _ (OrderedAdd.neg_nonneg_iff.mp hbn) hb
          have haPos : 0 < x.a := ConstructiveOrderedField.lt_of_le_of_ne ha (fun e => hna (by
            have h0 : -(0 : F) = 0 := by cring
            rw [← e, h0]; exact Std.IsPreorder.le_refl 0))
          have h2 := hnx.2
          rw [hb0] at h2
          have h0 : d * 0 * 0 = 0 := by cring
          rw [h0] at h2
          exact not_lt_of_le h2 (OrderedRing.mul_pos haPos haPos)
      · rw [if_neg hb] at hx
        have hbn : 0 ≤ -x.b := OrderedAdd.neg_nonneg_iff.mpr (Preorder.le_of_lt (lt_of_not_le hb))
        by_cases hna : 0 ≤ -x.a
        · have ha0 : x.a = 0 := Std.IsPartialOrder.le_antisymm _ _ (OrderedAdd.neg_nonneg_iff.mp hna) ha
          rw [ha0] at hx
          have hbne : x.b ≠ 0 := Preorder.ne_of_lt (lt_of_not_le hb)
          have hpos : 0 < d * x.b * x.b := by
            have h1 : d * x.b * x.b = d * (x.b * x.b) := by cring
            rw [h1]; exact OrderedRing.mul_pos hr.pos (f_sq_pos hbne)
          have h0 : (0 : F) * 0 = 0 := by cring
          rw [h0] at hx
          exact not_lt_of_le hx hpos
        · rw [if_neg hna, hsqA, hsqB] at hnx
          have heq := Std.IsPartialOrder.le_antisymm _ _ hnx.2 hx
          apply hnormNe; unfold qNorm; rw [heq, Ring.sub_eq_add_neg, AddCommGroup.add_neg_cancel]
    · rw [if_neg ha] at hx
      have han : 0 ≤ -x.a := OrderedAdd.neg_nonneg_iff.mpr (Preorder.le_of_lt (lt_of_not_le ha))
      rw [if_pos han] at hnx
      by_cases hnb : 0 ≤ -x.b
      · have hb0 : x.b = 0 := Std.IsPartialOrder.le_antisymm _ _ (OrderedAdd.neg_nonneg_iff.mp hnb) hx.1
        have h2 := hx.2
        rw [hb0] at h2
        have h0 : d * 0 * 0 = 0 := by cring
        rw [h0] at h2
        exact not_lt_of_le h2 (f_sq_pos (Preorder.ne_of_lt (lt_of_not_le ha)))
      · rw [if_neg hnb, hsqA, hsqB] at hnx
        have heq := Std.IsPartialOrder.le_antisymm _ _ hx.2 hnx
        apply hnormNe; unfold qNorm; rw [heq, Ring.sub_eq_add_neg, AddCommGroup.add_neg_cancel]

theorem quadNonneg_add_mixed_a {A1 B1 A2 B2 : F} (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2)
    (hB1 : 0 < B1) (hB2 : 0 ≤ B2) (hA : A2 ≤ A1) (hB : B2 ≤ B1)
    (h1 : d * B1 * B1 ≤ A1 * A1) (h2 : A2 * A2 ≤ d * B2 * B2) :
    d * (B1 - B2) * (B1 - B2) ≤ (A1 - A2) * (A1 - A2) := by
  have hcrossSq : (B1 * A2) * (B1 * A2) ≤ (A1 * B2) * (A1 * B2) := by
    have hL : (B1 * A2) * (B1 * A2) = (B1 * B1) * (A2 * A2) := by cring
    have hM : (B1 * B1) * (d * B2 * B2) = (d * B1 * B1) * (B2 * B2) := by cring
    have hR : (A1 * B2) * (A1 * B2) = (A1 * A1) * (B2 * B2) := by cring
    rw [hL, hR]
    have hstep1 := mul_le_left h2 (f_sq_nonneg B1)
    have hstep2 := mul_le_right h1 (f_sq_nonneg B2)
    rw [hM] at hstep1
    exact Std.IsPreorder.le_trans _ _ _ hstep1 hstep2
  have hcross : B1 * A2 ≤ A1 * B2 :=
    f_le_of_sq_le_sq (mul_nonneg (Preorder.le_of_lt hB1) hA2) (mul_nonneg hA1 hB2) hcrossSq
  have hlin : A1 * (B1 - B2) ≤ B1 * (A1 - A2) := by
    have hdiff : B1 * (A1 - A2) - A1 * (B1 - B2) = A1 * B2 - B1 * A2 := by cring
    apply OrderedAdd.sub_nonneg_iff.mp
    rw [hdiff]; exact OrderedAdd.sub_nonneg_iff.mpr hcross
  have hAB1 : 0 ≤ A1 * (B1 - B2) := mul_nonneg hA1 (OrderedAdd.sub_nonneg_iff.mpr hB)
  have hBA1 : 0 ≤ B1 * (A1 - A2) := mul_nonneg (Preorder.le_of_lt hB1) (OrderedAdd.sub_nonneg_iff.mpr hA)
  have hsq : (A1 * (B1 - B2)) * (A1 * (B1 - B2)) ≤ (B1 * (A1 - A2)) * (B1 * (A1 - A2)) :=
    Std.IsPreorder.le_trans _ _ _ (mul_le_right hlin hAB1) (mul_le_left hlin hBA1)
  have hB1sqPos : 0 < B1 * B1 := OrderedRing.mul_pos hB1 hB1
  apply f_le_of_mul_le_mul_left hB1sqPos
  have hL : B1 * B1 * (d * (B1 - B2) * (B1 - B2)) = (d * B1 * B1) * ((B1 - B2) * (B1 - B2)) := by cring
  have hM : (A1 * A1) * ((B1 - B2) * (B1 - B2)) = (A1 * (B1 - B2)) * (A1 * (B1 - B2)) := by cring
  have hR : B1 * B1 * ((A1 - A2) * (A1 - A2)) = (B1 * (A1 - A2)) * (B1 * (A1 - A2)) := by cring
  rw [hL, hR]
  exact Std.IsPreorder.le_trans _ _ _ (mul_le_right h1 (f_sq_nonneg _)) (by rw [hM]; exact hsq)

theorem quadNonneg_add_mixed_b {A1 B1 A2 B2 : F} (hA1 : 0 < A1) (hA2 : 0 ≤ A2)
    (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2) (hA : A2 ≤ A1) (hB : B2 ≤ B1)
    (h1 : A1 * A1 ≤ d * B1 * B1) (h2 : d * B2 * B2 ≤ A2 * A2) :
    (A1 - A2) * (A1 - A2) ≤ d * (B1 - B2) * (B1 - B2) := by
  have hcrossSq : (A1 * B2) * (A1 * B2) ≤ (B1 * A2) * (B1 * A2) := by
    have hL : (A1 * B2) * (A1 * B2) = (A1 * A1) * (B2 * B2) := by cring
    have hM : (d * B1 * B1) * (B2 * B2) = (B1 * B1) * (d * B2 * B2) := by cring
    have hR : (B1 * A2) * (B1 * A2) = (B1 * B1) * (A2 * A2) := by cring
    rw [hL, hR]
    have hstep1 := mul_le_right h1 (f_sq_nonneg B2)
    have hstep2 := mul_le_left h2 (f_sq_nonneg B1)
    rw [hM] at hstep1
    exact Std.IsPreorder.le_trans _ _ _ hstep1 hstep2
  have hcross : A1 * B2 ≤ B1 * A2 :=
    f_le_of_sq_le_sq (mul_nonneg (Preorder.le_of_lt hA1) hB2) (mul_nonneg hB1 hA2) hcrossSq
  have hlin : B1 * (A1 - A2) ≤ A1 * (B1 - B2) := by
    have hdiff : A1 * (B1 - B2) - B1 * (A1 - A2) = B1 * A2 - A1 * B2 := by cring
    apply OrderedAdd.sub_nonneg_iff.mp
    rw [hdiff]; exact OrderedAdd.sub_nonneg_iff.mpr hcross
  have hBA1 : 0 ≤ B1 * (A1 - A2) := mul_nonneg hB1 (OrderedAdd.sub_nonneg_iff.mpr hA)
  have hAB1 : 0 ≤ A1 * (B1 - B2) := mul_nonneg (Preorder.le_of_lt hA1) (OrderedAdd.sub_nonneg_iff.mpr hB)
  have hsq : (B1 * (A1 - A2)) * (B1 * (A1 - A2)) ≤ (A1 * (B1 - B2)) * (A1 * (B1 - B2)) :=
    Std.IsPreorder.le_trans _ _ _ (mul_le_right hlin hBA1) (mul_le_left hlin hAB1)
  have hA1sqPos : 0 < A1 * A1 := OrderedRing.mul_pos hA1 hA1
  apply f_le_of_mul_le_mul_left hA1sqPos
  have hL : A1 * A1 * ((A1 - A2) * (A1 - A2)) ≤ (d * B1 * B1) * ((A1 - A2) * (A1 - A2)) :=
    mul_le_right h1 (f_sq_nonneg _)
  have hM : (d * B1 * B1) * ((A1 - A2) * (A1 - A2)) = d * ((B1 * (A1 - A2)) * (B1 * (A1 - A2))) := by cring
  have hR : d * ((A1 * (B1 - B2)) * (A1 * (B1 - B2))) = A1 * A1 * (d * (B1 - B2) * (B1 - B2)) := by cring
  rw [hM] at hL
  have h3 := mul_le_left hsq (Preorder.le_of_lt hr.pos)
  rw [hR] at h3
  exact Std.IsPreorder.le_trans _ _ _ hL h3

theorem quadNonneg_add {x y : QuadExt F d} (hx : quadNonneg x) (hy : quadNonneg y) :
    quadNonneg (x + y) := by
  have hdnn : 0 ≤ d := Preorder.le_of_lt hr.pos
  -- Helper for `0 <= a1 + a2` and `b1 + b2 < 0` (ordered so `b1 < 0`):
  have hcaseA : ∀ {u v : QuadExt F d}, quadNonneg u → quadNonneg v →
      0 ≤ u.a + v.a → ¬ (0 ≤ u.b + v.b) → ¬ (0 ≤ u.b) →
      d * (u.b + v.b) * (u.b + v.b) ≤ (u.a + v.a) * (u.a + v.a) := by
    intro u v hu hv hsumA hsumB hub
    have huA : 0 ≤ u.a := by
      by_cases h : 0 ≤ u.a
      · exact h
      · unfold quadNonneg at hu; rw [if_neg h] at hu; exact False.elim (hub hu.1)
    unfold quadNonneg at hu; rw [if_pos huA, if_neg hub] at hu
    have hubNeg : u.b < 0 := lt_of_not_le hub
    by_cases hvb : 0 ≤ v.b
    · by_cases hva : 0 ≤ v.a
      · -- Both `u.a >= 0, v.a >= 0`, and `0 < -(u.b + v.b) <= -u.b`:
        have h1 : (u.b + v.b) * (u.b + v.b) ≤ u.b * u.b := by
          have hlt := lt_of_not_le hsumB
          have hle1 : -(u.b + v.b) ≤ -u.b := by
            have hdiff : (-u.b) - (-(u.b + v.b)) = v.b := by cring
            apply OrderedAdd.sub_nonneg_iff.mp; rw [hdiff]; exact hvb
          have hnn1 : 0 ≤ -(u.b + v.b) := OrderedAdd.neg_nonneg_iff.mpr (Preorder.le_of_lt hlt)
          have hnn2 : 0 ≤ -u.b := OrderedAdd.neg_nonneg_iff.mpr (Preorder.le_of_lt hubNeg)
          have hsq := Std.IsPreorder.le_trans _ _ _ (mul_le_right hle1 hnn1) (mul_le_left hle1 hnn2)
          have hL : (-(u.b + v.b)) * (-(u.b + v.b)) = (u.b + v.b) * (u.b + v.b) := by cring
          have hR : (-u.b) * (-u.b) = u.b * u.b := by cring
          rw [hL, hR] at hsq; exact hsq
        have h2 : u.a * u.a ≤ (u.a + v.a) * (u.a + v.a) := by
          have hdiff : (u.a + v.a) * (u.a + v.a) - u.a * u.a = v.a * (2 * u.a + v.a) := by
            apply f_eq_of_add_right (u.a * u.a)
            rw [Ring.sub_eq_add_neg, Semiring.add_assoc, AddCommGroup.neg_add_cancel, Semiring.add_zero]
            f_expand; rw [f_two_mul]; f_expand; ac_rfl
          apply OrderedAdd.sub_nonneg_iff.mp; rw [hdiff]
          exact mul_nonneg hva (f_add_nonneg (mul_nonneg (Preorder.le_of_lt (f_two_pos (F := F))) huA) hva)
        have h1' : d * (u.b + v.b) * (u.b + v.b) ≤ d * u.b * u.b := by
          have h := mul_le_left h1 hdnn
          have hL : d * ((u.b + v.b) * (u.b + v.b)) = d * (u.b + v.b) * (u.b + v.b) := by cring
          have hR : d * (u.b * u.b) = d * u.b * u.b := by cring
          rw [hL, hR] at h; exact h
        exact Std.IsPreorder.le_trans _ _ _ h1' (Std.IsPreorder.le_trans _ _ _ hu h2)
      · -- `v.a < 0, v.b >= 0, v.a^2 <= d v.b^2`: apply `quadNonneg_add_mixed_a`!
        unfold quadNonneg at hv; rw [if_neg hva] at hv
        have hB1 : 0 < -u.b := OrderedAdd.neg_pos_iff.mpr hubNeg
        have hA2 : 0 ≤ -v.a := OrderedAdd.neg_nonneg_iff.mpr (Preorder.le_of_lt (lt_of_not_le hva))
        have hA : -v.a ≤ u.a := by
          have hdiff : u.a - (-v.a) = u.a + v.a := by cring
          apply OrderedAdd.sub_nonneg_iff.mp; rw [hdiff]; exact hsumA
        have hB : v.b ≤ -u.b := by
          have hdiff : (-u.b) - v.b = -(u.b + v.b) := by cring
          apply OrderedAdd.sub_nonneg_iff.mp; rw [hdiff]
          exact OrderedAdd.neg_nonneg_iff.mpr (Preorder.le_of_lt (lt_of_not_le hsumB))
        have hu' : d * (-u.b) * (-u.b) ≤ u.a * u.a := by
          have heq : d * (-u.b) * (-u.b) = d * u.b * u.b := by cring
          rw [heq]; exact hu
        have hv' : (-v.a) * (-v.a) ≤ d * v.b * v.b := by
          have heq : (-v.a) * (-v.a) = v.a * v.a := by cring
          rw [heq]; exact hv.2
        have hm := quadNonneg_add_mixed_a (d := d) huA hA2 hB1 hvb hA hB hu' hv'
        have hL : d * ((-u.b) - v.b) * ((-u.b) - v.b) = d * (u.b + v.b) * (u.b + v.b) := by cring
        have hR : (u.a - (-v.a)) * (u.a - (-v.a)) = (u.a + v.a) * (u.a + v.a) := by cring
        rw [hL, hR] at hm; exact hm
    · -- Both `u.b < 0` and `v.b < 0`:
      have hvA : 0 ≤ v.a := by
        by_cases h : 0 ≤ v.a
        · exact h
        · unfold quadNonneg at hv; rw [if_neg h] at hv; exact False.elim (hvb hv.1)
      unfold quadNonneg at hv; rw [if_pos hvA, if_neg hvb] at hv
      have hcrossSq : (d * (-u.b) * (-v.b)) * (d * (-u.b) * (-v.b)) ≤ (u.a * v.a) * (u.a * v.a) := by
        have hL : (d * (-u.b) * (-v.b)) * (d * (-u.b) * (-v.b)) = (d * u.b * u.b) * (d * v.b * v.b) := by cring
        have hR : (u.a * v.a) * (u.a * v.a) = (u.a * u.a) * (v.a * v.a) := by cring
        rw [hL, hR]
        have hdvb : 0 ≤ d * v.b * v.b := by
          have h : d * v.b * v.b = d * (v.b * v.b) := by cring
          rw [h]; exact mul_nonneg hdnn (f_sq_nonneg v.b)
        exact Std.IsPreorder.le_trans _ _ _ (mul_le_right hu hdvb) (mul_le_left hv (f_sq_nonneg u.a))
      have hcross : d * u.b * v.b ≤ u.a * v.a := by
        have hnn1 : 0 ≤ d * (-u.b) * (-v.b) :=
          mul_nonneg (mul_nonneg hdnn (OrderedAdd.neg_nonneg_iff.mpr (Preorder.le_of_lt hubNeg)))
                     (OrderedAdd.neg_nonneg_iff.mpr (Preorder.le_of_lt (lt_of_not_le hvb)))
        have h1 := f_le_of_sq_le_sq hnn1 (mul_nonneg huA hvA) hcrossSq
        have heq : d * (-u.b) * (-v.b) = d * u.b * v.b := by cring
        rw [heq] at h1; exact h1
      have hdiff : (u.a + v.a) * (u.a + v.a) - d * (u.b + v.b) * (u.b + v.b) =
          (u.a * u.a - d * u.b * u.b) + (v.a * v.a - d * v.b * v.b) + 2 * (u.a * v.a - d * u.b * v.b) := by cring
      apply OrderedAdd.sub_nonneg_iff.mp; rw [hdiff]
      exact f_add_nonneg (f_add_nonneg (OrderedAdd.sub_nonneg_iff.mpr hu) (OrderedAdd.sub_nonneg_iff.mpr hv))
        (mul_nonneg (Preorder.le_of_lt (f_two_pos (F := F))) (OrderedAdd.sub_nonneg_iff.mpr hcross))
  -- Symmetric helper for `u.a + v.a < 0` (ordered so `u.a < 0`):
  have hcaseB : ∀ {u v : QuadExt F d}, quadNonneg u → quadNonneg v →
      ¬ (0 ≤ u.a + v.a) → ¬ (0 ≤ u.a) →
      0 ≤ u.b + v.b ∧ (u.a + v.a) * (u.a + v.a) ≤ d * (u.b + v.b) * (u.b + v.b) := by
    intro u v hu hv hsumA hua
    unfold quadNonneg at hu; rw [if_neg hua] at hu
    have huaNeg : u.a < 0 := lt_of_not_le hua
    by_cases hva : 0 ≤ v.a
    · by_cases hvb : 0 ≤ v.b
      · refine ⟨f_add_nonneg hu.1 hvb, ?_⟩
        have h1 : (u.a + v.a) * (u.a + v.a) ≤ u.a * u.a := by
          have hlt := lt_of_not_le hsumA
          have hle1 : -(u.a + v.a) ≤ -u.a := by
            have hdiff : (-u.a) - (-(u.a + v.a)) = v.a := by cring
            apply OrderedAdd.sub_nonneg_iff.mp; rw [hdiff]; exact hva
          have hsq := Std.IsPreorder.le_trans _ _ _
            (mul_le_right hle1 (OrderedAdd.neg_nonneg_iff.mpr (Preorder.le_of_lt hlt)))
            (mul_le_left hle1 (OrderedAdd.neg_nonneg_iff.mpr (Preorder.le_of_lt huaNeg)))
          have hL : (-(u.a + v.a)) * (-(u.a + v.a)) = (u.a + v.a) * (u.a + v.a) := by cring
          have hR : (-u.a) * (-u.a) = u.a * u.a := by cring
          rw [hL, hR] at hsq; exact hsq
        have h2 : u.b * u.b ≤ (u.b + v.b) * (u.b + v.b) := by
          have hdiff : (u.b + v.b) * (u.b + v.b) - u.b * u.b = v.b * (2 * u.b + v.b) := by
            apply f_eq_of_add_right (u.b * u.b)
            rw [Ring.sub_eq_add_neg, Semiring.add_assoc, AddCommGroup.neg_add_cancel, Semiring.add_zero]
            f_expand; rw [f_two_mul]; f_expand; ac_rfl
          apply OrderedAdd.sub_nonneg_iff.mp; rw [hdiff]
          exact mul_nonneg hvb (f_add_nonneg (mul_nonneg (Preorder.le_of_lt (f_two_pos (F := F))) hu.1) hvb)
        have h2' : d * u.b * u.b ≤ d * (u.b + v.b) * (u.b + v.b) := by
          have h := mul_le_left h2 hdnn
          have hL : d * (u.b * u.b) = d * u.b * u.b := by cring
          have hR : d * ((u.b + v.b) * (u.b + v.b)) = d * (u.b + v.b) * (u.b + v.b) := by cring
          rw [hL, hR] at h; exact h
        exact Std.IsPreorder.le_trans _ _ _ h1 (Std.IsPreorder.le_trans _ _ _ hu.2 h2')
      · -- `v.a >= 0, v.b < 0, d v.b^2 <= v.a^2`: first show `0 <= u.b + v.b` (contradiction if `< 0`), then `mixed_b`!
        unfold quadNonneg at hv; rw [if_pos hva, if_neg hvb] at hv
        have hsumB : 0 ≤ u.b + v.b := by
          by_cases hb : 0 ≤ u.b + v.b
          · exact hb
          · exfalso
            have hA : v.a < -u.a := by
              have hdiff : (-u.a) - v.a = -(u.a + v.a) := by cring
              exact OrderedAdd.sub_pos_iff.mp (hdiff ▸ OrderedAdd.neg_pos_iff.mpr (lt_of_not_le hsumA))
            have hB : u.b < -v.b := by
              have hdiff : (-v.b) - u.b = -(u.b + v.b) := by cring
              exact OrderedAdd.sub_pos_iff.mp (hdiff ▸ OrderedAdd.neg_pos_iff.mpr (lt_of_not_le hb))
            have hAsq : v.a * v.a < u.a * u.a := by
              have h1 := Std.IsPreorder.le_trans _ _ _ (mul_le_right (Preorder.le_of_lt hA) hva)
                (Preorder.le_of_lt (OrderedRing.mul_lt_mul_of_pos_left hA (Preorder.lt_of_le_of_lt hva hA)))
              have hR : (-u.a) * (-u.a) = u.a * u.a := by cring
              have hlt1 : v.a * v.a < (-u.a) * (-u.a) := by
                have hdiff : (-u.a) * (-u.a) - v.a * v.a = ((-u.a) - v.a) * ((-u.a) + v.a) := by cring
                exact OrderedAdd.sub_pos_iff.mp (hdiff ▸ OrderedRing.mul_pos (OrderedAdd.sub_pos_iff.mpr hA)
                  (f_add_pos_of_pos_of_nonneg (Preorder.lt_of_le_of_lt hva hA) hva))
              rw [hR] at hlt1; exact hlt1
            have hBsq : d * u.b * u.b < d * v.b * v.b := by
              have hlt1 : u.b * u.b < (-v.b) * (-v.b) := by
                have hdiff : (-v.b) * (-v.b) - u.b * u.b = ((-v.b) - u.b) * ((-v.b) + u.b) := by cring
                exact OrderedAdd.sub_pos_iff.mp (hdiff ▸ OrderedRing.mul_pos (OrderedAdd.sub_pos_iff.mpr hB)
                  (f_add_pos_of_pos_of_nonneg (Preorder.lt_of_le_of_lt hu.1 hB) hu.1))
              have h2 := OrderedRing.mul_lt_mul_of_pos_left hlt1 hr.pos
              have hL : d * (u.b * u.b) = d * u.b * u.b := by cring
              have hR : d * ((-v.b) * (-v.b)) = d * v.b * v.b := by cring
              rw [hL, hR] at h2; exact h2
            have hcycle : v.a * v.a < v.a * v.a :=
              Preorder.lt_of_lt_of_le hAsq (Std.IsPreorder.le_trans _ _ _ hu.2
                (Preorder.le_of_lt (Preorder.lt_of_lt_of_le hBsq hv)))
            exact Preorder.lt_irrefl _ hcycle
        refine ⟨hsumB, ?_⟩
        have hA1 : 0 < -u.a := OrderedAdd.neg_pos_iff.mpr huaNeg
        have hB2 : 0 ≤ -v.b := OrderedAdd.neg_nonneg_iff.mpr (Preorder.le_of_lt (lt_of_not_le hvb))
        have hA : v.a ≤ -u.a := by
          have hdiff : (-u.a) - v.a = -(u.a + v.a) := by cring
          apply OrderedAdd.sub_nonneg_iff.mp; rw [hdiff]
          exact OrderedAdd.neg_nonneg_iff.mpr (Preorder.le_of_lt (lt_of_not_le hsumA))
        have hB : -v.b ≤ u.b := by
          have hdiff : u.b - (-v.b) = u.b + v.b := by cring
          apply OrderedAdd.sub_nonneg_iff.mp; rw [hdiff]; exact hsumB
        have hu' : (-u.a) * (-u.a) ≤ d * u.b * u.b := by
          have heq : (-u.a) * (-u.a) = u.a * u.a := by cring
          rw [heq]; exact hu.2
        have hv' : d * (-v.b) * (-v.b) ≤ v.a * v.a := by
          have heq : d * (-v.b) * (-v.b) = d * v.b * v.b := by cring
          rw [heq]; exact hv
        have hm := quadNonneg_add_mixed_b (d := d) hA1 hva hu.1 hB2 hA hB hu' hv'
        have hL : ((-u.a) - v.a) * ((-u.a) - v.a) = (u.a + v.a) * (u.a + v.a) := by cring
        have hR : d * (u.b - (-v.b)) * (u.b - (-v.b)) = d * (u.b + v.b) * (u.b + v.b) := by cring
        rw [hL, hR] at hm; exact hm
    · -- Both `u.a < 0` and `v.a < 0`:
      unfold quadNonneg at hv; rw [if_neg hva] at hv
      refine ⟨f_add_nonneg hu.1 hv.1, ?_⟩
      have hcrossSq : ((-u.a) * (-v.a)) * ((-u.a) * (-v.a)) ≤ (d * u.b * v.b) * (d * u.b * v.b) := by
        have hL : ((-u.a) * (-v.a)) * ((-u.a) * (-v.a)) = (u.a * u.a) * (v.a * v.a) := by cring
        have hR : (d * u.b * v.b) * (d * u.b * v.b) = (d * u.b * u.b) * (d * v.b * v.b) := by cring
        rw [hL, hR]
        exact Std.IsPreorder.le_trans _ _ _ (mul_le_right hu.2 (f_sq_nonneg v.a))
          (mul_le_left hv.2 (by
            have : d * u.b * u.b = d * (u.b * u.b) := by cring
            rw [this]; exact mul_nonneg hdnn (f_sq_nonneg u.b)))
      have hcross : u.a * v.a ≤ d * u.b * v.b := by
        have h1 := f_le_of_sq_le_sq
          (mul_nonneg (OrderedAdd.neg_nonneg_iff.mpr (Preorder.le_of_lt huaNeg))
                      (OrderedAdd.neg_nonneg_iff.mpr (Preorder.le_of_lt (lt_of_not_le hva))))
          (mul_nonneg (mul_nonneg hdnn hu.1) hv.1) hcrossSq
        have heq : (-u.a) * (-v.a) = u.a * v.a := by cring
        rw [heq] at h1; exact h1
      have hdiff : d * (u.b + v.b) * (u.b + v.b) - (u.a + v.a) * (u.a + v.a) =
          (d * u.b * u.b - u.a * u.a) + (d * v.b * v.b - v.a * v.a) + 2 * (d * u.b * v.b - u.a * v.a) := by cring
      apply OrderedAdd.sub_nonneg_iff.mp; rw [hdiff]
      exact f_add_nonneg (f_add_nonneg (OrderedAdd.sub_nonneg_iff.mpr hu.2) (OrderedAdd.sub_nonneg_iff.mpr hv.2))
        (mul_nonneg (Preorder.le_of_lt (f_two_pos (F := F))) (OrderedAdd.sub_nonneg_iff.mpr hcross))
  unfold quadNonneg
  change if 0 ≤ x.a + y.a then
    if 0 ≤ x.b + y.b then True else d * (x.b + y.b) * (x.b + y.b) ≤ (x.a + y.a) * (x.a + y.a)
    else 0 ≤ x.b + y.b ∧ (x.a + y.a) * (x.a + y.a) ≤ d * (x.b + y.b) * (x.b + y.b)
  by_cases hsumA : 0 ≤ x.a + y.a
  · rw [if_pos hsumA]
    by_cases hsumB : 0 ≤ x.b + y.b
    · rw [if_pos hsumB]; trivial
    · rw [if_neg hsumB]
      by_cases hxb : 0 ≤ x.b
      · have hyb : ¬ (0 ≤ y.b) := fun h => hsumB (f_add_nonneg hxb h)
        have h := hcaseA hy hx (by rw [Semiring.add_comm]; exact hsumA)
          (by rw [Semiring.add_comm]; exact hsumB) hyb
        have hL : d * (y.b + x.b) * (y.b + x.b) = d * (x.b + y.b) * (x.b + y.b) := by cring
        have hR : (y.a + x.a) * (y.a + x.a) = (x.a + y.a) * (x.a + y.a) := by cring
        rw [hL, hR] at h; exact h
      · exact hcaseA hx hy hsumA hsumB hxb
  · rw [if_neg hsumA]
    by_cases hxa : 0 ≤ x.a
    · have hya : ¬ (0 ≤ y.a) := fun h => hsumA (f_add_nonneg hxa h)
      have h := hcaseB hy hx (by rw [Semiring.add_comm]; exact hsumA) hya
      have h1 : 0 ≤ x.b + y.b := by rw [Semiring.add_comm]; exact h.1
      have h2 : (x.a + y.a) * (x.a + y.a) ≤ d * (x.b + y.b) * (x.b + y.b) := by
        have hL : (y.a + x.a) * (y.a + x.a) = (x.a + y.a) * (x.a + y.a) := by cring
        have hR : d * (y.b + x.b) * (y.b + x.b) = d * (x.b + y.b) * (x.b + y.b) := by cring
        rw [hL, hR] at h; exact h.2
      exact ⟨h1, h2⟩
    · exact hcaseB hx hy hsumA hxa

theorem quadNonneg_mul {x y : QuadExt F d} (hx : quadNonneg x) (hy : quadNonneg y) :
    quadNonneg (x * y) := by
  have hdPos : 0 < d := hr.pos
  have hdNn : 0 ≤ d := Preorder.le_of_lt hdPos
  -- Brahmagupta-Fibonacci norm multiplicativity:
  have hBF : (x.a * y.a + d * x.b * y.b) * (x.a * y.a + d * x.b * y.b) -
             d * (x.a * y.b + x.b * y.a) * (x.a * y.b + x.b * y.a) =
             (x.a * x.a - d * x.b * x.b) * (y.a * y.a - d * y.b * y.b) := by cring
  -- Helper for `0 <= u.a, 0 <= u.b` and arbitrary `quadNonneg v`:
  have hP1 : ∀ {u v : QuadExt F d}, 0 ≤ u.a → 0 ≤ u.b → quadNonneg v → quadNonneg (qMul u v) := by
    intro u v hua hub hv
    have hbf : (u.a * v.a + d * u.b * v.b) * (u.a * v.a + d * u.b * v.b) -
               d * (u.a * v.b + u.b * v.a) * (u.a * v.b + u.b * v.a) =
               (u.a * u.a - d * u.b * u.b) * (v.a * v.a - d * v.b * v.b) := by cring
    unfold quadNonneg at hv ⊢
    change if 0 ≤ u.a * v.a + d * u.b * v.b then
      if 0 ≤ u.a * v.b + u.b * v.a then True
      else d * (u.a * v.b + u.b * v.a) * (u.a * v.b + u.b * v.a) ≤ (u.a * v.a + d * u.b * v.b) * (u.a * v.a + d * u.b * v.b)
      else 0 ≤ u.a * v.b + u.b * v.a ∧
        (u.a * v.a + d * u.b * v.b) * (u.a * v.a + d * u.b * v.b) ≤ d * (u.a * v.b + u.b * v.a) * (u.a * v.b + u.b * v.a)
    by_cases hva : 0 ≤ v.a
    · rw [if_pos hva] at hv
      by_cases hvb : 0 ≤ v.b
      · have h1 : 0 ≤ u.a * v.a + d * u.b * v.b := f_add_nonneg (mul_nonneg hua hva) (mul_nonneg (mul_nonneg hdNn hub) hvb)
        have h2 : 0 ≤ u.a * v.b + u.b * v.a := f_add_nonneg (mul_nonneg hua hvb) (mul_nonneg hub hva)
        rw [if_pos h1, if_pos h2]; trivial
      · rw [if_neg hvb] at hv
        have hvbn : 0 < -v.b := OrderedAdd.neg_pos_iff.mpr (lt_of_not_le hvb)
        have hvNormNn : 0 ≤ v.a * v.a - d * v.b * v.b := OrderedAdd.sub_nonneg_iff.mpr hv
        by_cases h1 : 0 ≤ u.a * v.a + d * u.b * v.b
        · rw [if_pos h1]
          by_cases h2 : 0 ≤ u.a * v.b + u.b * v.a
          · rw [if_pos h2]; trivial
          · rw [if_neg h2]
            -- `0 <= u.a * v.a - d * u.b * (-v.b)` and `u.b * v.a < u.a * (-v.b)` => `d * u.b^2 <= u.a^2`!
            have hA : d * u.b * (-v.b) ≤ u.a * v.a := by
              have hdiff : u.a * v.a - d * u.b * (-v.b) = u.a * v.a + d * u.b * v.b := by cring
              apply OrderedAdd.sub_nonneg_iff.mp; rw [hdiff]; exact h1
            have hB : u.b * v.a ≤ u.a * (-v.b) := by
              have hdiff : u.a * (-v.b) - u.b * v.a = -(u.a * v.b + u.b * v.a) := by cring
              apply OrderedAdd.sub_nonneg_iff.mp; rw [hdiff]
              exact OrderedAdd.neg_nonneg_iff.mpr (Preorder.le_of_lt (lt_of_not_le h2))
            have hmul := Std.IsPreorder.le_trans _ _ _
              (mul_le_right hA (mul_nonneg hub hva))
              (mul_le_left hB (mul_nonneg hua hva))
            have hprod : (d * u.b * (-v.b)) * (u.b * v.a) ≤ (u.a * v.a) * (u.a * (-v.b)) := hmul
            have hvaPos : 0 < v.a := by
              by_cases h0 : v.a = 0
              · rw [h0] at hv
                have hpos : 0 < d * v.b * v.b := by
                  have : d * v.b * v.b = d * (v.b * v.b) := by cring
                  rw [this]; exact OrderedRing.mul_pos hdPos (f_sq_pos (Preorder.ne_of_lt (lt_of_not_le hvb)))
                have h00 : (0 : F) * 0 = 0 := by cring
                rw [h00] at hv; exact False.elim (not_lt_of_le hv hpos)
              · exact ConstructiveOrderedField.lt_of_le_of_ne hva (Ne.symm h0)
            have huNormNn : 0 ≤ u.a * u.a - d * u.b * u.b := by
              apply OrderedAdd.sub_nonneg_iff.mpr
              apply f_le_of_mul_le_mul_right (OrderedRing.mul_pos hvaPos hvbn)
              have hL : d * u.b * u.b * (v.a * (-v.b)) = (d * u.b * (-v.b)) * (u.b * v.a) := by cring
              have hR : u.a * u.a * (v.a * (-v.b)) = (u.a * v.a) * (u.a * (-v.b)) := by cring
              rw [hL, hR]; exact hprod
            exact OrderedAdd.sub_nonneg_iff.mp (hbf ▸ mul_nonneg huNormNn hvNormNn)
        · rw [if_neg h1]
          have hvaPos : 0 < v.a := by
            by_cases h0 : v.a = 0
            · rw [h0] at hv
              have hpos : 0 < d * v.b * v.b := by
                have : d * v.b * v.b = d * (v.b * v.b) := by cring
                rw [this]; exact OrderedRing.mul_pos hdPos (f_sq_pos (Preorder.ne_of_lt (lt_of_not_le hvb)))
              have h00 : (0 : F) * 0 = 0 := by cring
              rw [h00] at hv; exact False.elim (not_lt_of_le hv hpos)
            · exact ConstructiveOrderedField.lt_of_le_of_ne hva (Ne.symm h0)
          have hA : u.a * v.a < d * u.b * (-v.b) := by
            have hdiff : d * u.b * (-v.b) - u.a * v.a = -(u.a * v.a + d * u.b * v.b) := by cring
            exact OrderedAdd.sub_pos_iff.mp (hdiff ▸ OrderedAdd.neg_pos_iff.mpr (lt_of_not_le h1))
          have h2 : 0 ≤ u.a * v.b + u.b * v.a := by
            by_cases h2' : 0 ≤ u.a * v.b + u.b * v.a
            · exact h2'
            · exfalso
              have hB : u.b * v.a < u.a * (-v.b) := by
                have hdiff : u.a * (-v.b) - u.b * v.a = -(u.a * v.b + u.b * v.a) := by cring
                exact OrderedAdd.sub_pos_iff.mp (hdiff ▸ OrderedAdd.neg_pos_iff.mpr (lt_of_not_le h2'))
              have hprod : (u.a * v.a) * (u.b * v.a) < (d * u.b * (-v.b)) * (u.a * (-v.b)) := by
                have h1' := mul_le_right (Preorder.le_of_lt hA) (mul_nonneg hub hva)
                have h2'' := OrderedRing.mul_lt_mul_of_pos_left hB (Preorder.lt_of_le_of_lt (mul_nonneg hua hva) hA)
                exact Preorder.lt_of_le_of_lt h1' h2''
              have hdiff : (d * u.b * (-v.b)) * (u.a * (-v.b)) - (u.a * v.a) * (u.b * v.a) =
                  (u.a * u.b) * (d * v.b * v.b - v.a * v.a) := by cring
              have hpos := OrderedAdd.sub_pos_iff.mpr hprod
              rw [hdiff] at hpos
              have hnp : (u.a * u.b) * (d * v.b * v.b - v.a * v.a) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hua hub) (sub_nonpos hv)
              exact not_lt_of_le hnp hpos
          refine ⟨h2, ?_⟩
          have hB : u.a * (-v.b) ≤ u.b * v.a := by
            have hdiff : u.b * v.a - u.a * (-v.b) = u.a * v.b + u.b * v.a := by cring
            apply OrderedAdd.sub_nonneg_iff.mp; rw [hdiff]; exact h2
          have hmul := Std.IsPreorder.le_trans _ _ _
            (mul_le_right (Preorder.le_of_lt hA) (mul_nonneg hua (Preorder.le_of_lt hvbn)))
            (mul_le_left hB (mul_nonneg (mul_nonneg hdNn hub) (Preorder.le_of_lt hvbn)))
          have huNormNp : u.a * u.a - d * u.b * u.b ≤ 0 := by
            apply sub_nonpos
            apply f_le_of_mul_le_mul_right (OrderedRing.mul_pos hvaPos hvbn)
            have hL : u.a * u.a * (v.a * (-v.b)) = (u.a * v.a) * (u.a * (-v.b)) := by cring
            have hR : d * u.b * u.b * (v.a * (-v.b)) = (d * u.b * (-v.b)) * (u.b * v.a) := by cring
            rw [hL, hR]; exact hmul
          have hbfNp : (u.a * v.a + d * u.b * v.b) * (u.a * v.a + d * u.b * v.b) -
                       d * (u.a * v.b + u.b * v.a) * (u.a * v.b + u.b * v.a) ≤ 0 :=
            hbf ▸ mul_nonpos_of_nonpos_of_nonneg huNormNp hvNormNn
          have hneg := OrderedAdd.neg_nonneg_iff.mpr hbfNp
          apply OrderedAdd.sub_nonneg_iff.mp
          have heq : d * (u.a * v.b + u.b * v.a) * (u.a * v.b + u.b * v.a) -
                     (u.a * v.a + d * u.b * v.b) * (u.a * v.a + d * u.b * v.b) =
                     -((u.a * v.a + d * u.b * v.b) * (u.a * v.a + d * u.b * v.b) -
                       d * (u.a * v.b + u.b * v.a) * (u.a * v.b + u.b * v.a)) := by cring
          rw [heq]; exact hneg
    · -- `v.a < 0, v.b >= 0, v.a^2 <= d v.b^2`:
      rw [if_neg hva] at hv
      have hvan : 0 < -v.a := OrderedAdd.neg_pos_iff.mpr (lt_of_not_le hva)
      have hvbPos : 0 < v.b := by
        by_cases h0 : v.b = 0
        · rw [h0] at hv
          have h00 : d * 0 * 0 = 0 := by cring
          have h2 := hv.2; rw [h00] at h2
          exact False.elim (not_lt_of_le h2 (f_sq_pos (Preorder.ne_of_lt (lt_of_not_le hva))))
        · exact ConstructiveOrderedField.lt_of_le_of_ne hv.1 (Ne.symm h0)
      have hvNormNp : v.a * v.a - d * v.b * v.b ≤ 0 := sub_nonpos hv.2
      by_cases h1 : 0 ≤ u.a * v.a + d * u.b * v.b
      · rw [if_pos h1]
        by_cases h2 : 0 ≤ u.a * v.b + u.b * v.a
        · rw [if_pos h2]; trivial
        · rw [if_neg h2]
          have hA : u.a * (-v.a) ≤ d * u.b * v.b := by
            have hdiff : d * u.b * v.b - u.a * (-v.a) = u.a * v.a + d * u.b * v.b := by cring
            apply OrderedAdd.sub_nonneg_iff.mp; rw [hdiff]; exact h1
          have hB : u.a * v.b ≤ u.b * (-v.a) := by
            have hdiff : u.b * (-v.a) - u.a * v.b = -(u.a * v.b + u.b * v.a) := by cring
            apply OrderedAdd.sub_nonneg_iff.mp; rw [hdiff]
            exact OrderedAdd.neg_nonneg_iff.mpr (Preorder.le_of_lt (lt_of_not_le h2))
          have hmul := Std.IsPreorder.le_trans _ _ _
            (mul_le_right hA (mul_nonneg hua hv.1))
            (mul_le_left hB (mul_nonneg (mul_nonneg hdNn hub) hv.1))
          have huNormNp : u.a * u.a - d * u.b * u.b ≤ 0 := by
            apply sub_nonpos
            apply f_le_of_mul_le_mul_right (OrderedRing.mul_pos hvan hvbPos)
            have hL : u.a * u.a * ((-v.a) * v.b) = (u.a * (-v.a)) * (u.a * v.b) := by cring
            have hR : d * u.b * u.b * ((-v.a) * v.b) = (d * u.b * v.b) * (u.b * (-v.a)) := by cring
            rw [hL, hR]; exact hmul
          exact OrderedAdd.sub_nonneg_iff.mp (hbf ▸ mul_nonneg_of_nonpos_of_nonpos huNormNp hvNormNp)
      · rw [if_neg h1]
        have hA : d * u.b * v.b < u.a * (-v.a) := by
          have hdiff : u.a * (-v.a) - d * u.b * v.b = -(u.a * v.a + d * u.b * v.b) := by cring
          exact OrderedAdd.sub_pos_iff.mp (hdiff ▸ OrderedAdd.neg_pos_iff.mpr (lt_of_not_le h1))
        have h2 : 0 ≤ u.a * v.b + u.b * v.a := by
          by_cases h2' : 0 ≤ u.a * v.b + u.b * v.a
          · exact h2'
          · exfalso
            have hB : u.a * v.b < u.b * (-v.a) := by
              have hdiff : u.b * (-v.a) - u.a * v.b = -(u.a * v.b + u.b * v.a) := by cring
              exact OrderedAdd.sub_pos_iff.mp (hdiff ▸ OrderedAdd.neg_pos_iff.mpr (lt_of_not_le h2'))
            have hprod := Preorder.lt_of_le_of_lt
              (mul_le_right (Preorder.le_of_lt hA) (mul_nonneg hua hv.1))
              (OrderedRing.mul_lt_mul_of_pos_left hB (Preorder.lt_of_le_of_lt (mul_nonneg (mul_nonneg hdNn hub) hv.1) hA))
            have hdiff : (u.a * (-v.a)) * (u.b * (-v.a)) - (d * u.b * v.b) * (u.a * v.b) =
                (u.a * u.b) * (v.a * v.a - d * v.b * v.b) := by cring
            have hpos := OrderedAdd.sub_pos_iff.mpr hprod
            rw [hdiff] at hpos
            exact not_lt_of_le (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hua hub) hvNormNp) hpos
        refine ⟨h2, ?_⟩
        have hB : u.b * (-v.a) ≤ u.a * v.b := by
          have hdiff : u.a * v.b - u.b * (-v.a) = u.a * v.b + u.b * v.a := by cring
          apply OrderedAdd.sub_nonneg_iff.mp; rw [hdiff]; exact h2
        have hmul := Std.IsPreorder.le_trans _ _ _
          (mul_le_right (Preorder.le_of_lt hA) (mul_nonneg hub (Preorder.le_of_lt hvan)))
          (mul_le_left hB (mul_nonneg hua (Preorder.le_of_lt hvan)))
        have huNormNn : 0 ≤ u.a * u.a - d * u.b * u.b := by
          apply OrderedAdd.sub_nonneg_iff.mpr
          apply f_le_of_mul_le_mul_right (OrderedRing.mul_pos hvan hvbPos)
          have hL : d * u.b * u.b * ((-v.a) * v.b) = (d * u.b * v.b) * (u.b * (-v.a)) := by cring
          have hR : u.a * u.a * ((-v.a) * v.b) = (u.a * (-v.a)) * (u.a * v.b) := by cring
          rw [hL, hR]; exact hmul
        have hbfNp : (u.a * v.a + d * u.b * v.b) * (u.a * v.a + d * u.b * v.b) -
                     d * (u.a * v.b + u.b * v.a) * (u.a * v.b + u.b * v.a) ≤ 0 :=
          hbf ▸ mul_nonpos_of_nonneg_of_nonpos huNormNn hvNormNp
        apply OrderedAdd.sub_nonneg_iff.mp
        have heq : d * (u.a * v.b + u.b * v.a) * (u.a * v.b + u.b * v.a) -
                   (u.a * v.a + d * u.b * v.b) * (u.a * v.a + d * u.b * v.b) =
                   -((u.a * v.a + d * u.b * v.b) * (u.a * v.a + d * u.b * v.b) -
                     d * (u.a * v.b + u.b * v.a) * (u.a * v.b + u.b * v.a)) := by cring
        rw [heq]; exact OrderedAdd.neg_nonneg_iff.mpr hbfNp
  -- Now dispatch all 4 combinations of `x` and `y`:
  by_cases hxa : 0 ≤ x.a
  · by_cases hxb : 0 ≤ x.b
    · exact hP1 hxa hxb hy
    · by_cases hya : 0 ≤ y.a
      · by_cases hyb : 0 ≤ y.b
        · have hcomm : x * y = qMul y x := by qext_ring
          rw [hcomm]; exact hP1 hya hyb hx
        · -- `P2 * P2`: `x.a >= 0, x.b < 0, N(x) >= 0` and `y.a >= 0, y.b < 0, N(y) >= 0`:
          unfold quadNonneg at hx hy ⊢
          rw [if_pos hxa, if_neg hxb] at hx
          rw [if_pos hya, if_neg hyb] at hy
          have h1 : 0 ≤ x.a * y.a + d * x.b * y.b :=
            f_add_nonneg (mul_nonneg hxa hya)
              (by
                have h : d * x.b * y.b = d * (x.b * y.b) := by cring
                rw [h]; exact mul_nonneg hdNn
                  (mul_nonneg_of_nonpos_of_nonpos (Preorder.le_of_lt (lt_of_not_le hxb))
                                                  (Preorder.le_of_lt (lt_of_not_le hyb))))
          change if 0 ≤ x.a * y.a + d * x.b * y.b then
            if 0 ≤ x.a * y.b + x.b * y.a then True
            else d * (x.a * y.b + x.b * y.a) * (x.a * y.b + x.b * y.a) ≤ (x.a * y.a + d * x.b * y.b) * (x.a * y.a + d * x.b * y.b)
            else _
          rw [if_pos h1]
          by_cases h2 : 0 ≤ x.a * y.b + x.b * y.a
          · rw [if_pos h2]; trivial
          · rw [if_neg h2]
            exact OrderedAdd.sub_nonneg_iff.mp
              (hBF ▸ mul_nonneg (OrderedAdd.sub_nonneg_iff.mpr hx) (OrderedAdd.sub_nonneg_iff.mpr hy))
      · -- `P2 * P3`: `x.a >= 0, x.b < 0, N(x) >= 0` and `y.a < 0, y.b >= 0, N(y) <= 0`:
        unfold quadNonneg at hx hy ⊢
        rw [if_pos hxa, if_neg hxb] at hx
        rw [if_neg hya] at hy
        have h2 : 0 ≤ x.a * y.b + x.b * y.a :=
          f_add_nonneg (mul_nonneg hxa hy.1)
            (mul_nonneg_of_nonpos_of_nonpos (Preorder.le_of_lt (lt_of_not_le hxb))
                                            (Preorder.le_of_lt (lt_of_not_le hya)))
        change if 0 ≤ x.a * y.a + d * x.b * y.b then
          if 0 ≤ x.a * y.b + x.b * y.a then True else _
          else 0 ≤ x.a * y.b + x.b * y.a ∧
            (x.a * y.a + d * x.b * y.b) * (x.a * y.a + d * x.b * y.b) ≤ d * (x.a * y.b + x.b * y.a) * (x.a * y.b + x.b * y.a)
        by_cases h1 : 0 ≤ x.a * y.a + d * x.b * y.b
        · rw [if_pos h1, if_pos h2]; trivial
        · rw [if_neg h1]
          refine ⟨h2, ?_⟩
          have hbfNp : (x.a * y.a + d * x.b * y.b) * (x.a * y.a + d * x.b * y.b) -
                       d * (x.a * y.b + x.b * y.a) * (x.a * y.b + x.b * y.a) ≤ 0 :=
            hBF ▸ mul_nonpos_of_nonneg_of_nonpos (OrderedAdd.sub_nonneg_iff.mpr hx) (sub_nonpos hy.2)
          apply OrderedAdd.sub_nonneg_iff.mp
          have heq : d * (x.a * y.b + x.b * y.a) * (x.a * y.b + x.b * y.a) -
                     (x.a * y.a + d * x.b * y.b) * (x.a * y.a + d * x.b * y.b) =
                     -((x.a * y.a + d * x.b * y.b) * (x.a * y.a + d * x.b * y.b) -
                       d * (x.a * y.b + x.b * y.a) * (x.a * y.b + x.b * y.a)) := by cring
          rw [heq]; exact OrderedAdd.neg_nonneg_iff.mpr hbfNp
  · by_cases hya : 0 ≤ y.a
    · by_cases hyb : 0 ≤ y.b
      · have hcomm : x * y = qMul y x := by qext_ring
        rw [hcomm]; exact hP1 hya hyb hx
      · -- `P3 * P2`: symmetric to `P2 * P3`!
        unfold quadNonneg at hx hy ⊢
        rw [if_neg hxa] at hx
        rw [if_pos hya, if_neg hyb] at hy
        have h2 : 0 ≤ x.a * y.b + x.b * y.a :=
          f_add_nonneg (mul_nonneg_of_nonpos_of_nonpos (Preorder.le_of_lt (lt_of_not_le hxa))
                                                       (Preorder.le_of_lt (lt_of_not_le hyb)))
                       (mul_nonneg hx.1 hya)
        change if 0 ≤ x.a * y.a + d * x.b * y.b then
          if 0 ≤ x.a * y.b + x.b * y.a then True else _
          else 0 ≤ x.a * y.b + x.b * y.a ∧
            (x.a * y.a + d * x.b * y.b) * (x.a * y.a + d * x.b * y.b) ≤ d * (x.a * y.b + x.b * y.a) * (x.a * y.b + x.b * y.a)
        by_cases h1 : 0 ≤ x.a * y.a + d * x.b * y.b
        · rw [if_pos h1, if_pos h2]; trivial
        · rw [if_neg h1]
          refine ⟨h2, ?_⟩
          have hbfNp : (x.a * y.a + d * x.b * y.b) * (x.a * y.a + d * x.b * y.b) -
                       d * (x.a * y.b + x.b * y.a) * (x.a * y.b + x.b * y.a) ≤ 0 :=
            hBF ▸ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos hx.2) (OrderedAdd.sub_nonneg_iff.mpr hy)
          apply OrderedAdd.sub_nonneg_iff.mp
          have heq : d * (x.a * y.b + x.b * y.a) * (x.a * y.b + x.b * y.a) -
                     (x.a * y.a + d * x.b * y.b) * (x.a * y.a + d * x.b * y.b) =
                     -((x.a * y.a + d * x.b * y.b) * (x.a * y.a + d * x.b * y.b) -
                       d * (x.a * y.b + x.b * y.a) * (x.a * y.b + x.b * y.a)) := by cring
          rw [heq]; exact OrderedAdd.neg_nonneg_iff.mpr hbfNp
    · -- `P3 * P3`: `x.a < 0, x.b >= 0, N(x) <= 0` and `y.a < 0, y.b >= 0, N(y) <= 0`:
      unfold quadNonneg at hx hy ⊢
      rw [if_neg hxa] at hx
      rw [if_neg hya] at hy
      have h1 : 0 ≤ x.a * y.a + d * x.b * y.b :=
        f_add_nonneg (mul_nonneg_of_nonpos_of_nonpos (Preorder.le_of_lt (lt_of_not_le hxa))
                                                     (Preorder.le_of_lt (lt_of_not_le hya)))
                     (mul_nonneg (mul_nonneg hdNn hx.1) hy.1)
      change if 0 ≤ x.a * y.a + d * x.b * y.b then
        if 0 ≤ x.a * y.b + x.b * y.a then True
        else d * (x.a * y.b + x.b * y.a) * (x.a * y.b + x.b * y.a) ≤ (x.a * y.a + d * x.b * y.b) * (x.a * y.a + d * x.b * y.b)
        else _
      rw [if_pos h1]
      by_cases h2 : 0 ≤ x.a * y.b + x.b * y.a
      · rw [if_pos h2]; trivial
      · rw [if_neg h2]
        exact OrderedAdd.sub_nonneg_iff.mp
          (hBF ▸ mul_nonneg_of_nonpos_of_nonpos (sub_nonpos hx.2) (sub_nonpos hy.2))

def quadLE (x y : QuadExt F d) : Prop := quadNonneg (y - x)
def quadLT (x y : QuadExt F d) : Prop := quadNonneg (y - x) ∧ ¬ quadNonneg (x - y)

instance : LE (QuadExt F d) := ⟨quadLE⟩
instance : LT (QuadExt F d) := ⟨quadLT⟩
instance : DecidableLE (QuadExt F d) := fun x y => decidableQuadNonneg (y - x)

instance quadExtLawfulLT : LawfulOrderLT (QuadExt F d) where
  lt_iff _ _ := Iff.rfl

instance quadExtLinearOrder : IsLinearOrder (QuadExt F d) where
  le_refl x := by
    change quadNonneg (x - x)
    have h0 : x - x = 0 := by qext_ring
    rw [h0]; exact quadNonneg_zero
  le_trans a b c hab hbc := by
    change quadNonneg (c - a)
    have hsum : c - a = (c - b) + (b - a) := by qext_ring
    rw [hsum]; exact quadNonneg_add hbc hab
  le_antisymm a b hab hba := by
    have hneg : a - b = -(b - a) := by qext_ring
    have h0 : b - a = 0 := quadNonneg_antisymm hab (hneg ▸ hba)
    have ha := congrArg QuadExt.a h0
    have hb := congrArg QuadExt.b h0
    change b.a - a.a = 0 at ha
    change b.b - a.b = 0 at hb
    exact quadExt_ext (f_eq_of_sub_eq_zero ha).symm (f_eq_of_sub_eq_zero hb).symm
  le_total a b := by
    have hneg : a - b = -(b - a) := by qext_ring
    change quadNonneg (b - a) ∨ quadNonneg (a - b)
    rw [hneg]; exact quadNonneg_total (b - a)

instance quadExtOrderedAdd : OrderedAdd (QuadExt F d) where
  add_le_left_iff {a b} c := by
    change quadNonneg (b - a) ↔ quadNonneg ((b + c) - (a + c))
    have heq : (b + c) - (a + c) = b - a := by qext_ring
    rw [heq]

theorem quadExt_mul_eq_zero {x y : QuadExt F d} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  letI : DecidableEq (QuadExt F d) := quadExtDecEq
  by_cases hx : x = 0
  · exact Or.inl hx
  · right
    have h1 := congrArg (fun t => qMul (qInv x) t) h
    have hcomm : qMul (qInv x) x = qMul x (qInv x) := by qext_ring
    have hL : qMul (qInv x) (x * y) = y := by
      calc qMul (qInv x) (x * y)
        _ = qMul (qMul (qInv x) x) y := by qext_ring
        _ = qMul 1 y := by rw [hcomm, qInv_mul_cancel hx]
        _ = y := by qext_ring
    have hR : qMul (qInv x) 0 = 0 := by qext_ring
    rw [hL, hR] at h1; exact h1

instance quadExtOrderedRing : OrderedRing (QuadExt F d) where
  zero_lt_one := by
    refine ⟨?_, ?_⟩
    · change quadNonneg ((1 : QuadExt F d) - 0)
      have h1 : (1 : QuadExt F d) - 0 = 1 := by qext_ring
      rw [h1]; exact quadNonneg_one
    · intro h
      have h0 : (0 : QuadExt F d) - 1 = -1 := by qext_ring
      change quadNonneg ((0 : QuadExt F d) - 1) at h
      rw [h0] at h
      have heq : (1 : QuadExt F d) = 0 := quadNonneg_antisymm quadNonneg_one h
      exact Field.zero_ne_one heq.symm
  mul_lt_mul_of_pos_left {a b c} hab hc := by
    have hcNn : quadNonneg c := by
      have h : c - 0 = c := by qext_ring
      exact h ▸ hc.1
    have hbaNn : quadNonneg (b - a) := hab.1
    have hprod : quadNonneg (c * b - c * a) := by
      have h : c * b - c * a = c * (b - a) := by qext_ring
      rw [h]; exact quadNonneg_mul hcNn hbaNn
    refine ⟨hprod, fun hrev => ?_⟩
    have hneg : c * a - c * b = -(c * b - c * a) := by qext_ring
    have hz : c * b - c * a = 0 := quadNonneg_antisymm hprod (hneg ▸ hrev)
    have hfac : c * (b - a) = 0 := by
      have h : c * (b - a) = c * b - c * a := by qext_ring
      rw [h, hz]
    cases quadExt_mul_eq_zero hfac with
    | inl hc0 =>
      apply hc.2; change quadNonneg (0 - c); rw [hc0]
      have h0 : (0 : QuadExt F d) - 0 = 0 := by qext_ring
      rw [h0]; exact quadNonneg_zero
    | inr hba0 =>
      apply hab.2; change quadNonneg (a - b)
      have heq : a - b = 0 := by
        have h : a - b = -(b - a) := by qext_ring
        rw [h, hba0]; qext_ring
      rw [heq]; exact quadNonneg_zero
  mul_lt_mul_of_pos_right {a b c} hab hc := by
    have hcNn : quadNonneg c := by
      have h : c - 0 = c := by qext_ring
      exact h ▸ hc.1
    have hbaNn : quadNonneg (b - a) := hab.1
    have hprod : quadNonneg (b * c - a * c) := by
      have h : b * c - a * c = (b - a) * c := by qext_ring
      rw [h]; exact quadNonneg_mul hbaNn hcNn
    refine ⟨hprod, fun hrev => ?_⟩
    have hneg : a * c - b * c = -(b * c - a * c) := by qext_ring
    have hz : b * c - a * c = 0 := quadNonneg_antisymm hprod (hneg ▸ hrev)
    have hfac : (b - a) * c = 0 := by
      have h : (b - a) * c = b * c - a * c := by qext_ring
      rw [h, hz]
    cases quadExt_mul_eq_zero hfac with
    | inl hba0 =>
      apply hab.2; change quadNonneg (a - b)
      have heq : a - b = 0 := by
        have h : a - b = -(b - a) := by qext_ring
        rw [h, hba0]; qext_ring
      rw [heq]; exact quadNonneg_zero
    | inr hc0 =>
      apply hc.2; change quadNonneg (0 - c); rw [hc0]
      have h0 : (0 : QuadExt F d) - 0 = 0 := by qext_ring
      rw [h0]; exact quadNonneg_zero

/-! #### Concrete Non-Square Certificates (`2`, `5` in `Q`; `(5 + sqrt 5)/8` in `Q(sqrt 5)`) and Inhabitations -/

theorem no_nat_sq_mul_two (b a : Nat) (hb : 0 < b) : a * a ≠ 2 * (b * b) := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    intro h
    have haEven : a % 2 = 0 := by
      have hm : (a * a) % 2 = 0 := by rw [h]; omega
      have hmod : (a * a) % 2 = ((a % 2) * (a % 2)) % 2 := Nat.mul_mod a a 2
      rw [hmod] at hm
      have hlt : a % 2 < 2 := Nat.mod_lt a (by decide)
      match hrem : a % 2 with
      | 0 => rfl
      | 1 => rw [hrem] at hm; simp at hm
      | n + 2 => omega
    let a' := a / 2
    have haEq : a = 2 * a' := by dsimp [a']; omega
    have h2 : 2 * (a' * a') = b * b := by
      rw [haEq] at h
      have h4 : (2 * a') * (2 * a') = 4 * (a' * a') := by cring
      omega
    have hbEven : b % 2 = 0 := by
      have hm : (b * b) % 2 = 0 := by rw [← h2]; omega
      have hmod : (b * b) % 2 = ((b % 2) * (b % 2)) % 2 := Nat.mul_mod b b 2
      rw [hmod] at hm
      have hlt : b % 2 < 2 := Nat.mod_lt b (by decide)
      match hrem : b % 2 with
      | 0 => rfl
      | 1 => rw [hrem] at hm; simp at hm
      | n + 2 => omega
    let b' := b / 2
    have hbEq : b = 2 * b' := by dsimp [b']; omega
    have hb'Pos : 0 < b' := by dsimp [b']; omega
    have hb'Lt : b' < b := by dsimp [b']; omega
    have h3 : a' * a' = 2 * (b' * b') := by
      rw [hbEq] at h2
      have h4 : (2 * b') * (2 * b') = 4 * (b' * b') := by cring
      omega
    exact ih b' hb'Lt a' hb'Pos h3

theorem no_nat_sq_mul_five (b a : Nat) (hb : 0 < b) : a * a ≠ 5 * (b * b) := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    intro h
    have ha5 : a % 5 = 0 := by
      have hm : (a * a) % 5 = 0 := by rw [h]; omega
      have hmod : (a * a) % 5 = ((a % 5) * (a % 5)) % 5 := Nat.mul_mod a a 5
      rw [hmod] at hm
      have hlt : a % 5 < 5 := Nat.mod_lt a (by decide)
      match hrem : a % 5 with
      | 0 => rfl
      | 1 => rw [hrem] at hm; simp at hm
      | 2 => rw [hrem] at hm; simp at hm
      | 3 => rw [hrem] at hm; simp at hm
      | 4 => rw [hrem] at hm; simp at hm
      | n + 5 => omega
    let a' := a / 5
    have haEq : a = 5 * a' := by dsimp [a']; omega
    have h2 : 5 * (a' * a') = b * b := by
      rw [haEq] at h
      have h25 : (5 * a') * (5 * a') = 25 * (a' * a') := by cring
      omega
    have hb5 : b % 5 = 0 := by
      have hm : (b * b) % 5 = 0 := by rw [← h2]; omega
      have hmod : (b * b) % 5 = ((b % 5) * (b % 5)) % 5 := Nat.mul_mod b b 5
      rw [hmod] at hm
      have hlt : b % 5 < 5 := Nat.mod_lt b (by decide)
      match hrem : b % 5 with
      | 0 => rfl
      | 1 => rw [hrem] at hm; simp at hm
      | 2 => rw [hrem] at hm; simp at hm
      | 3 => rw [hrem] at hm; simp at hm
      | 4 => rw [hrem] at hm; simp at hm
      | n + 5 => omega
    let b' := b / 5
    have hbEq : b = 5 * b' := by dsimp [b']; omega
    have hb'Pos : 0 < b' := by dsimp [b']; omega
    have hb'Lt : b' < b := by dsimp [b']; omega
    have h3 : a' * a' = 5 * (b' * b') := by
      rw [hbEq] at h2
      have h25 : (5 * b') * (5 * b') = 25 * (b' * b') := by cring
      omega
    exact ih b' hb'Lt a' hb'Pos h3

theorem two_not_sq_Q (x : Q) : x * x ≠ 2 := by
  induction x using Quotient.ind
  rename_i r
  intro h
  have he := Quotient.exact h
  change (r.num * r.num) * 1 = 2 * (r.den * r.den) at he
  have h1 : (r.num.natAbs * r.num.natAbs : Int) = 2 * (r.den.natAbs * r.den.natAbs : Int) := by
    have ha : (r.num.natAbs : Int) * (r.num.natAbs : Int) = r.num * r.num := Int.natAbs_mul_self
    have hb : (r.den.natAbs : Int) * (r.den.natAbs : Int) = r.den * r.den := Int.natAbs_mul_self
    omega
  have hnat : r.num.natAbs * r.num.natAbs = 2 * (r.den.natAbs * r.den.natAbs) := by
    have hcast : ((r.num.natAbs * r.num.natAbs : Nat) : Int) = ((2 * (r.den.natAbs * r.den.natAbs) : Nat) : Int) := by
      simp only [Int.natCast_mul]
      have h2c : ((2 : Nat) : Int) = 2 := rfl
      rw [h2c]; exact h1
    exact Int.ofNat.inj hcast
  have hbPos : 0 < r.den.natAbs := by
    have hd := r.den_pos; omega
  exact no_nat_sq_mul_two r.den.natAbs r.num.natAbs hbPos hnat

theorem five_not_sq_Q (x : Q) : x * x ≠ 5 := by
  induction x using Quotient.ind
  rename_i r
  intro h
  have he := Quotient.exact h
  change (r.num * r.num) * 1 = 5 * (r.den * r.den) at he
  have h1 : (r.num.natAbs * r.num.natAbs : Int) = 5 * (r.den.natAbs * r.den.natAbs : Int) := by
    have ha : (r.num.natAbs : Int) * (r.num.natAbs : Int) = r.num * r.num := Int.natAbs_mul_self
    have hb : (r.den.natAbs : Int) * (r.den.natAbs : Int) = r.den * r.den := Int.natAbs_mul_self
    omega
  have hnat : r.num.natAbs * r.num.natAbs = 5 * (r.den.natAbs * r.den.natAbs) := by
    have hcast : ((r.num.natAbs * r.num.natAbs : Nat) : Int) = ((5 * (r.den.natAbs * r.den.natAbs) : Nat) : Int) := by
      simp only [Int.natCast_mul]
      have h5c : ((5 : Nat) : Int) = 5 := rfl
      rw [h5c]; exact h1
    exact Int.ofNat.inj hcast
  have hbPos : 0 < r.den.natAbs := by
    have hd := r.den_pos; omega
  exact no_nat_sq_mul_five r.den.natAbs r.num.natAbs hbPos hnat

instance quadRadicand2 : QuadRadicand Q (2 : Q) where
  pos := by decide
  nosq := two_not_sq_Q

instance quadRadicand5 : QuadRadicand Q (5 : Q) where
  pos := by decide
  nosq := five_not_sq_Q

abbrev F_sqrt2 := QuadExt Q (2 : Q)
abbrev F_sqrt5 := QuadExt Q (5 : Q)

def d5Rad : F_sqrt5 := ⟨5 / 8, 1 / 8⟩

instance quadRadicandD5 : QuadRadicand F_sqrt5 d5Rad where
  pos := by
    refine ⟨?_, ?_⟩
    · change quadNonneg (d5Rad - 0)
      have h : d5Rad - 0 = ⟨5 / 8, 1 / 8⟩ := by apply quadExt_ext <;> (dsimp [d5Rad]; decide)
      rw [h]; simp only [quadNonneg]; decide
    · intro h
      have heq : (0 : F_sqrt5) - d5Rad = ⟨-(5 / 8), -(1 / 8)⟩ := by apply quadExt_ext <;> (dsimp [d5Rad]; decide)
      change quadNonneg ((0 : F_sqrt5) - d5Rad) at h
      rw [heq] at h
      simp only [quadNonneg] at h
      exact (by decide : ¬ (if (0 : Q) ≤ -(5 / 8) then if (0 : Q) ≤ -(1 / 8) then True else (5 : Q) * -(1 / 8) * -(1 / 8) ≤ -(5 / 8) * -(5 / 8) else (0 : Q) ≤ -(1 / 8) ∧ -(5 / 8) * -(5 / 8) ≤ (5 : Q) * -(1 / 8) * -(1 / 8))) h
  nosq := by
    intro x hx
    -- Field norm `qNorm (x * x) = (qNorm x)^2`, while `qNorm d5Rad = 5 / 16`:
    have hnormMul : qNorm (x * x) = qNorm x * qNorm x := by
      change (x.a * x.a + 5 * x.b * x.b) * (x.a * x.a + 5 * x.b * x.b) -
             5 * (x.a * x.b + x.b * x.a) * (x.a * x.b + x.b * x.a) =
             (x.a * x.a - 5 * x.b * x.b) * (x.a * x.a - 5 * x.b * x.b)
      cring
    have hnormD5 : qNorm d5Rad = 5 / 16 := by
      change (5 / 8 : Q) * (5 / 8) - 5 * (1 / 8) * (1 / 8) = 5 / 16
      decide
    have hEq := congrArg qNorm hx
    rw [hnormMul, hnormD5] at hEq
    have h5 : (4 * qNorm x) * (4 * qNorm x) = 5 := by
      have h16 : (4 : Q) * 4 = 16 := by decide
      calc (4 * qNorm x) * (4 * qNorm x) = 16 * (qNorm x * qNorm x) := by rw [← h16]; q_expand; ac_rfl
        _ = 16 * (5 / 16) := by rw [hEq]
        _ = 5 := by decide
    exact five_not_sq_Q (4 * qNorm x) h5

abbrev F5 := QuadExt F_sqrt5 d5Rad

/-- Concrete first-positive-turn `5`-th root of unity `z_5 = ((sqrt 5 - 1)/4, sqrt((5 + sqrt 5)/8))`
in the constructively ordered field `F5 = Q(sqrt 5)(sqrt((5 + sqrt 5)/8))`. -/
def z5Emb : ComplexOf F5 :=
  ⟨⟨⟨-1 / 4, 1 / 4⟩, 0⟩, ⟨0, 1⟩⟩

/-- `DER-15001` (4d): Constructive inhabitation of `SmallAngleEmbedding 5 F5`
(certifies that the smooth two-mode theorems are non-vacuous in Lean 4.33.0 core). -/
def smallAngleEmb5 : SmallAngleEmbedding 5 F5 where
  z := z5Emb
  hUnit := by
    apply quadExt_ext <;> apply quadExt_ext <;>
      (simp only [cnormF, z5Emb, d5Rad, HAdd.hAdd, Add.add, HMul.hMul, Mul.mul,
                  OfNat.ofNat, qOfNat, qAdd, qMul, natToF]; decide)
  hPow := by
    apply complexOf_ext <;> apply quadExt_ext <;> apply quadExt_ext <;>
      (simp only [cpowF, cmulF, coneF, z5Emb, d5Rad, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub,
                  HMul.hMul, Mul.mul, OfNat.ofNat, qOfNat, qAdd, qSub, qMul, natToF]; decide)
  hSum := by
    apply complexOf_ext <;> apply quadExt_ext <;> apply quadExt_ext <;>
      (simp only [sumFinCF, sumFin, sumFinAux, caddF, czeroF, cpowF, cmulF, coneF, z5Emb, d5Rad,
                  HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, HMul.hMul, Mul.mul,
                  OfNat.ofNat, qOfNat, qAdd, qSub, qMul, natToF]; decide)
  hLamLo := by
    change quadNonneg (natToF F5 (5 * 5) * (1 - z5Emb.re) - 1)
    have hval : natToF F5 (5 * 5) * (1 - z5Emb.re) - 1 = ⟨⟨121 / 4, -25 / 4⟩, 0⟩ := by
      apply quadExt_ext <;> apply quadExt_ext <;>
        (simp only [z5Emb, d5Rad, natToF, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub,
                    HMul.hMul, Mul.mul, OfNat.ofNat, qOfNat, qAdd, qSub, qMul]; decide)
    rw [hval]
    change quadNonneg (⟨⟨121 / 4, -25 / 4⟩, 0⟩ : F5)
    unfold quadNonneg
    have h0 : (0 : F_sqrt5) ≤ ⟨121 / 4, -25 / 4⟩ := by
      change quadNonneg ((⟨121 / 4, -25 / 4⟩ : F_sqrt5) - 0)
      have hsub : (⟨121 / 4, -25 / 4⟩ : F_sqrt5) - 0 = ⟨121 / 4, -25 / 4⟩ := by
        apply quadExt_ext <;> decide
      rw [hsub]; unfold quadNonneg; decide
    have h00 : (0 : F_sqrt5) ≤ 0 := Std.IsPreorder.le_refl 0
    simp only [h0, h00, ↓reduceIte]
  hLamHi := by
    change quadNonneg ((64 : F5) - natToF F5 (5 * 5) * (1 - z5Emb.re))
    have hval : (64 : F5) - natToF F5 (5 * 5) * (1 - z5Emb.re) = ⟨⟨131 / 4, 25 / 4⟩, 0⟩ := by
      apply quadExt_ext <;> apply quadExt_ext <;>
        (simp only [z5Emb, d5Rad, natToF, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub,
                    HMul.hMul, Mul.mul, OfNat.ofNat, qOfNat, qAdd, qSub, qMul]; decide)
    rw [hval]
    unfold quadNonneg
    have h0 : (0 : F_sqrt5) ≤ ⟨131 / 4, 25 / 4⟩ := by
      change quadNonneg ((⟨131 / 4, 25 / 4⟩ : F_sqrt5) - 0)
      have hsub : (⟨131 / 4, 25 / 4⟩ : F_sqrt5) - 0 = ⟨131 / 4, 25 / 4⟩ := by
        apply quadExt_ext <;> decide
      rw [hsub]; unfold quadNonneg; decide
    have h00 : (0 : F_sqrt5) ≤ 0 := Std.IsPreorder.le_refl 0
    simp only [h0, h00, ↓reduceIte]

private theorem der15001_p5_bundle {G : Type} [Field G] [LE G] [LT G] [LawfulOrderLT G]
    [IsLinearOrder G] [OrderedRing G] [DecidableLE G] (E : SmallAngleEmbedding 5 G) :
    meanNormSqF (lapPowF (by decide : 0 < 5) 3 (smoothPsiF E)) ≤ ((16 : G) / 25) * powF (64 : G) 6 ∧
    readoutProbF (smoothReadoutWF E) (twoModeStateF E coneF) = 0 ∧
    (9 : G) / 640000 ≤
      readoutProbF (smoothReadoutWF E)
        (twoModeStateF E (cpowF (cayley1F (smoothTau G 5 * embLambda E)) (5 * 5))) :=
  ⟨(der15001_smooth_regularity_budget (by decide : 5 ≤ 5) E).2,
   (der15001_smooth_fixed_time_negative (by decide : 5 ≤ 5) E).1,
   (der15001_smooth_fixed_time_negative (by decide : 5 ≤ 5) E).2⟩

theorem der15001_small_angle_embedding_p5_inhabited :
    meanNormSqF (lapPowF (by decide : 0 < 5) 3 (smoothPsiF smallAngleEmb5)) ≤ ((16 : F5) / 25) * powF (64 : F5) 6 ∧
    readoutProbF (smoothReadoutWF smallAngleEmb5) (twoModeStateF smallAngleEmb5 coneF) = 0 ∧
    (9 : F5) / 640000 ≤
      readoutProbF (smoothReadoutWF smallAngleEmb5)
        (twoModeStateF smallAngleEmb5 (cpowF (cayley1F (smoothTau F5 5 * embLambda smallAngleEmb5)) (5 * 5))) :=
  der15001_p5_bundle smallAngleEmb5

/-- `DER-15002` (5a): Concrete inhabitation of `der15002_first_quadrant_countermodel` at `K = 1` over `Q` (`z = i`). -/
theorem der15002_countermodel_k1_q :
    (1 : Q) / 2 ≤ cnormF (actionPhaseSum (⟨0, 1⟩ : ComplexOf Q) 0 1 1) / (natToF Q 1 * natToF Q 1) ∧
    cnormF (csubF (⟨0, 1⟩ : ComplexOf Q) coneF) ≤ (4 : Q) / (natToF Q 1 * natToF Q 1) := by
  have hz : cnormF (⟨0, 1⟩ : ComplexOf Q) = 1 := by simp only [cnormF]; decide
  have hz1 : cpowF (⟨0, 1⟩ : ComplexOf Q) 1 = ciF := by
    simp only [cpowF, cmulF, coneF, ciF]; apply complexOf_ext <;> decide
  have hq : ∀ j : Fin 1, (0 : Q) ≤ (cpowF (⟨0, 1⟩ : ComplexOf Q) j.val).re ∧
                          (0 : Q) ≤ (cpowF (⟨0, 1⟩ : ComplexOf Q) j.val).im := by
    intro j
    have hj : j.val = 0 := by omega
    rw [hj]; simp only [cpowF, coneF]; exact ⟨by decide, by decide⟩
  exact der15002_first_quadrant_countermodel hz (by decide : 0 < 1) hz1 hq

/-- `DER-15002` (5b): Concrete inhabitation of `der15002_first_quadrant_countermodel` at `K = 2` over `Q(sqrt 2)`
(`z = (sqrt 2 / 2, sqrt 2 / 2)`). -/
def zK2 : ComplexOf F_sqrt2 := ⟨⟨0, 1 / 2⟩, ⟨0, 1 / 2⟩⟩

theorem der15002_countermodel_k2_sqrt2 :
    (1 : F_sqrt2) / 2 ≤ cnormF (actionPhaseSum zK2 0 1 2) / (natToF F_sqrt2 2 * natToF F_sqrt2 2) ∧
    cnormF (csubF zK2 coneF) ≤ (4 : F_sqrt2) / (natToF F_sqrt2 2 * natToF F_sqrt2 2) := by
  have hz : cnormF zK2 = 1 := by
    apply quadExt_ext <;>
      (simp only [cnormF, zK2, HAdd.hAdd, Add.add, HMul.hMul, Mul.mul, OfNat.ofNat, qOfNat, qAdd, qMul, natToF]; decide)
  have hz2 : cpowF zK2 2 = ciF := by
    apply complexOf_ext <;> apply quadExt_ext <;>
      (simp only [cpowF, cmulF, coneF, ciF, zK2, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub,
                  HMul.hMul, Mul.mul, OfNat.ofNat, qOfNat, qAdd, qSub, qMul, natToF]; decide)
  have hq : ∀ j : Fin 2, (0 : F_sqrt2) ≤ (cpowF zK2 j.val).re ∧
                          (0 : F_sqrt2) ≤ (cpowF zK2 j.val).im := by
    intro j
    rcases j with ⟨jv, hjv⟩
    match jv, hjv with
    | 0, _ =>
      simp only [cpowF, coneF]
      exact ⟨Preorder.le_of_lt (OrderedRing.zero_lt_one (R := F_sqrt2)), Std.IsPreorder.le_refl 0⟩
    | 1, _ =>
      have h1 : cpowF zK2 1 = zK2 := by
        apply complexOf_ext <;> apply quadExt_ext <;>
          (simp only [cpowF, cmulF, coneF, zK2, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub,
                      HMul.hMul, Mul.mul, OfNat.ofNat, qOfNat, qAdd, qSub, qMul, natToF]; decide)
      rw [h1]
      have hpos : (0 : F_sqrt2) ≤ ⟨0, 1 / 2⟩ := by
        change quadNonneg ((⟨0, 1 / 2⟩ : F_sqrt2) - 0)
        have hsub : (⟨0, 1 / 2⟩ : F_sqrt2) - 0 = ⟨0, 1 / 2⟩ := by apply quadExt_ext <;> decide
        rw [hsub]; unfold quadNonneg; decide
      exact ⟨hpos, hpos⟩
  exact der15002_first_quadrant_countermodel hz (by decide : 0 < 2) hz2 hq

end ConstructiveQuadExt

/-! ### `DER-15001` (5): Odd-Grid Out-of-Band Sampling Negative (`N = 2k + 1 >= 3`) -/

/-- Trigonometric polynomial represented by a finite list of `(coefficient, mode_frequency)` pairs. -/
abbrev TrigPoly := List (Q × Nat)

/-- Project a trigonometric polynomial onto `N`-grid Fourier modes (`m ↦ m % N`). -/
def gridModeCoeff (N : Nat) (p : TrigPoly) (r : Nat) : Q :=
  p.foldl (fun acc term => if term.2 % N = r then acc + term.1 else acc) 0

/-- Half-turn free step multiplying each mode `m` by `(-1)^m`. -/
def halfTurnTrig (p : TrigPoly) : TrigPoly :=
  p.map (fun term => (if term.2 % 2 = 0 then term.1 else -term.1, term.2))

/-- Normalized `(chi_0 + chi_1) / sqrt 2` readout probability `P(v) = (c_0 + c_1)^2 / 2` on the `N`-grid. -/
def outOfBandReadout (N : Nat) (p : TrigPoly) : Q :=
  let s := gridModeCoeff N p 0 + gridModeCoeff N p 1
  (s * s) / 2

def oobStateF : TrigPoly := [(3 / 5, 0), (4 / 5, 1)]
def oobStateG (N : Nat) : TrigPoly := [(3 / 5, N), (4 / 5, 1)]

def absQ (x : Q) : Q := if 0 ≤ x then x else -x

/-- `DER-15001` (5): For every odd `N >= 3`, states `f = (3 + 4 z)/5` and `g = (3 z^N + 4 z)/5`
have identical `N`-grid samples initially (`gridModeCoeff N f r = gridModeCoeff N g r` for all `r`),
yet after the half-turn free step `(-1)^m` have readout probabilities `1/50` vs `49/50`,
so EVERY sample-only predictor incurs worst-case error `>= 12/25`. -/
theorem der15001_out_of_band_sampling_negative {N : Nat} (hN : 3 ≤ N) (hodd : N % 2 = 1) :
    (∀ r : Nat, gridModeCoeff N oobStateF r = gridModeCoeff N (oobStateG N) r) ∧
    outOfBandReadout N (halfTurnTrig oobStateF) = 1 / 50 ∧
    outOfBandReadout N (halfTurnTrig (oobStateG N)) = 49 / 50 ∧
    ∀ pred : Q, (12 / 25 : Q) ≤ absQ (pred - 1 / 50) ∨ (12 / 25 : Q) ≤ absQ (pred - 49 / 50) := by
  have hmod0 : 0 % N = 0 := Nat.zero_mod N
  have hmodN : N % N = 0 := Nat.mod_self N
  have hmod1 : 1 % N = 1 := Nat.mod_eq_of_lt (by omega)
  have h1ne0 : (1 : Nat) ≠ 0 := by decide
  have h0ne1 : (0 : Nat) ≠ 1 := by decide
  have hsame : ∀ r : Nat, gridModeCoeff N oobStateF r = gridModeCoeff N (oobStateG N) r := by
    intro r
    simp only [gridModeCoeff, oobStateF, oobStateG, List.foldl, hmod0, hmodN]
  have hf : outOfBandReadout N (halfTurnTrig oobStateF) = 1 / 50 := by
    simp only [outOfBandReadout, halfTurnTrig, gridModeCoeff, oobStateF, List.map, List.foldl,
      hmod0, hmod1, h1ne0, h0ne1, ↓reduceIte]
    decide
  have hg : outOfBandReadout N (halfTurnTrig (oobStateG N)) = 49 / 50 := by
    have hNodd : ¬ (N % 2 = 0) := by omega
    simp only [outOfBandReadout, halfTurnTrig, gridModeCoeff, oobStateG, List.map, List.foldl,
      hmodN, hmod1, h1ne0, h0ne1, hNodd, ↓reduceIte]
    decide
  refine ⟨hsame, hf, hg, ?_⟩
  intro pred
  by_cases hmid : pred ≤ 1 / 2
  · right
    have hneg : ¬ (0 ≤ pred - 49 / 50) := by
      intro h0
      have h1 := (Q.le_iff_sub_nonneg _ _).mp hmid
      have hsum := Q.add_nonneg h0 h1
      have hval : (pred - 49 / 50) + (1 / 2 - pred) = -(12 / 25) := by
        have hc : (1 / 2 : Q) - 49 / 50 = -(12 / 25) := by decide
        calc (pred - 49 / 50) + (1 / 2 - pred) = (pred + -pred) + (1 / 2 - 49 / 50) := by q_expand; ac_rfl
          _ = -(12 / 25) := by rw [Q.add_neg_cancel, Q.zero_add, hc]
      rw [hval] at hsum
      exact (by decide : ¬ ((0 : Q) ≤ -(12 / 25))) hsum
    unfold absQ
    rw [if_neg hneg]
    have h1 := (Q.le_iff_sub_nonneg _ _).mp hmid
    apply (Q.le_iff_sub_nonneg _ _).mpr
    have heq : -(pred - 49 / 50) - 12 / 25 = 1 / 2 - pred := by
      have hc : (49 / 50 : Q) - 12 / 25 = 1 / 2 := by decide
      calc -(pred - 49 / 50) - 12 / 25 = (49 / 50 - 12 / 25) + -pred := by q_expand; ac_rfl
        _ = 1 / 2 - pred := by rw [hc, Q.sub_eq_add_neg]
    rw [heq]; exact h1
  · left
    have hgt : (1 / 2 : Q) ≤ pred := ConstructiveOrderedField.le_of_not_le hmid
    have h1 := (Q.le_iff_sub_nonneg _ _).mp hgt
    have hpos : (0 : Q) ≤ pred - 1 / 50 := by
      have heq : pred - 1 / 50 = (pred - 1 / 2) + 12 / 25 := by
        have hc : -(1 / 2 : Q) + 12 / 25 = -(1 / 50) := by decide
        calc pred - 1 / 50 = pred + -(1 / 50) := Q.sub_eq_add_neg _ _
          _ = pred + (-(1 / 2) + 12 / 25) := by rw [← hc]
          _ = (pred - 1 / 2) + 12 / 25 := by q_expand; ac_rfl
      rw [heq]
      exact Q.add_nonneg h1 (by decide : (0 : Q) ≤ 12 / 25)
    unfold absQ
    rw [if_pos hpos]
    apply (Q.le_iff_sub_nonneg _ _).mpr
    have heq : (pred - 1 / 50) - 12 / 25 = pred - 1 / 2 := by
      have hc : -(1 / 50 : Q) - 12 / 25 = -(1 / 2) := by decide
      calc (pred - 1 / 50) - 12 / 25 = pred + (-(1 / 50) - 12 / 25) := by q_expand; ac_rfl
        _ = pred - 1 / 2 := by rw [hc, Q.sub_eq_add_neg]
    rw [heq]; exact h1

end WitnessedDifference.DiscreteSchrodingerRefinement
