import WitnessedDifference.ClassicalCorner
import Aleph.Sciences.Quantum.ComponentQuantum

/-!
# Drop-one dynamics and field imports: real countermodels on finite carriers

Sources (read-only). TFQM at revision `127b1519ded2786543d727ecb666dcdf079c1795`:
`dag/derivations/11_finite_qm_dynamics/sources/clock_tower_finite_map.md` (Theorem 2.1, the
half step of the swap), `code/python/src/qm/clock_tower_control.py`,
`lean4/ContinuousTimeImport.lean` with `dag/derivations/08_l1_to_l2/tfq_1034_gp_import_continuous_time.md`
(scale-4 interpolants), `code/rust/src/qm/finite_wigner.rs` and
`code/python/src/qm/finite_wigner.py` (the `F3` similarity),
`dag/derivations/independent/l1-imp-transition-probability-law.md`, `lean4/TransitionProbability.lean`
and `dag/derivations/08_l1_to_l2/tfq_1047_l1_imp_transition_probability_law.md` (ray countermodels),
`lean4/CptpClassImport.lean`, `lean4/CollapseDilations.lean` and
`dag/derivations/08_l1_to_l2/tfq_1033_gp_import_cptp_class.md` (collapse dilations),
`dag/derivations/11_finite_qm_dynamics/dynamics_hamilton_noether.md` and
`dag/derivations/11_finite_qm_dynamics/tfq_2619_dyn_algebraic_hamilton.md` (inner derivations),
`dag/derivations/08_l1_to_l2/sources/qm_062_the_u1_selector.md` (the complex carrier), and
`code/rust/src/finite_probability/pfp_realification_j.rs` (realification). PFP at revision
`8050c66900899771766f33e8f5fdd200b7dd9120`:
`code/rust/tests/core_quantum_physics/dynamics/unitary_finite_shadow.rs` (Boolean half step,
four unitary half steps, the `Q(zeta_8)` quarter step). This module is a Lean 4.33 core-only
reconstruction from the statements; no legacy proof is copied (the TFQM Lean files use Mathlib
or different arguments).

Layer: formal distinction and structural obstruction. The sections on the half step, `F3`,
the conditional conjugation, the stretch, the collapse and the complex carrier are drop-one
witnesses for imports of the quantum package: a finite structure that keeps the other
ingredients named in the section and fails the dropped one, or an obstruction showing a weaker
carrier cannot host the ingredient. The sections on inner derivations and on realification
are not drop-one witnesses: they carry supporting positive facts at `d = 2` (every derivation
of `M2` is inner with a Hermitian generator; realification is a faithful multiplicative
embedding whose image is the commutant of `J ⊕ J`). They replace Boolean flag records (the TFQM test `test_import_independence.py`
only lists flags) by actual matrices and maps. It is not an operational specification, not a
performed witnessing, and not an independence theorem for any list of quantum axioms.

Content.
* Half step of the toggle (continuous-time import). Over the Boolean semiring the swap has no
  square root and the identity has exactly two (`bool_swap_no_square_root`,
  `bool_identity_square_roots`). No rational square root (`rational_swap_no_square_root`;
  rational stochastic matrices are among these). Over `Q(i)` the square roots of the swap are
  exactly four, all unitary: `gaussian_half_steps` gives them, `gaussian_swap_square_roots`
  states that every Gaussian-rational root is one of them. `interpolants_square_to_scaled_swap`
  and `interpolants_differ` are the TFQM scale-4 pair on amplitude vectors;
  `zeta8_quarter_step` gives a quarter step over `Z[zeta_8]` whose square is the first half step.
* `F3 = [[1, -1 + i], [1 + i, 1]]` (Wigner import). `f3_gram` (`F3^H F3 = 3 I`),
  `f3_inner`, `f3_preserves_transition_probability`; `f3_ray_inducer_is_multiple`,
  `scaled_f3_not_unitary` (through `ComponentQuantum.mod_three_descent`),
  `f3_not_induced_by_unitary`, `f3_not_induced_by_antilinear`; `orthogonal_calibration`
  (finite orthogonality tests force `F^H F = d I`).
* The conditional-conjugation ray map `T` on `Q(i)^2`: `condConj_involutive`,
  `condConj_coordinate_norms`, `condConj_swap`, `condConj_real_probe`,
  `orthogonal_norm_balance`, `condConj_orthogonality`, `condConj_ray`,
  `condConj_countermodel_values` (`9/10` becomes `1/10`), `condConj_calibrated_not_linear`;
  and `stretch_changes_transition_probability` (`diag(1, 2)`, `1/2` becomes `1/5`).
* Collapse (CPTP import): `collapse_not_invertible`, `collapse_mass_shadow`, `four_dilations`,
  `dilation_census` (with the ancilla prepared at `false`, exactly four reversible dilations).
* Inner derivations at `d = 2` (positive facts, not drop-one witnesses): `inner_derivation`,
  `commutator_is_derivation`, `hamiltonian_generator`, `hamiltonian_unique`.
* The complex carrier (U(1) selector): `gi_mul_eq_zero`, `split_and_dual_zero_divisors`,
  `split_dual_no_root_of_minus_one`, `complex_structure_vs_sign`, `cx_mul`, `cx_add`,
  `cx_embedding`, `gaussian_ring_endo` (a unital ring endomorphism of `Z[i]` is the identity
  or conjugation), `conj_ring_endo`.
* Realification (positive facts at `d = 2`, not drop-one witnesses): `realification_centralizer`, `noncommuting_root_of_minus_one`,
  `commutes_J_iff_cx`, `realify_laws`, `realify_image`.
* Gaussian-integer lemmas: `gnorm_mul`, `gnorm_eq_zero`, `gi_sq_eq_int_sq`,
  `gi_sq_eq_neg_int_sq`.

Admissions: `S0_lean_core_host`; the carriers (`Int`, `ClassicalCorner.GaussInt` for `Z[i]`,
`Z8` for `Z[zeta_8]` as `Int^4` modulo `z^4 + 1`, `Bool` with `||` and `&&`, 2x2 matrices `M2`);
cleared denominators (a rational or Gaussian-rational matrix or vector is an integral one over a
nonzero integer, so only rational data is covered); the Hermitian form conjugate-linear in its
first argument; transition probabilities compared cross-multiplied; a linear map on `M2` given by
its values on the four matrix units; for the dilations, the ancilla prepared at `false` and the
system read as the first coordinate; `DecidableEq` on the carriers.

Restated or corrected against the sources. (1) "No real square root" is carried over `Q`
only; nothing over `R` is claimed. (2) The source's stochastic case needs no separate theorem:
rational stochastic matrices are rational matrices. (3) The four-root count is strengthened:
PFP checks four unitary roots, and the TFQM note counts roots inside the algebra generated by
the swap; here every Gaussian-rational square root of the swap is one of the four.
(4) The TFQM scale-4 interpolants are `halfStep1` and its negative `halfStep4`; their
non-uniqueness is part of the four-root census. (5) The source says no unitary or antiunitary
induces the ray map of `F3` because 3 is not a sum of two rational squares. The arithmetic is
needed only for unitaries: no nonzero antilinear map at all induces it, since `F3` is linear
(`f3_not_induced_by_antilinear`). (6) The U(1) selector is carried as finite facts on three
2-dimensional algebras over the integers: only the Gaussian integers lack zero divisors and
contain a square root of `-1`, and the unital ring endomorphisms of `Z[i]` are exactly the
identity and conjugation. In the source, continuity does the forcing of conjugation; here only
the algebraic statement on `Z[i]` is carried. Continuity, `U(1)` and "only `C` passes" among
all real algebras are not carried.
(7) In `condConj_ray` the scalar may be zero (the image is then the zero vector), so no
nonvanishing hypothesis is used. (8) `dilation_census` needs only a left inverse.

Left out: the quarter-step exclusion over `Q(i)` (only existence over `Z[zeta_8]` is carried);
Stone's theorem, continuity and the clock tower of the TFQM note; the classification of
transition-preserving ray maps as similarities and the two-squares criterion for unitary
normalisation in general dimension (Omega's `RationalUnitaryReachability` holds the criterion);
the fixed-frame tomography route; the subspace-lattice order isomorphism of the stretch (only
invertibility and the changed probability are carried); derivations of `M_n` for `n > 2`; the
quaternion group `Q8`; block realification beyond 2x2 complex matrices; the census of integer
square roots of `-I` (in `scripts/check_drop_one_imports.py`). The QM-207..211 proxy matrix and
the noisy-Born pairing rival are Python checks, labelled as proxies.

No minimum or bound is claimed; "exactly four" is a census of square roots (and of dilations)
on the stated carriers.
-/

namespace WitnessedDifference.DropOneImports

open WitnessedDifference.ClassicalCorner (GaussInt int_sq_nonneg)

/-! ## Carriers: Gaussian integers and 2x2 matrices over a ring-like carrier -/

/-- Addition, negation and subtraction of Gaussian integers (multiplication is
`ClassicalCorner.GaussInt.mul`). -/
def gadd (z w : GaussInt) : GaussInt := ⟨z.re + w.re, z.im + w.im⟩
def gneg (z : GaussInt) : GaussInt := ⟨-z.re, -z.im⟩
def gsub (z w : GaussInt) : GaussInt := ⟨z.re - w.re, z.im - w.im⟩
/-- The integer `n` as a Gaussian integer, and the unit `i`. -/
def gofInt (n : Int) : GaussInt := ⟨n, 0⟩
def gI : GaussInt := ⟨0, 1⟩

scoped instance : Add GaussInt := ⟨gadd⟩
scoped instance : Mul GaussInt := ⟨GaussInt.mul⟩
scoped instance : Neg GaussInt := ⟨gneg⟩
scoped instance : Sub GaussInt := ⟨gsub⟩

private theorem gadd_def (z w : GaussInt) : z + w = ⟨z.re + w.re, z.im + w.im⟩ := rfl
private theorem gsub_def (z w : GaussInt) : z - w = ⟨z.re - w.re, z.im - w.im⟩ := rfl
private theorem gneg_def (z : GaussInt) : -z = ⟨-z.re, -z.im⟩ := rfl
private theorem gmul_def (z w : GaussInt) :
    z * w = ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩ := rfl

private theorem gi_ext {z w : GaussInt} (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w := by
  cases z; cases w; cases h1; cases h2; rfl

private theorem gi_ext_iff {z w : GaussInt} : z = w ↔ z.re = w.re ∧ z.im = w.im :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => gi_ext h.1 h.2⟩

/-- Unfold Gaussian-integer operations to components. -/
macro "gi_unfold" : tactic =>
  `(tactic| simp only [gadd_def, gsub_def, gneg_def, gmul_def, GaussInt.conj, GaussInt.norm,
    gofInt, gI, gi_ext_iff] at *)

/-- Integer ring normalisation of the goal and every hypothesis, then `omega`. -/
macro "zring" : tactic =>
  `(tactic| ((try simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_eq_add_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
    Int.add_zero, Int.zero_add] at *) <;> omega))

/-- Remove multiplications by the constants `0`, `1`, `-1` everywhere, then `omega`
(for statements that are linear once the matrix units are multiplied out). -/
macro "lin" : tactic =>
  `(tactic| ((try simp only [Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero,
    Int.zero_add, Int.sub_zero, Int.zero_sub, Int.neg_zero, Int.sub_eq_add_neg, Int.neg_neg,
    Int.neg_mul, Int.mul_neg] at *) <;> omega))

/-- Split an equality of Gaussian `2x2` matrices, unfolded to components, into its eight
integer equations. -/
macro "split8" : tactic =>
  `(tactic| refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩)

/-- 2x2 matrices `[[a, b], [c, d]]` over a carrier `R`. -/
structure M2 (R : Type) where
  a : R
  b : R
  c : R
  d : R
deriving DecidableEq, Repr

private theorem M2.ext_iff' {R : Type} {A B : M2 R} :
    A = B ↔ A.a = B.a ∧ A.b = B.b ∧ A.c = B.c ∧ A.d = B.d := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩
  · intro ⟨h1, h2, h3, h4⟩; cases A; cases B; cases h1; cases h2; cases h3; cases h4; rfl

def M2.mul {R : Type} [Add R] [Mul R] (A B : M2 R) : M2 R :=
  ⟨A.a * B.a + A.b * B.c, A.a * B.b + A.b * B.d, A.c * B.a + A.d * B.c, A.c * B.b + A.d * B.d⟩
def M2.add {R : Type} [Add R] (A B : M2 R) : M2 R := ⟨A.a + B.a, A.b + B.b, A.c + B.c, A.d + B.d⟩
def M2.sub {R : Type} [Sub R] (A B : M2 R) : M2 R := ⟨A.a - B.a, A.b - B.b, A.c - B.c, A.d - B.d⟩
def M2.smul {R : Type} [Mul R] (s : R) (A : M2 R) : M2 R := ⟨s * A.a, s * A.b, s * A.c, s * A.d⟩

scoped instance {R : Type} [Add R] [Mul R] : Mul (M2 R) := ⟨M2.mul⟩
scoped instance {R : Type} [Add R] : Add (M2 R) := ⟨M2.add⟩
scoped instance {R : Type} [Sub R] : Sub (M2 R) := ⟨M2.sub⟩

private theorem m2mul_def {R : Type} [Add R] [Mul R] (A B : M2 R) : A * B =
    ⟨A.a * B.a + A.b * B.c, A.a * B.b + A.b * B.d, A.c * B.a + A.d * B.c,
      A.c * B.b + A.d * B.d⟩ := rfl
private theorem m2add_def {R : Type} [Add R] (A B : M2 R) :
    A + B = ⟨A.a + B.a, A.b + B.b, A.c + B.c, A.d + B.d⟩ := rfl
private theorem m2sub_def {R : Type} [Sub R] (A B : M2 R) :
    A - B = ⟨A.a - B.a, A.b - B.b, A.c - B.c, A.d - B.d⟩ := rfl

/-- Conjugate transpose over the Gaussian integers. -/
def M2.adj (A : M2 GaussInt) : M2 GaussInt :=
  ⟨A.a.conj, A.c.conj, A.b.conj, A.d.conj⟩

/-- Unfold matrix operations to entries. -/
macro "m2_unfold" : tactic =>
  `(tactic| simp only [m2mul_def, m2add_def, m2sub_def, M2.smul, M2.adj, M2.ext_iff'] at *)

/-- The swap (classical toggle) and the identity, over `Int` and over the Gaussian integers. -/
def swapZ : M2 Int := ⟨0, 1, 1, 0⟩
def idZ : M2 Int := ⟨1, 0, 0, 1⟩
def swapG : M2 GaussInt := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩
def idG : M2 GaussInt := ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩

/-! ## Gaussian-integer arithmetic -/

/-- The Gaussian norm is multiplicative. -/
theorem gnorm_mul (z w : GaussInt) : (z * w).norm = z.norm * w.norm := by
  gi_unfold; zring

private theorem int_sq_eq_zero {x : Int} (h : x * x = 0) : x = 0 := by
  rcases Int.mul_eq_zero.mp h with h | h <;> exact h

private theorem int_sq_sum_zero {x y : Int} (h : x * x + y * y = 0) : x = 0 ∧ y = 0 := by
  have hx := int_sq_nonneg x; have hy := int_sq_nonneg y
  exact ⟨int_sq_eq_zero (by omega), int_sq_eq_zero (by omega)⟩

/-- Only zero has Gaussian norm zero. -/
theorem gnorm_eq_zero {z : GaussInt} (h : z.norm = 0) : z = ⟨0, 0⟩ := by
  unfold GaussInt.norm at h
  obtain ⟨h1, h2⟩ := int_sq_sum_zero h
  exact gi_ext h1 h2

/-- The Gaussian integers have no zero divisors. -/
theorem gi_mul_eq_zero {z w : GaussInt} (h : z * w = ⟨0, 0⟩) : z = ⟨0, 0⟩ ∨ w = ⟨0, 0⟩ := by
  have hn : z.norm * w.norm = 0 := by rw [← gnorm_mul, h]; rfl
  rcases Int.mul_eq_zero.mp hn with h1 | h1
  · exact Or.inl (gnorm_eq_zero h1)
  · exact Or.inr (gnorm_eq_zero h1)

private theorem int_sq_eq_sq {x n : Int} (h : x * x = n * n) : x = n ∨ x = -n := by
  have h' : (x - n) * (x + n) = 0 := by zring
  rcases Int.mul_eq_zero.mp h' with h1 | h1
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- In the Gaussian integers, `z^2 = n^2` for an integer `n` forces `z = n` or `z = -n`. -/
theorem gi_sq_eq_int_sq {z : GaussInt} {n : Int} (h : z * z = ⟨n * n, 0⟩) :
    z = ⟨n, 0⟩ ∨ z = ⟨-n, 0⟩ := by
  obtain ⟨x, y⟩ := z
  gi_unfold
  obtain ⟨h1, h2⟩ := h
  have hxy : x * y = 0 := by zring
  rcases Int.mul_eq_zero.mp hxy with hx | hy
  · subst hx
    have : y * y + n * n = 0 := by zring
    obtain ⟨hy, hn⟩ := int_sq_sum_zero this
    subst hy; subst hn; exact Or.inl ⟨rfl, rfl⟩
  · subst hy
    have : x * x = n * n := by zring
    rcases int_sq_eq_sq this with e | e
    · exact Or.inl ⟨e, rfl⟩
    · exact Or.inr ⟨e, rfl⟩

/-- In the Gaussian integers, `z^2 = -n^2` for an integer `n` forces `z = n i` or `z = -n i`. -/
theorem gi_sq_eq_neg_int_sq {z : GaussInt} {n : Int} (h : z * z = ⟨-(n * n), 0⟩) :
    z = ⟨0, n⟩ ∨ z = ⟨0, -n⟩ := by
  obtain ⟨x, y⟩ := z
  gi_unfold
  obtain ⟨h1, h2⟩ := h
  have hxy : x * y = 0 := by zring
  rcases Int.mul_eq_zero.mp hxy with hx | hy
  · subst hx
    have : y * y = n * n := by zring
    rcases int_sq_eq_sq this with e | e
    · exact Or.inl ⟨rfl, e⟩
    · exact Or.inr ⟨rfl, e⟩
  · subst hy
    have : x * x + n * n = 0 := by zring
    obtain ⟨hx, hn⟩ := int_sq_sum_zero this
    subst hx; subst hn; exact Or.inl ⟨rfl, rfl⟩

/-! ## The half step of the toggle (continuous-time import)

The swap `S` is the classical toggle on two points. Over the Boolean semiring and over the
rationals it has no square root; over `Q(i)` it has exactly four, all unitary. Rational and
Gaussian-rational matrices are carried with denominators cleared: a rational matrix is
`M / n` with `M` integral and `n ≠ 0`, and `(M / n)^2 = S` reads `M * M = n^2 S`. -/

/-- Boolean-semiring 2x2 matrices (`||` as sum, `&&` as product). -/
def bmul (A B : M2 Bool) : M2 Bool :=
  ⟨(A.a && B.a) || (A.b && B.c), (A.a && B.b) || (A.b && B.d),
    (A.c && B.a) || (A.d && B.c), (A.c && B.b) || (A.d && B.d)⟩
def swapB : M2 Bool := ⟨false, true, true, false⟩
def idB : M2 Bool := ⟨true, false, false, true⟩

/-- Over the Boolean semiring the swap has no square root (all sixteen matrices). -/
theorem bool_swap_no_square_root (R : M2 Bool) : bmul R R ≠ swapB := by
  obtain ⟨a, b, c, d⟩ := R
  revert a b c d; decide

/-- Over the Boolean semiring the identity has exactly the two square roots `I` and `S`. -/
theorem bool_identity_square_roots (R : M2 Bool) :
    bmul R R = idB ↔ (R = idB ∨ R = swapB) := by
  obtain ⟨a, b, c, d⟩ := R
  revert a b c d; decide

/-- `n^2 S` over the integers and over the Gaussian integers. -/
def scaledSwapZ (k : Int) : M2 Int := ⟨0, k, k, 0⟩
def scaledSwapG (k : Int) : M2 GaussInt := ⟨⟨0, 0⟩, ⟨k, 0⟩, ⟨k, 0⟩, ⟨0, 0⟩⟩

/-- No rational square root of the swap: no integral `M` and `n ≠ 0` with `M^2 = n^2 S`.
Stochastic matrices with rational entries are among these. -/
theorem rational_swap_no_square_root (M : M2 Int) (n : Int) (hn : n ≠ 0) :
    M * M ≠ scaledSwapZ (n * n) := by
  intro h
  obtain ⟨a, b, c, d⟩ := M
  simp only [scaledSwapZ, m2mul_def, M2.ext_iff'] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hbc : (b - c) * (a + d) = 0 := by zring
  rcases Int.mul_eq_zero.mp hbc with e | e
  · have hc : c = b := by omega
    subst hc
    obtain ⟨ha, hb⟩ := int_sq_sum_zero (show a * a + c * c = 0 by zring)
    subst ha; subst hb
    exact hn (int_sq_eq_zero (by zring))
  · have hd : d = -a := by omega
    subst hd
    exact hn (int_sq_eq_zero (by zring))

/-- The four unitary half steps at scale 2: `2V = e1 (I + S) + i e2 (I - S)` for signs
`e1, e2`. `halfStep1 / 2 = ((1 + i) I + (1 - i) S) / 2`. -/
def halfStep1 : M2 GaussInt := ⟨⟨1, 1⟩, ⟨1, -1⟩, ⟨1, -1⟩, ⟨1, 1⟩⟩
def halfStep2 : M2 GaussInt := ⟨⟨1, -1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, -1⟩⟩
def halfStep3 : M2 GaussInt := ⟨⟨-1, 1⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨-1, 1⟩⟩
def halfStep4 : M2 GaussInt := ⟨⟨-1, -1⟩, ⟨-1, 1⟩, ⟨-1, 1⟩, ⟨-1, -1⟩⟩

/-- Each of the four squares to `4 S` and has `W^H W = 4 I`, so `W / 2` is a unitary square
root of the swap; the four are pairwise distinct and each has a non-real diagonal entry. -/
theorem gaussian_half_steps :
    halfStep1 * halfStep1 = scaledSwapG 4 ∧ halfStep2 * halfStep2 = scaledSwapG 4 ∧
    halfStep3 * halfStep3 = scaledSwapG 4 ∧ halfStep4 * halfStep4 = scaledSwapG 4 ∧
    halfStep1.adj * halfStep1 = M2.smul ⟨4, 0⟩ idG ∧
    halfStep2.adj * halfStep2 = M2.smul ⟨4, 0⟩ idG ∧
    halfStep3.adj * halfStep3 = M2.smul ⟨4, 0⟩ idG ∧
    halfStep4.adj * halfStep4 = M2.smul ⟨4, 0⟩ idG ∧
    halfStep1 ≠ halfStep2 ∧ halfStep1 ≠ halfStep3 ∧ halfStep1 ≠ halfStep4 ∧
    halfStep2 ≠ halfStep3 ∧ halfStep2 ≠ halfStep4 ∧ halfStep3 ≠ halfStep4 ∧
    halfStep1.a.im ≠ 0 ∧ halfStep2.a.im ≠ 0 ∧ halfStep3.a.im ≠ 0 ∧ halfStep4.a.im ≠ 0 := by
  decide

/-- Every Gaussian-rational square root of the swap is one of the four: if `W` is integral,
`n ≠ 0` and `W^2 = n^2 S`, then `2 W = n W_k` for one of the four half steps `W_k`. -/
theorem gaussian_swap_square_roots (W : M2 GaussInt) (n : Int) (hn : n ≠ 0)
    (h : W * W = scaledSwapG (n * n)) :
    M2.smul ⟨2, 0⟩ W = M2.smul ⟨n, 0⟩ halfStep1 ∨ M2.smul ⟨2, 0⟩ W = M2.smul ⟨n, 0⟩ halfStep2 ∨
    M2.smul ⟨2, 0⟩ W = M2.smul ⟨n, 0⟩ halfStep3 ∨ M2.smul ⟨2, 0⟩ W = M2.smul ⟨n, 0⟩ halfStep4 := by
  obtain ⟨a, b, c, d⟩ := W
  simp only [scaledSwapG, m2mul_def, M2.ext_iff'] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hbc : (b - c) * (a + d) = ⟨0, 0⟩ := by gi_unfold; constructor <;> zring
  rcases gi_mul_eq_zero hbc with e | e
  · have hc : c = b := by gi_unfold; exact ⟨by omega, by omega⟩
    subst hc
    have had : (a - d) * (a + d) = ⟨0, 0⟩ := by gi_unfold; constructor <;> zring
    rcases gi_mul_eq_zero had with e' | e'
    · have hd : d = a := by gi_unfold; exact ⟨by omega, by omega⟩
      subst hd
      have hp : (d + c) * (d + c) = ⟨n * n, 0⟩ := by gi_unfold; constructor <;> zring
      have hm : (d - c) * (d - c) = ⟨-(n * n), 0⟩ := by gi_unfold; constructor <;> zring
      rcases gi_sq_eq_int_sq hp with p | p <;> rcases gi_sq_eq_neg_int_sq hm with q | q <;>
        simp only [halfStep1, halfStep2, halfStep3, halfStep4, M2.smul, M2.ext_iff'] <;>
        gi_unfold
      · exact Or.inl ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
          ⟨by omega, by omega⟩⟩
      · exact Or.inr (Or.inl ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
          ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
          ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
          ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩))
    · -- a + d = 0 makes the off-diagonal entry `c (a + d)` vanish, so `n = 0`
      exfalso
      gi_unfold
      have hd1 : d.re = -a.re := by omega
      have hd2 : d.im = -a.im := by omega
      rw [hd1, hd2] at h2
      exact hn (int_sq_eq_zero (by zring))
  · exfalso
    gi_unfold
    have hd1 : d.re = -a.re := by omega
    have hd2 : d.im = -a.im := by omega
    rw [hd1, hd2] at h2
    exact hn (int_sq_eq_zero (by zring))

/-- The scale-4 interpolant of the toggle on amplitude pairs and its negative: both square to
four times the swap on every Gaussian-integer amplitude pair, and they differ at `(1, 0)`. -/
def mulVecG (A : M2 GaussInt) (v : GaussInt × GaussInt) : GaussInt × GaussInt :=
  (A.a * v.1 + A.b * v.2, A.c * v.1 + A.d * v.2)
def negM2 (A : M2 GaussInt) : M2 GaussInt := ⟨-A.a, -A.b, -A.c, -A.d⟩

theorem interpolants_square_to_scaled_swap (v : GaussInt × GaussInt) :
    mulVecG halfStep1 (mulVecG halfStep1 v) = (⟨4 * v.2.re, 4 * v.2.im⟩, ⟨4 * v.1.re, 4 * v.1.im⟩) ∧
    mulVecG (negM2 halfStep1) (mulVecG (negM2 halfStep1) v) =
      (⟨4 * v.2.re, 4 * v.2.im⟩, ⟨4 * v.1.re, 4 * v.1.im⟩) := by
  obtain ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩ := v
  simp only [mulVecG, negM2, halfStep1, Prod.mk.injEq]
  gi_unfold
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> zring

theorem interpolants_differ :
    mulVecG halfStep1 (⟨1, 0⟩, ⟨0, 0⟩) ≠ mulVecG (negM2 halfStep1) (⟨1, 0⟩, ⟨0, 0⟩) := by decide

/-- A quarter step of the swap over `Z[zeta_8]` (`zeta^4 = -1`), coordinates on `1, z, z^2, z^3`. -/
structure Z8 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
deriving DecidableEq, Repr

def Z8.add (x y : Z8) : Z8 := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩
def Z8.mul (x y : Z8) : Z8 :=
  ⟨x.c0 * y.c0 - x.c1 * y.c3 - x.c2 * y.c2 - x.c3 * y.c1,
   x.c0 * y.c1 + x.c1 * y.c0 - x.c2 * y.c3 - x.c3 * y.c2,
   x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 - x.c3 * y.c3,
   x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0⟩
scoped instance : Add Z8 := ⟨Z8.add⟩
scoped instance : Mul Z8 := ⟨Z8.mul⟩

/-- `Q = (1 + z) I + (1 - z) S`: `Q / 2` is a quarter step, `(Q / 2)^4 = S`, and
`(Q / 2)^2` is the first half step `halfStep1 / 2` with `i = z^2`. -/
def quarterStep : M2 Z8 := ⟨⟨1, 1, 0, 0⟩, ⟨1, -1, 0, 0⟩, ⟨1, -1, 0, 0⟩, ⟨1, 1, 0, 0⟩⟩

theorem zeta8_quarter_step :
    quarterStep * quarterStep * (quarterStep * quarterStep) =
      (⟨⟨0, 0, 0, 0⟩, ⟨16, 0, 0, 0⟩, ⟨16, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ : M2 Z8) ∧
    quarterStep * quarterStep =
      (⟨⟨2, 0, 2, 0⟩, ⟨2, 0, -2, 0⟩, ⟨2, 0, -2, 0⟩, ⟨2, 0, 2, 0⟩⟩ : M2 Z8) := by decide

/-! ## Transition probabilities on `Q(i)^2` (Wigner import)

Vectors are Gaussian-integer pairs: the transition probability
`p(x, y) = |<x, y>|^2 / (N(x) N(y))` is invariant under nonzero Gaussian-rational rescaling,
so clearing denominators loses no rational vector. Equalities of transition probabilities are
stated cross-multiplied. -/

abbrev V2 := GaussInt × GaussInt

/-- The Hermitian form `<x, y> = conj(x_0) y_0 + conj(x_1) y_1`, the squared norm, and the
numerator `|<x, y>|^2` of the transition probability. -/
def ip (x y : V2) : GaussInt := x.1.conj * y.1 + x.2.conj * y.2
def vnorm (x : V2) : Int := x.1.norm + x.2.norm
def tpNum (x y : V2) : Int := (ip x y).norm

/-- `p(x, y) = p(x', y')`, cross-multiplied. -/
abbrev TpEq (x y x' y' : V2) : Prop := tpNum x y * vnorm x' * vnorm y' = tpNum x' y' * vnorm x * vnorm y

/-- `u` and `v` lie on one ray (or one of them is zero): `u_0 v_1 = u_1 v_0`. -/
abbrev Par (u v : V2) : Prop := u.1 * v.2 = u.2 * v.1

def e0 : V2 := (⟨1, 0⟩, ⟨0, 0⟩)
def e1 : V2 := (⟨0, 0⟩, ⟨1, 0⟩)

/-- `F3 = [[1, -1 + i], [1 + i, 1]]`. -/
def F3 : M2 GaussInt := ⟨⟨1, 0⟩, ⟨-1, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩⟩

/-- `F3^H F3 = 3 I`. -/
theorem f3_gram : F3.adj * F3 = M2.smul ⟨3, 0⟩ idG := by decide

/-- `<F3 x, F3 y> = 3 <x, y>` (written `<x, y> + <x, y> + <x, y>`) for every pair of vectors. -/
theorem f3_inner (x y : V2) : ip (mulVecG F3 x) (mulVecG F3 y) = ip x y + ip x y + ip x y := by
  obtain ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ := x
  obtain ⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩ := y
  simp only [ip, mulVecG, F3]
  gi_unfold
  constructor <;> zring

/-- `F3` preserves every transition probability: `p(F3 x, F3 y) = p(x, y)`. -/
theorem f3_preserves_transition_probability (x y : V2) :
    TpEq (mulVecG F3 x) (mulVecG F3 y) x y := by
  have hxy := f3_inner x y
  have hxx := f3_inner x x
  have hyy := f3_inner y y
  have nx : vnorm (mulVecG F3 x) = vnorm x + vnorm x + vnorm x := by
    have := congrArg GaussInt.re hxx
    obtain ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ := x
    simp only [ip, vnorm] at this ⊢
    gi_unfold; zring
  have ny : vnorm (mulVecG F3 y) = vnorm y + vnorm y + vnorm y := by
    have := congrArg GaussInt.re hyy
    obtain ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ := y
    simp only [ip, vnorm] at this ⊢
    gi_unfold; zring
  have tn : tpNum (mulVecG F3 x) (mulVecG F3 y) =
      tpNum x y + tpNum x y + tpNum x y + (tpNum x y + tpNum x y + tpNum x y) +
        (tpNum x y + tpNum x y + tpNum x y) := by
    simp only [tpNum]; rw [hxy]
    obtain ⟨z1, z2⟩ := ip x y
    gi_unfold; zring
  simp only [TpEq]; rw [nx, ny, tn]
  generalize tpNum x y = t
  generalize vnorm x = X
  generalize vnorm y = Y
  zring

/-- A linear map that sends every vector onto the ray of its `F3` image is a scalar multiple
of `F3` (three test vectors suffice). -/
theorem f3_ray_inducer_is_multiple (W : M2 GaussInt)
    (h : ∀ x : V2, Par (mulVecG W x) (mulVecG F3 x)) : W = M2.smul W.a F3 := by
  have h0 := h e0
  have h1 := h e1
  have h2 := h (⟨1, 0⟩, ⟨1, 0⟩)
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := W
  simp only [Par, mulVecG, F3, e0, e1, M2.smul, M2.ext_iff'] at h0 h1 h2 ⊢
  gi_unfold
  obtain ⟨p1, p2⟩ := h0; obtain ⟨q1, q2⟩ := h1; obtain ⟨r1, r2⟩ := h2
  split8 <;> lin

/-- No unitary multiple of `F3`: `(a F3)^H (a F3) = n^2 I` forces `n = 0`, because
`3 N(a) = n^2` has no nonzero integer solution (`ComponentQuantum.mod_three_descent`). -/
theorem scaled_f3_not_unitary (s : GaussInt) (n : Int) (hn : n ≠ 0) :
    (M2.smul s F3).adj * M2.smul s F3 ≠ M2.smul ⟨n * n, 0⟩ idG := by
  intro h
  obtain ⟨a1, a2⟩ := s
  simp only [F3, idG, M2.smul, M2.adj, m2mul_def, M2.ext_iff'] at h
  obtain ⟨h1, -, -, -⟩ := h
  gi_unfold
  obtain ⟨h1, -⟩ := h1
  have key' : (a1 * a1 + a2 * a2) + (a1 * a1 + a2 * a2) + (a1 * a1 + a2 * a2) = n * n := by
    zring
  have key : 3 * (a1 * a1 + a2 * a2) = n * n := by omega
  have hA := Int.natAbs_mul_self' a1
  have hB := Int.natAbs_mul_self' a2
  have hN := Int.natAbs_mul_self' n
  have hnat : 3 * (a1.natAbs * a1.natAbs + a2.natAbs * a2.natAbs) = n.natAbs * n.natAbs := by
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_mul, Int.natCast_add]
    have : ((3 : Nat) : Int) = 3 := rfl
    rw [this]; omega
  obtain ⟨-, -, hd⟩ := WitnessedDifference.ComponentQuantum.mod_three_descent _ _ _ hnat
  exact hn (Int.natAbs_eq_zero.mp hd)

/-- The ray map of `F3` is induced by no Gaussian-rational unitary: no integral `W` with
`W^H W = n^2 I`, `n ≠ 0`, sends every vector onto the ray of its `F3` image. -/
theorem f3_not_induced_by_unitary (W : M2 GaussInt) (n : Int) (hn : n ≠ 0)
    (hU : W.adj * W = M2.smul ⟨n * n, 0⟩ idG) :
    ¬ ∀ x : V2, Par (mulVecG W x) (mulVecG F3 x) := by
  intro h
  have hW := f3_ray_inducer_is_multiple W h
  rw [hW] at hU
  exact scaled_f3_not_unitary W.a n hn hU

def conjV (x : V2) : V2 := (x.1.conj, x.2.conj)
def zeroM : M2 GaussInt := ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

/-- Nor by any antiunitary: no nonzero antilinear map `x ↦ W conj(x)` sends every vector onto
the ray of its `F3` image (four test vectors, the last one `e0 + i e1`). -/
theorem f3_not_induced_by_antilinear (W : M2 GaussInt) (hW : W ≠ zeroM) :
    ¬ ∀ x : V2, Par (mulVecG W (conjV x)) (mulVecG F3 x) := by
  intro h
  have h0 := h e0
  have h1 := h e1
  have h2 := h (⟨1, 0⟩, ⟨1, 0⟩)
  have h3 := h (⟨1, 0⟩, ⟨0, 1⟩)
  apply hW
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := W
  simp only [Par, mulVecG, conjV, F3, e0, e1, zeroM, M2.ext_iff', GaussInt.conj] at h0 h1 h2 h3 ⊢
  gi_unfold
  obtain ⟨p1, p2⟩ := h0; obtain ⟨q1, q2⟩ := h1; obtain ⟨r1, r2⟩ := h2; obtain ⟨t1, t2⟩ := h3
  split8 <;> lin

/-- Finite orthogonality calibration: if `<F e0, F e1> = 0` and
`<F (e0 + e1), F (e0 - e1)> = 0`, then `F^H F = d I` with `d = N(F e0)`. -/
theorem orthogonal_calibration (F : M2 GaussInt)
    (h0 : ip (mulVecG F e0) (mulVecG F e1) = ⟨0, 0⟩)
    (h1 : ip (mulVecG F (⟨1, 0⟩, ⟨1, 0⟩)) (mulVecG F (⟨1, 0⟩, ⟨-1, 0⟩)) = ⟨0, 0⟩) :
    F.adj * F = M2.smul ⟨vnorm (mulVecG F e0), 0⟩ idG := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := F
  simp only [ip, vnorm, mulVecG, e0, e1, idG, M2.smul, M2.adj, m2mul_def, M2.ext_iff'] at h0 h1 ⊢
  gi_unfold
  obtain ⟨h0r, h0i⟩ := h0
  obtain ⟨h1r, h1i⟩ := h1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> zring

/-! ### The conditional-conjugation countermodel

`T(x) = conj(x)` when `|x_0|^2 = |x_1|^2`, and `T(x) = x` otherwise. -/

def condConj (x : V2) : V2 := if x.1.norm = x.2.norm then conjV x else x

private theorem gnorm_conj (z : GaussInt) : z.conj.norm = z.norm := by
  gi_unfold; zring

/-- `T` is an involution. -/
theorem condConj_involutive (x : V2) : condConj (condConj x) = x := by
  unfold condConj
  by_cases hb : x.1.norm = x.2.norm
  · have hb' : (conjV x).1.norm = (conjV x).2.norm := by
      simp only [conjV, gnorm_conj]; exact hb
    rw [if_pos hb, if_pos hb']
    obtain ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ := x
    simp only [conjV, GaussInt.conj, Int.neg_neg]
  · rw [if_neg hb, if_neg hb]

/-- `T` preserves both coordinate norms, hence the total norm and every basis probability. -/
theorem condConj_coordinate_norms (x : V2) :
    (condConj x).1.norm = x.1.norm ∧ (condConj x).2.norm = x.2.norm := by
  unfold condConj
  by_cases hb : x.1.norm = x.2.norm
  · rw [if_pos hb]; exact ⟨gnorm_conj _, gnorm_conj _⟩
  · rw [if_neg hb]; exact ⟨rfl, rfl⟩

/-- `T` commutes with the report swap. -/
theorem condConj_swap (x : V2) : condConj (x.2, x.1) = ((condConj x).2, (condConj x).1) := by
  unfold condConj
  by_cases hb : x.1.norm = x.2.norm
  · rw [if_pos hb.symm, if_pos hb]; rfl
  · rw [if_neg (fun h => hb h.symm), if_neg hb]

/-- Real probes do not see `T`: for a probe `p` with real coordinates,
`|<p, T x>|^2 = |<p, x>|^2`. -/
theorem condConj_real_probe (p x : V2) (h1 : p.1.im = 0) (h2 : p.2.im = 0) :
    tpNum p (condConj x) = tpNum p x := by
  unfold condConj
  by_cases hb : x.1.norm = x.2.norm
  · rw [if_pos hb]
    obtain ⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩ := p
    obtain ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ := x
    simp only at h1 h2
    subst h1; subst h2
    simp only [tpNum, ip, conjV]
    gi_unfold; zring
  · rw [if_neg hb]

private theorem gnorm_neg (z : GaussInt) : (-z).norm = z.norm := by
  gi_unfold; zring

/-- Orthogonal vectors have balanced coordinate norms: `<x, y> = 0` gives
`|x_0|^2 |y_0|^2 = |x_1|^2 |y_1|^2`. -/
theorem orthogonal_norm_balance (x y : V2) (h : ip x y = ⟨0, 0⟩) :
    x.1.norm * y.1.norm = x.2.norm * y.2.norm := by
  have e : x.1.conj * y.1 = -(x.2.conj * y.2) := by
    simp only [ip] at h; gi_unfold; exact ⟨by omega, by omega⟩
  have := congrArg GaussInt.norm e
  rw [gnorm_neg, gnorm_mul, gnorm_mul, gnorm_conj, gnorm_conj] at this
  exact this

private theorem zero_of_balanced_zero {x : V2} (h1 : x.1.norm = 0) (h2 : x.2.norm = 0) :
    x = (⟨0, 0⟩, ⟨0, 0⟩) := by
  obtain ⟨u, v⟩ := x
  simp only at h1 h2
  rw [gnorm_eq_zero h1, gnorm_eq_zero h2]

private theorem condConj_of_bal {x : V2} (h : x.1.norm = x.2.norm) : condConj x = conjV x :=
  if_pos h
private theorem condConj_of_not {x : V2} (h : ¬ x.1.norm = x.2.norm) : condConj x = x :=
  if_neg h

private theorem condConj_zero : condConj (⟨0, 0⟩, ⟨0, 0⟩) = (⟨0, 0⟩, ⟨0, 0⟩) := by decide

private theorem condConj_orth_forward (x y : V2) (h : ip x y = ⟨0, 0⟩) :
    ip (condConj x) (condConj y) = ⟨0, 0⟩ := by
  have hb := orthogonal_norm_balance x y h
  by_cases hx : x.1.norm = x.2.norm <;> by_cases hy : y.1.norm = y.2.norm
  · rw [condConj_of_bal hx, condConj_of_bal hy]
    obtain ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ := x
    obtain ⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩ := y
    simp only [ip, conjV] at h ⊢
    gi_unfold; exact ⟨by zring, by zring⟩
  · -- `x` balanced, `y` not: the balance identity forces `x = 0`
    have hk : x.1.norm * (y.1.norm - y.2.norm) = 0 := by rw [hx] at hb ⊢; zring
    rcases Int.mul_eq_zero.mp hk with hk | hk
    · rw [zero_of_balanced_zero hk (hx ▸ hk), condConj_of_not hy, condConj_zero]
      obtain ⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩ := y
      simp only [ip]
      gi_unfold; exact ⟨by zring, by zring⟩
    · exact absurd (by omega) hy
  · have hk : y.1.norm * (x.1.norm - x.2.norm) = 0 := by rw [hy] at hb ⊢; zring
    rcases Int.mul_eq_zero.mp hk with hk | hk
    · rw [zero_of_balanced_zero hk (hy ▸ hk), condConj_of_not hx, condConj_zero]
      obtain ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ := x
      simp only [ip]
      gi_unfold; exact ⟨by zring, by zring⟩
    · exact absurd (by omega) hx
  · rw [condConj_of_not hx, condConj_of_not hy]; exact h

/-- `T` preserves orthogonality in both directions (zero vectors included). -/
theorem condConj_orthogonality (x y : V2) :
    ip x y = ⟨0, 0⟩ ↔ ip (condConj x) (condConj y) = ⟨0, 0⟩ := by
  constructor
  · exact condConj_orth_forward x y
  · intro h
    have := condConj_orth_forward _ _ h
    rwa [condConj_involutive, condConj_involutive] at this

/-- `T` is a ray map: `T (s x)` lies on the ray of `T x` for every scalar `s` (for `s = 0`
the left side is the zero vector). -/
theorem condConj_ray (s : GaussInt) (x : V2) :
    Par (condConj (s * x.1, s * x.2)) (condConj x) := by
  by_cases hs : s = ⟨0, 0⟩
  · subst hs
    have e : condConj ((⟨0, 0⟩ : GaussInt) * x.1, (⟨0, 0⟩ : GaussInt) * x.2) = (⟨0, 0⟩, ⟨0, 0⟩) := by
      have : ((⟨0, 0⟩ : GaussInt) * x.1, (⟨0, 0⟩ : GaussInt) * x.2) = (⟨0, 0⟩, ⟨0, 0⟩) := by
        obtain ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ := x
        simp only [Prod.mk.injEq]; gi_unfold; exact ⟨⟨by lin, by lin⟩, ⟨by lin, by lin⟩⟩
      rw [this, condConj_zero]
    rw [e]; simp only [Par]; gi_unfold; exact ⟨by lin, by lin⟩
  have hsn : s.norm ≠ 0 := fun h => hs (gnorm_eq_zero h)
  have hbal : (s * x.1).norm = (s * x.2).norm ↔ x.1.norm = x.2.norm := by
    rw [gnorm_mul, gnorm_mul]
    exact ⟨Int.eq_of_mul_eq_mul_left hsn, fun h => by rw [h]⟩
  unfold condConj
  by_cases hx : x.1.norm = x.2.norm
  · rw [if_pos (hbal.mpr hx), if_pos hx]
    obtain ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ := x
    obtain ⟨s1, s2⟩ := s
    simp only [Par, conjV]
    gi_unfold; exact ⟨by zring, by zring⟩
  · rw [if_neg (fun h => hx (hbal.mp h)), if_neg hx]
    obtain ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ := x
    obtain ⟨s1, s2⟩ := s
    simp only [Par]
    gi_unfold; exact ⟨by zring, by zring⟩

def vecA : V2 := (⟨1, 0⟩, ⟨0, 1⟩)
def vecB : V2 := (⟨1, 0⟩, ⟨0, 2⟩)

/-- The countermodel values: `p(a, b) = 9/10` (numerator 9, norms 2 and 5) but
`p(T a, T b) = 1/10`; the imaginary probe `a = e0 + i e1` has `p(a, a) = 1` and
`p(a, T a) = 0`. So `T` does not preserve transition probabilities. -/
theorem condConj_countermodel_values :
    tpNum vecA vecB = 9 ∧ vnorm vecA = 2 ∧ vnorm vecB = 5 ∧
    tpNum (condConj vecA) (condConj vecB) = 1 ∧
    vnorm (condConj vecA) = 2 ∧ vnorm (condConj vecB) = 5 ∧
    ¬ TpEq (condConj vecA) (condConj vecB) vecA vecB ∧
    tpNum vecA vecA = vnorm vecA * vnorm vecA ∧ tpNum vecA (condConj vecA) = 0 := by decide

/-- `T` passes the finite orthogonality calibration but is not linear:
`T(e0 + i e1) ≠ T e0 + i T e1`. -/
theorem condConj_calibrated_not_linear :
    ip (condConj e0) (condConj e1) = ⟨0, 0⟩ ∧
    ip (condConj (⟨1, 0⟩, ⟨1, 0⟩)) (condConj (⟨1, 0⟩, ⟨-1, 0⟩)) = ⟨0, 0⟩ ∧
    condConj vecA ≠ ((condConj e0).1 + gI * (condConj e1).1,
      (condConj e0).2 + gI * (condConj e1).2) := by decide

/-- The stretch `D = diag(1, 2)` is invertible over `Q` (`D diag(2, 1) = 2 I`), yet
`p(e0, (1, 1)) = 1/2` while `p(D e0, D (1, 1)) = 1/5`. -/
def stretch : M2 GaussInt := ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩⟩

theorem stretch_changes_transition_probability :
    stretch * ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩ = M2.smul ⟨2, 0⟩ idG ∧
    tpNum e0 (⟨1, 0⟩, ⟨1, 0⟩) = 1 ∧ vnorm e0 = 1 ∧ vnorm (⟨1, 0⟩, ⟨1, 0⟩) = 2 ∧
    tpNum (mulVecG stretch e0) (mulVecG stretch (⟨1, 0⟩, ⟨1, 0⟩)) = 1 ∧
    vnorm (mulVecG stretch (⟨1, 0⟩, ⟨1, 0⟩)) = 5 ∧
    ¬ TpEq (mulVecG stretch e0) (mulVecG stretch (⟨1, 0⟩, ⟨1, 0⟩)) e0 (⟨1, 0⟩, ⟨1, 0⟩) := by
  decide

/-! ## Reversible dilations of the collapse (CPTP import)

The collapse `Bool -> Bool` sends both points to `false`. It has no inverse, yet it is the
system output of reversible maps on `Bool × Bool` with the ancilla prepared at `false`; there
are exactly four such maps. -/

def collapse (_ : Bool) : Bool := false

/-- The collapse has no left inverse (so no two-sided inverse). -/
theorem collapse_not_invertible (g : Bool → Bool) : ¬ ∀ q, g (collapse q) = q := by
  intro h
  have h0 := h false
  have h1 := h true
  simp only [collapse] at h0 h1
  rw [h0] at h1
  cases h1

/-- Its integer mass image `(wF, wT) ↦ (wF + wT, 0)` keeps the total and, on nonnegative
weights, nonnegativity. -/
def collapseMass (w : Int × Int) : Int × Int := (w.1 + w.2, 0)

theorem collapse_mass_shadow (w : Int × Int) (h1 : 0 ≤ w.1) (h2 : 0 ≤ w.2) :
    (collapseMass w).1 + (collapseMass w).2 = w.1 + w.2 ∧
    0 ≤ (collapseMass w).1 ∧ 0 ≤ (collapseMass w).2 := by
  simp only [collapseMass]
  exact ⟨by omega, by omega, by omega⟩

/-- The four dilations, indexed by the bits `p` (on the prepared ancilla) and `u` (on the
unprepared one): `(q, false) ↦ (false, q xor p)`, `(q, true) ↦ (true, q xor u)`. -/
def dilation (p u : Bool) (x : Bool × Bool) : Bool × Bool :=
  if x.2 then (true, xor x.1 u) else (false, xor x.1 p)
def dilationInv (p u : Bool) (y : Bool × Bool) : Bool × Bool :=
  if y.1 then (xor y.2 u, true) else (xor y.2 p, false)

/-- Each of the four is reversible (it has a two-sided inverse) and has the collapse as its
system output on the prepared ancilla; the four are pairwise distinct. -/
theorem four_dilations :
    (∀ p u a b : Bool, dilationInv p u (dilation p u (a, b)) = (a, b) ∧
      dilation p u (dilationInv p u (a, b)) = (a, b)) ∧
    (∀ p u q : Bool, (dilation p u (q, false)).1 = collapse q) ∧
    (∀ p u p' u' : Bool, (∀ a b : Bool, dilation p u (a, b) = dilation p' u' (a, b)) →
      p = p' ∧ u = u') := by decide

private theorem census_core : ∀ b1 b2 a3 b3 a4 b4 : Bool,
    (false, b1) ≠ (false, b2) → (false, b1) ≠ (a3, b3) → (false, b1) ≠ (a4, b4) →
    (false, b2) ≠ (a3, b3) → (false, b2) ≠ (a4, b4) → (a3, b3) ≠ (a4, b4) →
    b2 = !b1 ∧ a3 = true ∧ a4 = true ∧ b4 = !b3 := by
  intro b1 b2 a3 b3 a4 b4
  cases b1 <;> cases b2 <;> cases a3 <;> cases b3 <;> cases a4 <;> cases b4 <;> decide

/-- Every reversible dilation is one of the four: a map `f` on `Bool × Bool` with a left
inverse whose first output on `(q, false)` is `collapse q` equals `dilation p u` for some bits. -/
theorem dilation_census (f g : Bool × Bool → Bool × Bool) (hl : ∀ x, g (f x) = x)
    (hr : ∀ q, (f (q, false)).1 = collapse q) : ∃ p u : Bool, ∀ x, f x = dilation p u x := by
  have inj : ∀ x y, f x = f y → x = y := fun x y h => by rw [← hl x, ← hl y, h]
  have d : ∀ x y, x ≠ y → f x ≠ f y := fun x y hxy h => hxy (inj x y h)
  have e1 : f (false, false) = (false, (f (false, false)).2) := Prod.ext (hr false) rfl
  have e2 : f (true, false) = (false, (f (true, false)).2) := Prod.ext (hr true) rfl
  have e3 : f (false, true) = ((f (false, true)).1, (f (false, true)).2) := rfl
  have e4 : f (true, true) = ((f (true, true)).1, (f (true, true)).2) := rfl
  have d12 := d (false, false) (true, false) (by decide)
  have d13 := d (false, false) (false, true) (by decide)
  have d14 := d (false, false) (true, true) (by decide)
  have d23 := d (true, false) (false, true) (by decide)
  have d24 := d (true, false) (true, true) (by decide)
  have d34 := d (false, true) (true, true) (by decide)
  rw [e1, e2] at d12; rw [e1, e3] at d13; rw [e1, e4] at d14
  rw [e2, e3] at d23; rw [e2, e4] at d24; rw [e3, e4] at d34
  obtain ⟨h2, h3a, h4a, h4⟩ := census_core _ _ _ _ _ _ d12 d13 d14 d23 d24 d34
  refine ⟨(f (false, false)).2, (f (false, true)).2, fun x => ?_⟩
  obtain ⟨a, b⟩ := x
  cases a <;> cases b <;> simp only [dilation, Bool.false_xor, Bool.true_xor, if_true, if_false,
    Bool.false_eq_true]
  · exact Prod.ext (hr false) rfl
  · exact Prod.ext h3a rfl
  · exact Prod.ext (hr true) h2
  · exact Prod.ext h4a h4

/-! ## Inner derivations of `M2(Q(i))` (Hamiltonian generator)

Supporting positive facts at `d = 2`, not a drop-one witness. A Gaussian-rational linear map
on `M2` is given by its values `D i j` on the four matrix units (cleared to integral values;
the statements are homogeneous). -/

def gone : GaussInt := ⟨1, 0⟩
def gzero : GaussInt := ⟨0, 0⟩

/-- The matrix units `E_ij` (`false` = index 0, `true` = index 1). -/
def unitM : Bool → Bool → M2 GaussInt
  | false, false => ⟨gone, gzero, gzero, gzero⟩
  | false, true => ⟨gzero, gone, gzero, gzero⟩
  | true, false => ⟨gzero, gzero, gone, gzero⟩
  | true, true => ⟨gzero, gzero, gzero, gone⟩

/-- Leibniz on the matrix units: `D(E_ij E_kl) = D(E_ij) E_kl + E_ij D(E_kl)`, where
`E_ij E_kl = [j = k] E_il`. -/
def Leibniz (D : Bool → Bool → M2 GaussInt) : Prop :=
  ∀ i j k l : Bool, (if j = k then D i l else zeroM) = D i j * unitM k l + unitM i j * D k l

/-- `S = D(E_00) E_00 + D(E_10) E_01`. -/
def innerS (D : Bool → Bool → M2 GaussInt) : M2 GaussInt :=
  D false false * unitM false false + D true false * unitM false true

/-- Every derivation of `M2` is inner: `D(E_ij) = [S, E_ij]`. -/
theorem inner_derivation (D : Bool → Bool → M2 GaussInt) (hL : Leibniz D) (i j : Bool) :
    D i j = innerS D * unitM i j - unitM i j * innerS D := by
  have h0 := hL i j false false
  have h1 := hL i j true false
  cases i <;> cases j <;>
    simp only [innerS, unitM, zeroM, gone, gzero, if_true, if_false, reduceCtorEq,
      Bool.false_eq_true] at h0 h1 ⊢ <;>
    clear hL <;> m2_unfold <;> gi_unfold <;> split8 <;> lin

/-- The hypothesis is satisfiable: `[F3, ·]` is a derivation. -/
theorem commutator_is_derivation :
    Leibniz (fun i j => F3 * unitM i j - unitM i j * F3) := by
  unfold Leibniz; decide

/-- A `*`-derivation (`D(E_ji) = D(E_ij)^H`) is generated by a Hermitian matrix:
`H = i (S - S^H)` has `H^H = H` and `2 D(E_ij) = -i [H, E_ij]`, the Hamiltonian form with the
factor 2 cleared. -/
theorem hamiltonian_generator (D : Bool → Bool → M2 GaussInt) (hL : Leibniz D)
    (hstar : ∀ i j, D j i = (D i j).adj) :
    (M2.smul gI (innerS D - (innerS D).adj)).adj = M2.smul gI (innerS D - (innerS D).adj) ∧
    ∀ i j, M2.smul ⟨2, 0⟩ (D i j) =
      M2.smul ⟨0, -1⟩ (M2.smul gI (innerS D - (innerS D).adj) * unitM i j -
        unitM i j * M2.smul gI (innerS D - (innerS D).adj)) := by
  have d00 := inner_derivation D hL false false
  have d01 := inner_derivation D hL false true
  have d10 := inner_derivation D hL true false
  have d11 := inner_derivation D hL true true
  have s00 := hstar false false
  have s01 := hstar false true
  have s10 := hstar true false
  have s11 := hstar true true
  refine ⟨?_, fun i j => ?_⟩
  · clear d00 d01 d10 d11 s00 s01 s10 s11 hL hstar
    generalize innerS D = S
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := S
    simp only [gI]
    m2_unfold; gi_unfold; split8 <;> lin
  · clear hL hstar
    cases i <;> cases j <;>
      simp only [innerS, unitM, gone, gzero, gI] at d00 d01 d10 d11 s00 s01 s10 s11 ⊢ <;>
      m2_unfold <;> gi_unfold <;> split8 <;> lin

/-- The commutant of the matrix units is scalar; for Hermitian generators the scalar is
rational, so two Hamiltonians of one derivation differ by a rational multiple of `I`. -/
theorem hamiltonian_unique (H1 H2 : M2 GaussInt) (h1 : H1.adj = H1) (h2 : H2.adj = H2)
    (h : ∀ i j, H1 * unitM i j - unitM i j * H1 = H2 * unitM i j - unitM i j * H2) :
    ∃ r : Int, H1 - H2 = M2.smul ⟨r, 0⟩ idG := by
  have c00 := h false false
  have c01 := h false true
  have c10 := h true false
  refine ⟨H1.a.re - H2.a.re, ?_⟩
  clear h
  simp only [unitM, gone, gzero, idG] at c00 c01 c10 ⊢
  m2_unfold; gi_unfold; split8 <;> lin

/-! ## What selects the complex carrier (U(1) selector)

Three 2-dimensional algebras on integer pairs `a + b t`: complex (`t^2 = -1`, the Gaussian
integers), split-complex (`t^2 = 1`) and dual (`t^2 = 0`). -/

def splitMul (x y : Int × Int) : Int × Int := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def dualMul (x y : Int × Int) : Int × Int := (x.1 * y.1, x.1 * y.2 + x.2 * y.1)

/-- Split-complex and dual numbers have zero divisors (`(1 + j)(1 - j) = 0`, `e e = 0`);
the Gaussian integers have none (`gi_mul_eq_zero`), and `i^2 = -1`. -/
theorem split_and_dual_zero_divisors :
    splitMul (1, 1) (1, -1) = (0, 0) ∧ dualMul (0, 1) (0, 1) = (0, 0) ∧
    gI * gI = ⟨-1, 0⟩ := by decide

/-- Neither split-complex nor dual rationals contain a square root of `-1`: no integral `x`
and `n ≠ 0` with `x^2 = -n^2`. -/
theorem split_dual_no_root_of_minus_one (x : Int × Int) (n : Int) (hn : n ≠ 0) :
    splitMul x x ≠ (-(n * n), 0) ∧ dualMul x x ≠ (-(n * n), 0) := by
  obtain ⟨a, b⟩ := x
  simp only [splitMul, dualMul]
  have ha := int_sq_nonneg a
  have hb := int_sq_nonneg b
  have hn2 := int_sq_nonneg n
  constructor
  · intro h
    simp only [Prod.mk.injEq] at h
    exact hn (int_sq_eq_zero (by omega))
  · intro h
    simp only [Prod.mk.injEq] at h
    exact hn (int_sq_eq_zero (by omega))

/-- `J = [[0, -1], [1, 0]]` squares to `-I`, the sign carrier `diag(1, -1)` squares to `+I`. -/
def Jz : M2 Int := ⟨0, -1, 1, 0⟩
def signZ : M2 Int := ⟨1, 0, 0, -1⟩
def zeroZ : M2 Int := ⟨0, 0, 0, 0⟩

theorem complex_structure_vs_sign :
    Jz * Jz = ⟨-1, 0, 0, -1⟩ ∧ signZ * signZ = idZ ∧ Jz * signZ ≠ signZ * Jz := by decide

/-- The embedding `a + b i ↦ a I + b J` of `Z[i]` into `M2(Z)`. -/
def cx (z : GaussInt) : M2 Int := ⟨z.re, -z.im, z.im, z.re⟩

theorem cx_mul (z w : GaussInt) : cx (z * w) = cx z * cx w := by
  simp only [cx]; m2_unfold; gi_unfold; refine ⟨?_, ?_, ?_, ?_⟩ <;> zring

theorem cx_add (z w : GaussInt) : cx (z + w) = cx z + cx w := by
  simp only [cx]; m2_unfold; gi_unfold; refine ⟨?_, ?_, ?_, ?_⟩ <;> zring

def transposeZ (M : M2 Int) : M2 Int := ⟨M.a, M.c, M.b, M.d⟩

/-- The embedding is injective, sends `1` to `I` and `i` to `J`, and conjugation to transpose. -/
theorem cx_embedding (z w : GaussInt) :
    (cx z = cx w → z = w) ∧ cx gone = idZ ∧ cx gI = Jz ∧ cx z.conj = transposeZ (cx z) := by
  refine ⟨fun h => ?_, by decide, by decide, ?_⟩
  · simp only [cx, M2.ext_iff'] at h
    exact gi_ext h.1 h.2.2.1
  · simp only [cx, transposeZ, GaussInt.conj, Int.neg_neg]

private theorem phi_zero (φ : GaussInt → GaussInt) (hadd : ∀ z w, φ (z + w) = φ z + φ w) :
    φ gzero = gzero := by
  have h := hadd gzero gzero
  have e : gzero + gzero = gzero := by decide
  rw [e] at h
  generalize φ gzero = z at h ⊢
  obtain ⟨u, v⟩ := z
  simp only [gzero] at h ⊢
  gi_unfold; exact ⟨by omega, by omega⟩

private theorem phi_nat (φ : GaussInt → GaussInt) (hadd : ∀ z w, φ (z + w) = φ z + φ w)
    (hone : φ gone = gone) (k : Nat) : φ ⟨k, 0⟩ = ⟨k, 0⟩ := by
  induction k with
  | zero => exact phi_zero φ hadd
  | succ k ih =>
    have e : (⟨((k + 1 : Nat) : Int), 0⟩ : GaussInt) = ⟨(k : Int), 0⟩ + gone := by
      simp only [gone]; gi_unfold; exact ⟨by omega, by omega⟩
    rw [e, hadd, ih, hone]

private theorem phi_int (φ : GaussInt → GaussInt) (hadd : ∀ z w, φ (z + w) = φ z + φ w)
    (hone : φ gone = gone) (n : Int) : φ ⟨n, 0⟩ = ⟨n, 0⟩ := by
  cases n with
  | ofNat k => exact phi_nat φ hadd hone k
  | negSucc k =>
    have h := hadd ⟨Int.negSucc k, 0⟩ ⟨((k + 1 : Nat) : Int), 0⟩
    have e : (⟨Int.negSucc k, 0⟩ : GaussInt) + ⟨((k + 1 : Nat) : Int), 0⟩ = gzero := by
      gi_unfold; simp only [gzero]; exact ⟨by omega, by omega⟩
    rw [e, phi_zero φ hadd, phi_nat φ hadd hone] at h
    generalize φ ⟨Int.negSucc k, 0⟩ = z at h ⊢
    obtain ⟨u, v⟩ := z
    simp only [gzero] at h ⊢
    gi_unfold; exact ⟨by omega, by omega⟩

/-- Among unital ring endomorphisms of `Z[i]` (additive, multiplicative, `1 ↦ 1`) there are
exactly two: the identity and complex conjugation (both occur, `conj_ring_endo`). -/
theorem gaussian_ring_endo (φ : GaussInt → GaussInt) (hadd : ∀ z w, φ (z + w) = φ z + φ w)
    (hmul : ∀ z w, φ (z * w) = φ z * φ w) (hone : φ gone = gone) :
    (∀ z, φ z = z) ∨ (∀ z, φ z = z.conj) := by
  have hi : φ gI * φ gI = ⟨-(1 * 1), 0⟩ := by
    rw [← hmul]
    have e : gI * gI = ⟨-1, 0⟩ := by decide
    rw [e]; exact phi_int φ hadd hone (-1)
  have decomp : ∀ z : GaussInt, z = ⟨z.re, 0⟩ + ⟨z.im, 0⟩ * gI := by
    intro z; obtain ⟨a, b⟩ := z; simp only [gI]; gi_unfold; exact ⟨by omega, by omega⟩
  have img : ∀ z : GaussInt, φ z = ⟨z.re, 0⟩ + ⟨z.im, 0⟩ * φ gI := by
    intro z
    conv => lhs; rw [decomp z]
    rw [hadd, hmul, phi_int φ hadd hone, phi_int φ hadd hone]
  rcases gi_sq_eq_neg_int_sq hi with e | e
  · refine Or.inl fun z => ?_
    rw [img z, e]; obtain ⟨a, b⟩ := z; gi_unfold; exact ⟨by omega, by omega⟩
  · refine Or.inr fun z => ?_
    rw [img z, e]; obtain ⟨a, b⟩ := z; gi_unfold; exact ⟨by omega, by omega⟩

/-- Conjugation is a ring endomorphism, so the dichotomy is sharp. -/
theorem conj_ring_endo (z w : GaussInt) :
    (z + w).conj = z.conj + w.conj ∧ (z * w).conj = z.conj * w.conj ∧ gone.conj = gone := by
  refine ⟨?_, ?_, by decide⟩ <;> gi_unfold <;> exact ⟨by zring, by zring⟩

/-! ## Realification and its complex structure

Supporting positive facts at `d = 2` (and `4x4` real blocks), not a drop-one witness. -/

/-- A rational `2x2` matrix with `M^2 = -I` that commutes with `J` is `J` or `-J`
(cleared: integral `M`, `n ≠ 0`, `M^2 = -n^2 I`, `M = ±n J`). -/
theorem realification_centralizer (M : M2 Int) (n : Int) (hn : n ≠ 0)
    (hsq : M * M = ⟨-(n * n), 0, 0, -(n * n)⟩) (hJ : M * Jz = Jz * M) :
    M = ⟨0, -n, n, 0⟩ ∨ M = ⟨0, n, -n, 0⟩ := by
  obtain ⟨a, b, c, d⟩ := M
  simp only [Jz, m2mul_def, M2.ext_iff'] at hsq hJ
  obtain ⟨j1, j2, j3, j4⟩ := hJ
  have hd : d = a := by zring
  have hc : c = -b := by zring
  subst hd; subst hc
  obtain ⟨s1, s2, -, -⟩ := hsq
  have hab : d * b = 0 := by zring
  rcases Int.mul_eq_zero.mp hab with e | e
  · subst e
    rcases int_sq_eq_sq (show b * b = n * n by zring) with f | f
    · subst f; exact Or.inr (M2.ext_iff'.mpr ⟨rfl, rfl, rfl, rfl⟩)
    · subst f; exact Or.inl (M2.ext_iff'.mpr ⟨rfl, rfl, Int.neg_neg _, rfl⟩)
  · subst e
    have hn2 := int_sq_nonneg n
    have hd2 := int_sq_nonneg d
    exact absurd (int_sq_eq_zero (by zring)) hn

/-- The commutation hypothesis is needed: `[[1, -2], [1, -1]]` squares to `-I` and does not
commute with `J`. -/
theorem noncommuting_root_of_minus_one :
    (⟨1, -2, 1, -1⟩ : M2 Int) * ⟨1, -2, 1, -1⟩ = ⟨-1, 0, 0, -1⟩ ∧
    (⟨1, -2, 1, -1⟩ : M2 Int) * Jz ≠ Jz * ⟨1, -2, 1, -1⟩ := by decide

/-- A real `2x2` matrix commutes with `J` exactly when it is `cx z` for a Gaussian integer. -/
theorem commutes_J_iff_cx (M : M2 Int) : M * Jz = Jz * M ↔ ∃ z : GaussInt, M = cx z := by
  constructor
  · intro h
    obtain ⟨a, b, c, d⟩ := M
    simp only [Jz, m2mul_def, M2.ext_iff'] at h
    refine ⟨⟨a, c⟩, ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact M2.ext_iff'.mpr ⟨rfl, show b = -c by zring, rfl, show d = a by zring⟩
  · rintro ⟨⟨x, y⟩, rfl⟩
    simp only [cx, Jz]; m2_unfold; refine ⟨?_, ?_, ?_, ?_⟩ <;> zring

/-- Block realification `R(A) = [[P, -Q], [Q, P]]` of `A = P + i Q`, written blockwise:
each Gaussian entry becomes its `2x2` real block `cx`. -/
def realify (A : M2 GaussInt) : M2 (M2 Int) := ⟨cx A.a, cx A.b, cx A.c, cx A.d⟩
def blockTranspose (M : M2 (M2 Int)) : M2 (M2 Int) :=
  ⟨transposeZ M.a, transposeZ M.c, transposeZ M.b, transposeZ M.d⟩
def blockJ : M2 (M2 Int) := ⟨Jz, zeroZ, zeroZ, Jz⟩
def trace4 (M : M2 (M2 Int)) : Int := M.a.a + M.a.d + M.d.a + M.d.d

/-- Realification is multiplicative, sends conjugate transpose to transpose, intertwines
multiplication by `i` with `J ⊕ J`, and has trace `2 Re tr A`. -/
theorem realify_laws (A B : M2 GaussInt) :
    realify (A * B) = realify A * realify B ∧
    realify A.adj = blockTranspose (realify A) ∧
    realify (M2.smul gI A) = blockJ * realify A ∧
    trace4 (realify A) = 2 * (A.a.re + A.d.re) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [realify, m2mul_def, cx_add, cx_mul]
  · simp only [realify, blockTranspose, M2.adj, (cx_embedding _ gzero).2.2.2]
  · simp only [realify, blockJ, M2.smul, cx_mul, (cx_embedding gzero gzero).2.2.1]
    simp only [zeroZ, cx, m2mul_def, m2add_def, M2.ext_iff']
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> zring
  · simp only [trace4, realify, cx]; omega

/-- A real `4x4` matrix in `2x2` block form is a realification exactly when it commutes with
`J ⊕ J`. -/
theorem realify_image (M : M2 (M2 Int)) :
    M * blockJ = blockJ * M ↔ ∃ A : M2 GaussInt, M = realify A := by
  have mz : ∀ X : M2 Int, X * zeroZ = zeroZ := fun X => by
    simp only [zeroZ, m2mul_def, M2.ext_iff']; exact ⟨by lin, by lin, by lin, by lin⟩
  have zm : ∀ X : M2 Int, zeroZ * X = zeroZ := fun X => by
    simp only [zeroZ, m2mul_def, M2.ext_iff']; exact ⟨by lin, by lin, by lin, by lin⟩
  have az : ∀ X : M2 Int, X + zeroZ = X := fun X => by
    simp only [zeroZ, m2add_def, M2.ext_iff']; exact ⟨by lin, by lin, by lin, by lin⟩
  have za : ∀ X : M2 Int, zeroZ + X = X := fun X => by
    simp only [zeroZ, m2add_def, M2.ext_iff']; exact ⟨by lin, by lin, by lin, by lin⟩
  constructor
  · intro h
    obtain ⟨Ma, Mb, Mc, Md⟩ := M
    have h1 : Ma * Jz + Mb * zeroZ = Jz * Ma + zeroZ * Mc := congrArg M2.a h
    have h2 : Ma * zeroZ + Mb * Jz = Jz * Mb + zeroZ * Md := congrArg M2.b h
    have h3 : Mc * Jz + Md * zeroZ = zeroZ * Ma + Jz * Mc := congrArg M2.c h
    have h4 : Mc * zeroZ + Md * Jz = zeroZ * Mb + Jz * Md := congrArg M2.d h
    simp only [mz, zm, az, za] at h1 h2 h3 h4
    obtain ⟨z1, e1⟩ := (commutes_J_iff_cx _).mp h1
    obtain ⟨z2, e2⟩ := (commutes_J_iff_cx _).mp h2
    obtain ⟨z3, e3⟩ := (commutes_J_iff_cx _).mp h3
    obtain ⟨z4, e4⟩ := (commutes_J_iff_cx _).mp h4
    exact ⟨⟨z1, z2, z3, z4⟩, M2.ext_iff'.mpr ⟨e1, e2, e3, e4⟩⟩
  · rintro ⟨A, rfl⟩
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := A
    simp only [realify, blockJ, cx, Jz, zeroZ]
    m2_unfold
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> lin

end WitnessedDifference.DropOneImports
