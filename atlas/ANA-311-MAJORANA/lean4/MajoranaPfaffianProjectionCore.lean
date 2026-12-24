/-!
# Majorana Pfaffian / projection finite core (Slice C, staged)

Core-only Lean 4 (no Mathlib, no `sorry`/`axiom`/`admit`). Exact carriers:
Gaussian rationals as pairs of `Rat` (concrete matrices use cleared
denominators, i.e. Gaussian-integer entries embedded in `Rat`), and `Int`
for polynomial identities (Pfaffian/determinant/congruence), which therefore
hold over `ℚ` by the same polynomial identity.

Owners already in the destination (not duplicated here):
`MajoranaCliffordParity.lean` owns the abstract CAR family, `gamma_star`,
`gamma_ac`, parity products; `FermionicCovarianceCore.lean` owns the
Jordan-Wigner lists for 1-3 modes, vacuum covariance and 2x2 admissibility.
This module is the residue: Pfaffian congruence, projection distinctions,
orientation/gauge signs, covariance purity family, Kitaev boundary terms.

Fences: general-`n` Pfaffian congruence is NOT proved here; it is proved for
2x2 and 4x4 over `Int` (all entries universally quantified) and checked
exactly in Python for n <= 6. No experimental claim is made anywhere.
-/
set_option linter.unusedSimpArgs false

namespace MajoranaPfaffianProjectionCore

/-! ## Gaussian rationals as pairs -/

structure GQ where
  re : Rat
  im : Rat
deriving DecidableEq, Repr

namespace GQ
def ofIntPair (a b : Int) : GQ := ⟨(a : Rat), (b : Rat)⟩
def add (x y : GQ) : GQ := ⟨x.re + y.re, x.im + y.im⟩
def sub (x y : GQ) : GQ := ⟨x.re - y.re, x.im - y.im⟩
def mul (x y : GQ) : GQ := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def neg (x : GQ) : GQ := ⟨-x.re, -x.im⟩
def conj (x : GQ) : GQ := ⟨x.re, -x.im⟩
def iUnit : GQ := ofIntPair 0 1
theorem conj_conj (x : GQ) : conj (conj x) = x := by
  cases x; simp [conj]
theorem i_sq : mul iUnit iUnit = ofIntPair (-1) 0 := by
  simp only [mul, iUnit, ofIntPair, Rat.sub_eq_add_neg, ← Rat.intCast_neg,
    ← Rat.intCast_add, ← Rat.intCast_mul, GQ.mk.injEq]
  exact ⟨congrArg _ (by decide), congrArg _ (by decide)⟩
end GQ

def g (a b : Int) : GQ := GQ.ofIntPair a b

/-! ## 2x2 Gaussian-rational matrices: one mode -/

structure Mat2 where
  a : GQ
  b : GQ
  c : GQ
  d : GQ
deriving DecidableEq, Repr

namespace Mat2
def mul (x y : Mat2) : Mat2 :=
  ⟨GQ.add (GQ.mul x.a y.a) (GQ.mul x.b y.c), GQ.add (GQ.mul x.a y.b) (GQ.mul x.b y.d),
   GQ.add (GQ.mul x.c y.a) (GQ.mul x.d y.c), GQ.add (GQ.mul x.c y.b) (GQ.mul x.d y.d)⟩
def add (x y : Mat2) : Mat2 :=
  ⟨GQ.add x.a y.a, GQ.add x.b y.b, GQ.add x.c y.c, GQ.add x.d y.d⟩
def sub (x y : Mat2) : Mat2 :=
  ⟨GQ.sub x.a y.a, GQ.sub x.b y.b, GQ.sub x.c y.c, GQ.sub x.d y.d⟩
def adj (x : Mat2) : Mat2 := ⟨GQ.conj x.a, GQ.conj x.c, GQ.conj x.b, GQ.conj x.d⟩
def smul (s : GQ) (x : Mat2) : Mat2 :=
  ⟨GQ.mul s x.a, GQ.mul s x.b, GQ.mul s x.c, GQ.mul s x.d⟩
end Mat2

def eye2 : Mat2 := ⟨g 1 0, g 0 0, g 0 0, g 1 0⟩
def zero2 : Mat2 := ⟨g 0 0, g 0 0, g 0 0, g 0 0⟩
/-- Annihilation operator `c = [[0,1],[0,0]]`. -/
def cOp : Mat2 := ⟨g 0 0, g 1 0, g 0 0, g 0 0⟩
def cDag : Mat2 := ⟨g 0 0, g 0 0, g 1 0, g 0 0⟩
/-- `gamma_1 = c + c†` (Pauli X). -/
def gamma1 : Mat2 := ⟨g 0 0, g 1 0, g 1 0, g 0 0⟩
/-- `gamma_2 = -i(c - c†)` (Pauli Y). -/
def gamma2 : Mat2 := ⟨g 0 0, g 0 (-1), g 0 1, g 0 0⟩
/-- Fermion parity `P = 1 - 2c†c = diag(1,-1)`. -/
def parityOp : Mat2 := ⟨g 1 0, g 0 0, g 0 0, g (-1) 0⟩
/-- The actual even-parity projector `Π₊ = diag(1,0) = (I+P)/2`. Entries
are Gaussian rationals, so no clearing is needed and idempotence is
stated for `Π₊` itself, not for a scalar multiple. -/
def projPlus : Mat2 := ⟨g 1 0, g 0 0, g 0 0, g 0 0⟩
/-- Twice the projector, `2Π₊ = I + P`, retained only as the cleared
identity; `projPlus2` is NOT idempotent and must not be cited as the
projector in compression statements. -/
def projPlus2 : Mat2 := ⟨g 2 0, g 0 0, g 0 0, g 0 0⟩
/-- Twice the quadratic Hamiltonian `(i/2)γ₁γ₂`, cleared: `iγ₁γ₂ = diag(-1,1)`. -/
def quadH2 : Mat2 := ⟨g (-1) 0, g 0 0, g 0 0, g 1 0⟩

/-- Cleared-denominator concrete proof: unfold, push `Int` casts outward,
then decide the resulting integer identities componentwise. -/
macro "gq_decide" : tactic => `(tactic| (simp only [Mat2.mul, Mat2.add, Mat2.sub, Mat2.adj, Mat2.smul, gamma1, gamma2, cOp, cDag, parityOp, projPlus, projPlus2, quadH2, eye2, zero2, GQ.add, GQ.sub, GQ.mul, GQ.neg, GQ.conj, GQ.iUnit, g, GQ.ofIntPair, Rat.sub_eq_add_neg, ← Rat.intCast_neg, ← Rat.intCast_add, ← Rat.intCast_mul, Mat2.mk.injEq, GQ.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | exact congrArg (fun n : Int => (n : Rat)) (by decide) | (refine ⟨?_, ?_⟩ <;> first | trivial | exact congrArg (fun n : Int => (n : Rat)) (by decide))))

theorem gamma1_eq_c_add_cDag : gamma1 = Mat2.add cOp cDag := by gq_decide
theorem gamma2_eq_neg_i_c_sub_cDag :
    gamma2 = Mat2.smul (g 0 (-1)) (Mat2.sub cOp cDag) := by gq_decide
theorem cDag_eq_adj_c : cDag = Mat2.adj cOp := by
  simp only [Mat2.adj, cDag, cOp, GQ.conj, g, GQ.ofIntPair, ← Rat.intCast_neg]
  decide
theorem gamma1_self_adjoint : Mat2.adj gamma1 = gamma1 := by gq_decide
theorem gamma2_self_adjoint : Mat2.adj gamma2 = gamma2 := by gq_decide
theorem gamma1_sq : Mat2.mul gamma1 gamma1 = eye2 := by gq_decide
theorem gamma2_sq : Mat2.mul gamma2 gamma2 = eye2 := by gq_decide
/-- `{γ₁,γ₂} = 0`; with the two squares this is `{γ_a,γ_b} = 2δ_ab` for one
mode. The abstract all-mode statement is owned by
`MajoranaCliffordParity.gamma_ac`. -/
theorem gamma_anticomm :
    Mat2.add (Mat2.mul gamma1 gamma2) (Mat2.mul gamma2 gamma1) = zero2 := by gq_decide
/-- Recovery, cleared: `γ₁ + iγ₂ = 2c`. -/
theorem recover_c_cleared :
    Mat2.add gamma1 (Mat2.smul GQ.iUnit gamma2) = Mat2.smul (g 2 0) cOp := by gq_decide
theorem parity_eq_neg_i_gamma_prod :
    parityOp = Mat2.smul (g 0 (-1)) (Mat2.mul gamma1 gamma2) := by gq_decide
theorem parity_sq : Mat2.mul parityOp parityOp = eye2 := by gq_decide
/-- Odd operators anticommute with parity; even (quadratic) ones commute.
Hence a quadratic Hamiltonian preserves parity sectors and an odd term
flips them: commutation with dynamics is parity-evenness, not smallness. -/
theorem parity_gamma1_anticomm :
    Mat2.add (Mat2.mul parityOp gamma1) (Mat2.mul gamma1 parityOp) = zero2 := by gq_decide
theorem quadH2_eq_i_gamma_prod :
    quadH2 = Mat2.smul GQ.iUnit (Mat2.mul gamma1 gamma2) := by gq_decide
theorem quadH2_commutes_parity :
    Mat2.mul quadH2 parityOp = Mat2.mul parityOp quadH2 := by gq_decide
theorem projPlus2_eq_eye_add_parity : projPlus2 = Mat2.add eye2 parityOp := by gq_decide
/-- `Π₊ = diag(1,0)` is a projector: idempotent and self-adjoint, and
`2Π₊ = I + P` at cleared scale. -/
theorem projPlus_idempotent : Mat2.mul projPlus projPlus = projPlus := by gq_decide
theorem projPlus_self_adjoint : Mat2.adj projPlus = projPlus := by gq_decide
theorem two_projPlus_eq_eye_add_parity :
    Mat2.smul (g 2 0) projPlus = Mat2.add eye2 parityOp := by gq_decide
theorem projPlus2_not_idempotent : Mat2.mul projPlus2 projPlus2 ≠ projPlus2 := by
  intro h
  have ha := congrArg (fun m : Mat2 => m.a.re) h
  simp only [Mat2.mul, projPlus2, GQ.add, GQ.mul, g, GQ.ofIntPair,
    Rat.sub_eq_add_neg, ← Rat.intCast_neg, ← Rat.intCast_add, ← Rat.intCast_mul] at ha
  rw [Rat.intCast_inj] at ha
  exact (by decide : ¬ ((2 * 2 + -(0 * 0) + (0 * 0 + -(0 * 0))) = 2)) ha

/-! ### Projection distinctions, smallest counterexamples (one mode)

Compression by the actual projector `Π₊ = diag(1,0)` is not restriction
to a subalgebra and is not multiplicative: the odd operator compresses
to zero while its square compresses to `Π₊` itself. A subalgebra
restriction would preserve products by definition. The cleared
`projPlus2 = 2Π₊` versions are corollaries at scale 2/4 and are named
as such; they are not the compression statement. -/

theorem compression_odd_vanishes :
    Mat2.mul (Mat2.mul projPlus gamma1) projPlus = zero2 := by gq_decide
theorem compression_square_survives :
    Mat2.mul (Mat2.mul projPlus (Mat2.mul gamma1 gamma1)) projPlus = projPlus := by
  gq_decide
theorem compression_not_multiplicative :
    Mat2.mul (Mat2.mul (Mat2.mul projPlus gamma1) projPlus)
             (Mat2.mul (Mat2.mul projPlus gamma1) projPlus) ≠
    Mat2.mul (Mat2.mul projPlus (Mat2.mul gamma1 gamma1)) projPlus := by
  rw [compression_odd_vanishes, compression_square_survives]
  intro h
  have ha := congrArg (fun m : Mat2 => m.a.re) h
  simp only [Mat2.mul, zero2, projPlus, GQ.add, GQ.mul, g, GQ.ofIntPair,
    Rat.sub_eq_add_neg, ← Rat.intCast_neg, ← Rat.intCast_add, ← Rat.intCast_mul] at ha
  rw [Rat.intCast_inj] at ha
  exact (by decide : ¬ ((0 * 0 + -(0 * 0) + (0 * 0 + -(0 * 0))) = 1)) ha
/-- Cleared-scale corollary only: `(2Π₊)γ₁(2Π₊) = 0`. -/
theorem compression_odd_vanishes_cleared :
    Mat2.mul (Mat2.mul projPlus2 gamma1) projPlus2 = zero2 := by gq_decide
/-- Cleared-scale corollary only: `(2Π₊)γ₁²(2Π₊) = diag(4,0) = 4Π₊`. -/
theorem compression_square_survives_cleared :
    Mat2.mul (Mat2.mul projPlus2 (Mat2.mul gamma1 gamma1)) projPlus2 =
      ⟨g 4 0, g 0 0, g 0 0, g 0 0⟩ := by gq_decide

/-! ## Integer matrices: parity-preserving criterion, covariance family -/

structure Mat2I where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, Repr

namespace Mat2I
def mul (x y : Mat2I) : Mat2I :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
   x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩
end Mat2I

def parityI : Mat2I := ⟨1, 0, 0, -1⟩

/-- Parity-preserving criterion (one mode, exact): an operator commutes with
parity iff it is block-diagonal in the parity basis. In particular a
projection preserves both parity sectors iff it commutes with `P`; a
projection onto one sector commutes, a rank-one projection onto
`(|0⟩+|1⟩)/√2` does not (its off-diagonal entries are nonzero). -/
theorem commutes_parity_iff (m : Mat2I) :
    Mat2I.mul m parityI = Mat2I.mul parityI m ↔ m.b = 0 ∧ m.c = 0 := by
  constructor
  · intro h
    have hb := congrArg Mat2I.b h
    have hc := congrArg Mat2I.c h
    simp only [Mat2I.mul, parityI] at hb hc
    constructor <;> omega
  · intro h
    cases m with
    | mk a b c d =>
      simp only at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Mat2I.mul, parityI, Mat2I.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Real antisymmetric covariance family `Γ(a) = [[0,a],[-a,0]]`. -/
def covGamma (a : Int) : Mat2I := ⟨0, a, -a, 0⟩

/-- `Γ(a)² = -a²I`: purity `Γ² = -I` holds at `a = ±1`, fails at `a = 0`
(mixed) and at `a = 2` (inadmissible scale). Admissibility `|a| ≤ 1` over
`ℚ` is the interval between these; the general PSD criterion is owned by
`FermionicCovarianceCore` for 2x2 and is not reproved here. -/
theorem covGamma_sq (a : Int) :
    Mat2I.mul (covGamma a) (covGamma a) = ⟨-(a * a), 0, 0, -(a * a)⟩ := by
  simp only [Mat2I.mul, covGamma, Mat2I.mk.injEq, Int.mul_neg, Int.neg_mul, Int.neg_neg]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
theorem covGamma_pure_pos : Mat2I.mul (covGamma 1) (covGamma 1) = ⟨-1, 0, 0, -1⟩ := by decide
theorem covGamma_pure_neg : Mat2I.mul (covGamma (-1)) (covGamma (-1)) = ⟨-1, 0, 0, -1⟩ := by decide
theorem covGamma_zero_not_pure : Mat2I.mul (covGamma 0) (covGamma 0) ≠ ⟨-1, 0, 0, -1⟩ := by decide
theorem covGamma_two_not_pure : Mat2I.mul (covGamma 2) (covGamma 2) ≠ ⟨-1, 0, 0, -1⟩ := by decide

/-! ## Pfaffian and determinant over `Int` (polynomial identities, hence `ℚ`) -/

/-- Pfaffian of `[[0,a],[-a,0]]`. -/
def pf2 (a : Int) : Int := a
def det2 (a b c d : Int) : Int := a * d - b * c

theorem det2_antisym_eq_pf2_sq (a : Int) :
    det2 0 a (-a) 0 = pf2 a * pf2 a := by
  simp only [det2, pf2, Int.sub_eq_add_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  omega

/-- 2x2 Pfaffian congruence, all entries universally quantified:
the `(0,1)` entry of `B A Bᵀ` for antisymmetric `A` is `det(B) · Pf(A)`.
Orientation reversal (`det B = -1`) flips the Pfaffian sign; `Pf² = det`
and `|Pf|` do not see it. The sign of `Pf` alone is ordering/orientation
gauge; a relative sign of two Pfaffians in one fixed ordering is not. -/
theorem pf2_congruence (b00 b01 b10 b11 a : Int) :
    pf2 (a * (b00 * b11 - b01 * b10)) = det2 b00 b01 b10 b11 * pf2 a := by
  simp only [pf2, det2, Int.sub_eq_add_neg, Int.add_mul, Int.mul_add,
    Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_add]
  simp only [Int.mul_comm, Int.mul_left_comm] <;> omega

/-- Reflection flips the Pfaffian sign (corollary of congruence). -/
theorem pf2_reflection_flips (a : Int) :
    pf2 (a * (1 * (-1) - 0 * 0)) = -pf2 a := by
  have h := pf2_congruence 1 0 0 (-1) a
  simp [det2, pf2] at h ⊢

/-- Scaled rational rotation `5·R`, `R = [[3/5,-4/5],[4/5,3/5]]` orthogonal
with `det R = 1`: cleared determinant is `25 = 5²`, so congruence scales
`Pf` by `25` at cleared scale and by `1` at unit scale. Orthogonal
transforms therefore preserve `Pf` up to `det = ±1`. -/
theorem scaled_rotation_det : det2 3 (-4) 4 3 = 25 := by decide
theorem scaled_rotation_rows : 3 * 3 + (-4) * (-4) = 25 ∧ 3 * 4 + (-4) * 3 = 0 := by decide

/-- Pfaffian of a 4x4 real antisymmetric matrix, entries `a01 a02 a03 a12 a13 a23`. -/
def pf4 (a01 a02 a03 a12 a13 a23 : Int) : Int := a01 * a23 - a02 * a13 + a03 * a12

/-- Determinant of the same antisymmetric matrix, as the signed permutation
sum with zero-diagonal terms dropped and signs evaluated (9 terms). The
Python checker verifies this against the generic permutation determinant. -/
def det4antisym (a01 a02 a03 a12 a13 a23 : Int) : Int :=
  a01 * a01 * a23 * a23 + a01 * a12 * a23 * a03 + (-(a01 * a13 * a02 * a23))
  + (-(a02 * a01 * a23 * a13)) + a02 * a13 * a02 * a13 + (-(a02 * a13 * a12 * a03))
  + a03 * a01 * a12 * a23 + (-(a03 * a12 * a02 * a13)) + a03 * a12 * a12 * a03

theorem det4_antisym_eq_pf4_sq (a01 a02 a03 a12 a13 a23 : Int) :
    det4antisym a01 a02 a03 a12 a13 a23 =
      pf4 a01 a02 a03 a12 a13 a23 * pf4 a01 a02 a03 a12 a13 a23 := by
  simp only [det4antisym, pf4, Int.sub_eq_add_neg, Int.add_mul, Int.mul_add,
    Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_add]
  ac_rfl

/-- Ordering gauge: swapping the first two Majorana labels flips `Pf`.
The swapped entry list is `(-a01, a12, a13, a02, a03, a23)`. -/
theorem pf4_swap_first_two_flips (a01 a02 a03 a12 a13 a23 : Int) :
    pf4 (-a01) a12 a13 a02 a03 a23 = -pf4 a01 a02 a03 a12 a13 a23 := by
  simp only [pf4, Int.sub_eq_add_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_add]
  simp only [Int.mul_comm, Int.mul_left_comm] <;> omega

/-- Orientation vs invariant, exact scope. Under a label swap (odd
permutation) `Pf` flips sign, so `Pf` itself is ordering-dependent;
`Pf^2` is invariant. Under general congruence `Pf` scales by `det B`
(`pf4_congruence`), so `|Pf|` is invariant only when `|det B| = 1`
(e.g. orthogonal `B`), not in general: `B = 2I` scales `Pf` by `16`
at 4x4. A relative sign is invariant only as a product/ratio under the
SAME transform applied to both, and only has sign content when both
Pfaffians are nonzero. -/
theorem pf4_swap_sq_invariant (a01 a02 a03 a12 a13 a23 : Int) :
    pf4 (-a01) a12 a13 a02 a03 a23 * pf4 (-a01) a12 a13 a02 a03 a23 =
      pf4 a01 a02 a03 a12 a13 a23 * pf4 a01 a02 a03 a12 a13 a23 := by
  rw [pf4_swap_first_two_flips]
  simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
theorem pf4_relative_product_swap_invariant
    (a01 a02 a03 a12 a13 a23 c01 c02 c03 c12 c13 c23 : Int) :
    pf4 (-a01) a12 a13 a02 a03 a23 * pf4 (-c01) c12 c13 c02 c03 c23 =
      pf4 a01 a02 a03 a12 a13 a23 * pf4 c01 c02 c03 c12 c13 c23 := by
  rw [pf4_swap_first_two_flips, pf4_swap_first_two_flips]
  simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
/-- Scaling counterexample to `|Pf|` invariance under general
congruence: `B = 2I` has `det B = 16`, so `Pf(BABᵀ) = 16 Pf(A)`. -/
theorem pf4_scaling_not_invariant (a01 a02 a03 a12 a13 a23 : Int) :
    pf4 (4 * a01) (4 * a02) (4 * a03) (4 * a12) (4 * a13) (4 * a23) =
      16 * pf4 a01 a02 a03 a12 a13 a23 := by
  unfold pf4
  grind

/-- Determinant of a general 4x4 integer matrix (signed permutation sum). -/
def det4 (b00 b01 b02 b03 b10 b11 b12 b13 b20 b21 b22 b23 b30 b31 b32 b33 : Int) : Int :=
  b00*b11*b22*b33 + -(b00*b11*b23*b32) + -(b00*b12*b21*b33) + b00*b12*b23*b31 + b00*b13*b21*b32 + -(b00*b13*b22*b31) + -(b01*b10*b22*b33) + b01*b10*b23*b32 + b01*b12*b20*b33 + -(b01*b12*b23*b30) + -(b01*b13*b20*b32) + b01*b13*b22*b30 + b02*b10*b21*b33 + -(b02*b10*b23*b31) + -(b02*b11*b20*b33) + b02*b11*b23*b30 + b02*b13*b20*b31 + -(b02*b13*b21*b30) + -(b03*b10*b21*b32) + b03*b10*b22*b31 + b03*b11*b20*b32 + -(b03*b11*b22*b30) + -(b03*b12*b20*b31) + b03*b12*b21*b30

/-- 4x4 Pfaffian congruence, all 22 entries universally quantified over `Int`:
`Pf(B A Bᵀ) = det(B) Pf(A)`, where the six arguments on the left are the
upper-triangular entries of `B A Bᵀ` for antisymmetric `A`, each written as
`Σ_{k<l} a_kl (b_ik b_jl - b_il b_jk)`. This is a polynomial identity, so it
holds over `ℚ` and `ℝ` with the same formula. General `n` is checked
exactly in Python for `n ≤ 6` and is not claimed as a Lean theorem here. -/
theorem pf4_congruence (b00 b01 b02 b03 b10 b11 b12 b13 b20 b21 b22 b23 b30 b31 b32 b33 a01 a02 a03 a12 a13 a23 : Int) :
    pf4 (a01*(b00*b11 - b01*b10) + a02*(b00*b12 - b02*b10) + a03*(b00*b13 - b03*b10) + a12*(b01*b12 - b02*b11) + a13*(b01*b13 - b03*b11) + a23*(b02*b13 - b03*b12))
      (a01*(b00*b21 - b01*b20) + a02*(b00*b22 - b02*b20) + a03*(b00*b23 - b03*b20) + a12*(b01*b22 - b02*b21) + a13*(b01*b23 - b03*b21) + a23*(b02*b23 - b03*b22))
      (a01*(b00*b31 - b01*b30) + a02*(b00*b32 - b02*b30) + a03*(b00*b33 - b03*b30) + a12*(b01*b32 - b02*b31) + a13*(b01*b33 - b03*b31) + a23*(b02*b33 - b03*b32))
      (a01*(b10*b21 - b11*b20) + a02*(b10*b22 - b12*b20) + a03*(b10*b23 - b13*b20) + a12*(b11*b22 - b12*b21) + a13*(b11*b23 - b13*b21) + a23*(b12*b23 - b13*b22))
      (a01*(b10*b31 - b11*b30) + a02*(b10*b32 - b12*b30) + a03*(b10*b33 - b13*b30) + a12*(b11*b32 - b12*b31) + a13*(b11*b33 - b13*b31) + a23*(b12*b33 - b13*b32))
      (a01*(b20*b31 - b21*b30) + a02*(b20*b32 - b22*b30) + a03*(b20*b33 - b23*b30) + a12*(b21*b32 - b22*b31) + a13*(b21*b33 - b23*b31) + a23*(b22*b33 - b23*b32))
      = det4 b00 b01 b02 b03 b10 b11 b12 b13 b20 b21 b22 b23 b30 b31 b32 b33 * pf4 a01 a02 a03 a12 a13 a23 := by
  simp only [pf4, det4, Int.sub_eq_add_neg, Int.add_mul, Int.mul_add,
    Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_add]
  simp only [Int.mul_comm, Int.mul_left_comm]
  omega

/-! ## Two modes: partial trace vs parity sector vs energy sector

Diagonal integer matrices at cleared scale (entries are `2×` probabilities
where a state is intended). These three operations are different maps with
different outputs on the same input; none is a synonym for another. -/

structure Mat4I where
  m00 : Int
  m01 : Int
  m02 : Int
  m03 : Int
  m10 : Int
  m11 : Int
  m12 : Int
  m13 : Int
  m20 : Int
  m21 : Int
  m22 : Int
  m23 : Int
  m30 : Int
  m31 : Int
  m32 : Int
  m33 : Int
deriving DecidableEq, Repr

namespace Mat4I
def mul (x y : Mat4I) : Mat4I :=
  ⟨x.m00*y.m00 + x.m01*y.m10 + x.m02*y.m20 + x.m03*y.m30,
   x.m00*y.m01 + x.m01*y.m11 + x.m02*y.m21 + x.m03*y.m31,
   x.m00*y.m02 + x.m01*y.m12 + x.m02*y.m22 + x.m03*y.m32,
   x.m00*y.m03 + x.m01*y.m13 + x.m02*y.m23 + x.m03*y.m33,
   x.m10*y.m00 + x.m11*y.m10 + x.m12*y.m20 + x.m13*y.m30,
   x.m10*y.m01 + x.m11*y.m11 + x.m12*y.m21 + x.m13*y.m31,
   x.m10*y.m02 + x.m11*y.m12 + x.m12*y.m22 + x.m13*y.m32,
   x.m10*y.m03 + x.m11*y.m13 + x.m12*y.m23 + x.m13*y.m33,
   x.m20*y.m00 + x.m21*y.m10 + x.m22*y.m20 + x.m23*y.m30,
   x.m20*y.m01 + x.m21*y.m11 + x.m22*y.m21 + x.m23*y.m31,
   x.m20*y.m02 + x.m21*y.m12 + x.m22*y.m22 + x.m23*y.m32,
   x.m20*y.m03 + x.m21*y.m13 + x.m22*y.m23 + x.m23*y.m33,
   x.m30*y.m00 + x.m31*y.m10 + x.m32*y.m20 + x.m33*y.m30,
   x.m30*y.m01 + x.m31*y.m11 + x.m32*y.m21 + x.m33*y.m31,
   x.m30*y.m02 + x.m31*y.m12 + x.m32*y.m22 + x.m33*y.m32,
   x.m30*y.m03 + x.m31*y.m13 + x.m32*y.m23 + x.m33*y.m33⟩
/-- Partial trace over the second qubit (basis `00,01,10,11`), i.e. mode
removal at the state level. It is a channel, not a projection: its output
is a smaller matrix and it does not preserve purity in general. -/
def ptrace2 (x : Mat4I) : Mat2I :=
  ⟨x.m00 + x.m11, x.m02 + x.m13, x.m20 + x.m31, x.m22 + x.m33⟩
end Mat4I

def diag4 (a b c d : Int) : Mat4I :=
  ⟨a,0,0,0, 0,b,0,0, 0,0,c,0, 0,0,0,d⟩

/-- `2×` the even-parity correlated state `(|00⟩⟨00| + |11⟩⟨11|)/2`. -/
def parityState2 : Mat4I := diag4 1 0 0 1
/-- Even-parity sector projector (two modes). -/
def parityProj4 : Mat4I := diag4 1 0 0 1
/-- Ground-sector projector for `H = diag(1,0,0,1)`: the odd sector. -/
def groundProj4 : Mat4I := diag4 0 1 1 0
def energyH4 : Mat4I := diag4 1 0 0 1

/-- Mode removal destroys the parity correlation: the reduced state is
maximally mixed at cleared scale (`2× I/2 = I`), while the parity-sector
description keeps the correlated support. Partial trace ≠ parity sector. -/
theorem ptrace_parity_state : Mat4I.ptrace2 parityState2 = ⟨1, 0, 0, 1⟩ := by decide
theorem parity_proj_idempotent : Mat4I.mul parityProj4 parityProj4 = parityProj4 := by decide
theorem ground_proj_idempotent : Mat4I.mul groundProj4 groundProj4 = groundProj4 := by decide
/-- Energy sector ≠ parity sector: here the ground sector is exactly the odd
parity sector, orthogonal to the even one. Which sector is "low energy" is
Hamiltonian data, not parity data. -/
theorem ground_proj_ne_parity_proj : groundProj4 ≠ parityProj4 := by decide
theorem ground_proj_orthogonal_parity :
    Mat4I.mul groundProj4 parityProj4 = diag4 0 0 0 0 := by decide
theorem energyH_ground : Mat4I.mul energyH4 groundProj4 = diag4 0 0 0 0 := by decide

/-! ## Kitaev chain, two sites at the sweet spot (exact, finite)

Jordan-Wigner Majoranas `γ₁=X⊗I, γ₂=Y⊗I, γ₃=Z⊗X, γ₄=Z⊗Y`. The sweet-spot
bond Hamiltonian is proportional to `X⊗X = -iγ₂γ₃`; the boundary Majoranas
`γ₁, γ₄` commute with it exactly at this finite length. A boundary coupling
proportional to `Y⊗Y` (i.e. to `iγ₁γ₄`) anticommutes with `γ₁`, so the zero
mode is lifted by exactly that coupling in the effective two-mode block
(Python checker: eigenvalues `±ε`, Pfaffian of the coupling matrix `ε`).
No thermodynamic-limit or experimental claim is made. -/

structure Mat4GQ where
  m00 : GQ
  m01 : GQ
  m02 : GQ
  m03 : GQ
  m10 : GQ
  m11 : GQ
  m12 : GQ
  m13 : GQ
  m20 : GQ
  m21 : GQ
  m22 : GQ
  m23 : GQ
  m30 : GQ
  m31 : GQ
  m32 : GQ
  m33 : GQ
deriving DecidableEq, Repr

namespace Mat4GQ
def mul (x y : Mat4GQ) : Mat4GQ :=
  ⟨GQ.add (GQ.add (GQ.mul x.m00 y.m00) (GQ.mul x.m01 y.m10)) (GQ.add (GQ.mul x.m02 y.m20) (GQ.mul x.m03 y.m30)),
   GQ.add (GQ.add (GQ.mul x.m00 y.m01) (GQ.mul x.m01 y.m11)) (GQ.add (GQ.mul x.m02 y.m21) (GQ.mul x.m03 y.m31)),
   GQ.add (GQ.add (GQ.mul x.m00 y.m02) (GQ.mul x.m01 y.m12)) (GQ.add (GQ.mul x.m02 y.m22) (GQ.mul x.m03 y.m32)),
   GQ.add (GQ.add (GQ.mul x.m00 y.m03) (GQ.mul x.m01 y.m13)) (GQ.add (GQ.mul x.m02 y.m23) (GQ.mul x.m03 y.m33)),
   GQ.add (GQ.add (GQ.mul x.m10 y.m00) (GQ.mul x.m11 y.m10)) (GQ.add (GQ.mul x.m12 y.m20) (GQ.mul x.m13 y.m30)),
   GQ.add (GQ.add (GQ.mul x.m10 y.m01) (GQ.mul x.m11 y.m11)) (GQ.add (GQ.mul x.m12 y.m21) (GQ.mul x.m13 y.m31)),
   GQ.add (GQ.add (GQ.mul x.m10 y.m02) (GQ.mul x.m11 y.m12)) (GQ.add (GQ.mul x.m12 y.m22) (GQ.mul x.m13 y.m32)),
   GQ.add (GQ.add (GQ.mul x.m10 y.m03) (GQ.mul x.m11 y.m13)) (GQ.add (GQ.mul x.m12 y.m23) (GQ.mul x.m13 y.m33)),
   GQ.add (GQ.add (GQ.mul x.m20 y.m00) (GQ.mul x.m21 y.m10)) (GQ.add (GQ.mul x.m22 y.m20) (GQ.mul x.m23 y.m30)),
   GQ.add (GQ.add (GQ.mul x.m20 y.m01) (GQ.mul x.m21 y.m11)) (GQ.add (GQ.mul x.m22 y.m21) (GQ.mul x.m23 y.m31)),
   GQ.add (GQ.add (GQ.mul x.m20 y.m02) (GQ.mul x.m21 y.m12)) (GQ.add (GQ.mul x.m22 y.m22) (GQ.mul x.m23 y.m32)),
   GQ.add (GQ.add (GQ.mul x.m20 y.m03) (GQ.mul x.m21 y.m13)) (GQ.add (GQ.mul x.m22 y.m23) (GQ.mul x.m23 y.m33)),
   GQ.add (GQ.add (GQ.mul x.m30 y.m00) (GQ.mul x.m31 y.m10)) (GQ.add (GQ.mul x.m32 y.m20) (GQ.mul x.m33 y.m30)),
   GQ.add (GQ.add (GQ.mul x.m30 y.m01) (GQ.mul x.m31 y.m11)) (GQ.add (GQ.mul x.m32 y.m21) (GQ.mul x.m33 y.m31)),
   GQ.add (GQ.add (GQ.mul x.m30 y.m02) (GQ.mul x.m31 y.m12)) (GQ.add (GQ.mul x.m32 y.m22) (GQ.mul x.m33 y.m32)),
   GQ.add (GQ.add (GQ.mul x.m30 y.m03) (GQ.mul x.m31 y.m13)) (GQ.add (GQ.mul x.m32 y.m23) (GQ.mul x.m33 y.m33))⟩
def add (x y : Mat4GQ) : Mat4GQ :=
  ⟨GQ.add x.m00 y.m00, GQ.add x.m01 y.m01, GQ.add x.m02 y.m02, GQ.add x.m03 y.m03,
   GQ.add x.m10 y.m10, GQ.add x.m11 y.m11, GQ.add x.m12 y.m12, GQ.add x.m13 y.m13,
   GQ.add x.m20 y.m20, GQ.add x.m21 y.m21, GQ.add x.m22 y.m22, GQ.add x.m23 y.m23,
   GQ.add x.m30 y.m30, GQ.add x.m31 y.m31, GQ.add x.m32 y.m32, GQ.add x.m33 y.m33⟩
def sub (x y : Mat4GQ) : Mat4GQ :=
  ⟨GQ.sub x.m00 y.m00, GQ.sub x.m01 y.m01, GQ.sub x.m02 y.m02, GQ.sub x.m03 y.m03,
   GQ.sub x.m10 y.m10, GQ.sub x.m11 y.m11, GQ.sub x.m12 y.m12, GQ.sub x.m13 y.m13,
   GQ.sub x.m20 y.m20, GQ.sub x.m21 y.m21, GQ.sub x.m22 y.m22, GQ.sub x.m23 y.m23,
   GQ.sub x.m30 y.m30, GQ.sub x.m31 y.m31, GQ.sub x.m32 y.m32, GQ.sub x.m33 y.m33⟩
def smul (s : GQ) (x : Mat4GQ) : Mat4GQ :=
  ⟨GQ.mul s x.m00, GQ.mul s x.m01, GQ.mul s x.m02, GQ.mul s x.m03,
   GQ.mul s x.m10, GQ.mul s x.m11, GQ.mul s x.m12, GQ.mul s x.m13,
   GQ.mul s x.m20, GQ.mul s x.m21, GQ.mul s x.m22, GQ.mul s x.m23,
   GQ.mul s x.m30, GQ.mul s x.m31, GQ.mul s x.m32, GQ.mul s x.m33⟩
end Mat4GQ


def zero4GQ : Mat4GQ :=
  ⟨g 0 0,g 0 0,g 0 0,g 0 0, g 0 0,g 0 0,g 0 0,g 0 0,
   g 0 0,g 0 0,g 0 0,g 0 0, g 0 0,g 0 0,g 0 0,g 0 0⟩
def eye4GQ : Mat4GQ :=
  ⟨g 1 0,g 0 0,g 0 0,g 0 0, g 0 0,g 1 0,g 0 0,g 0 0,
   g 0 0,g 0 0,g 1 0,g 0 0, g 0 0,g 0 0,g 0 0,g 1 0⟩
/-- `γ₁ = X⊗I`. -/
def jw1 : Mat4GQ :=
  ⟨g 0 0,g 0 0,g 1 0,g 0 0, g 0 0,g 0 0,g 0 0,g 1 0,
   g 1 0,g 0 0,g 0 0,g 0 0, g 0 0,g 1 0,g 0 0,g 0 0⟩
/-- `γ₂ = Y⊗I`. -/
def jw2 : Mat4GQ :=
  ⟨g 0 0,g 0 0,g 0 (-1),g 0 0, g 0 0,g 0 0,g 0 0,g 0 (-1),
   g 0 1,g 0 0,g 0 0,g 0 0, g 0 0,g 0 1,g 0 0,g 0 0⟩
/-- `γ₃ = Z⊗X`. -/
def jw3 : Mat4GQ :=
  ⟨g 0 0,g 1 0,g 0 0,g 0 0, g 1 0,g 0 0,g 0 0,g 0 0,
   g 0 0,g 0 0,g 0 0,g (-1) 0, g 0 0,g 0 0,g (-1) 0,g 0 0⟩
/-- `γ₄ = Z⊗Y`. -/
def jw4 : Mat4GQ :=
  ⟨g 0 0,g 0 (-1),g 0 0,g 0 0, g 0 1,g 0 0,g 0 0,g 0 0,
   g 0 0,g 0 0,g 0 0,g 0 1, g 0 0,g 0 0,g 0 (-1),g 0 0⟩
/-- Sweet-spot bond Hamiltonian, proportional to `X⊗X`. -/
def bondH : Mat4GQ :=
  ⟨g 0 0,g 0 0,g 0 0,g 1 0, g 0 0,g 0 0,g 1 0,g 0 0,
   g 0 0,g 1 0,g 0 0,g 0 0, g 1 0,g 0 0,g 0 0,g 0 0⟩
/-- Boundary coupling, proportional to `Y⊗Y`, i.e. to `iγ₁γ₄`. -/
def boundaryH : Mat4GQ :=
  ⟨g 0 0,g 0 0,g 0 0,g (-1) 0, g 0 0,g 0 0,g 1 0,g 0 0,
   g 0 0,g 1 0,g 0 0,g 0 0, g (-1) 0,g 0 0,g 0 0,g 0 0⟩

macro "gq4_decide" : tactic => `(tactic| (simp only [Mat4GQ.mul, Mat4GQ.add, Mat4GQ.sub, Mat4GQ.smul, jw1, jw2, jw3, jw4, bondH, boundaryH, eye4GQ, zero4GQ, GQ.add, GQ.sub, GQ.mul, GQ.neg, GQ.conj, GQ.iUnit, g, GQ.ofIntPair, Rat.sub_eq_add_neg, ← Rat.intCast_neg, ← Rat.intCast_add, ← Rat.intCast_mul, Mat4GQ.mk.injEq, GQ.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | exact congrArg (fun n : Int => (n : Rat)) (by decide) | (refine ⟨?_, ?_⟩ <;> first | trivial | exact congrArg (fun n : Int => (n : Rat)) (by decide))))
theorem bondH_eq_neg_i_jw2_jw3 :
    bondH = Mat4GQ.smul (g 0 (-1)) (Mat4GQ.mul jw2 jw3) := by gq4_decide
theorem boundaryH_eq_i_jw1_jw4 :
    boundaryH = Mat4GQ.smul GQ.iUnit (Mat4GQ.mul jw1 jw4) := by gq4_decide
/-- Exact zero modes at finite length `L = 2`, sweet spot: both boundary
Majoranas commute with the bond Hamiltonian. -/
theorem jw1_commutes_bondH : Mat4GQ.mul jw1 bondH = Mat4GQ.mul bondH jw1 := by gq4_decide
theorem jw4_commutes_bondH : Mat4GQ.mul jw4 bondH = Mat4GQ.mul bondH jw4 := by gq4_decide
/-- The boundary coupling lifts the zero mode: it anticommutes with `γ₁`,
so `γ₁` no longer commutes with `bondH + ε·boundaryH` for `ε ≠ 0`
(the commutator is `2ε·γ₁·boundaryH ≠ 0`; exact splitting in Python). -/
theorem jw1_anticommutes_boundaryH :
    Mat4GQ.add (Mat4GQ.mul jw1 boundaryH) (Mat4GQ.mul boundaryH jw1) = zero4GQ := by gq4_decide
theorem jw1_sq : Mat4GQ.mul jw1 jw1 = eye4GQ := by gq4_decide
theorem jw1_jw4_anticomm :
    Mat4GQ.add (Mat4GQ.mul jw1 jw4) (Mat4GQ.mul jw4 jw1) = zero4GQ := by gq4_decide

end MajoranaPfaffianProjectionCore

#print axioms MajoranaPfaffianProjectionCore.gamma_anticomm
#print axioms MajoranaPfaffianProjectionCore.projPlus_idempotent
#print axioms MajoranaPfaffianProjectionCore.compression_not_multiplicative
#print axioms MajoranaPfaffianProjectionCore.pf4_swap_sq_invariant
#print axioms MajoranaPfaffianProjectionCore.pf4_scaling_not_invariant
#print axioms MajoranaPfaffianProjectionCore.commutes_parity_iff
#print axioms MajoranaPfaffianProjectionCore.covGamma_sq
#print axioms MajoranaPfaffianProjectionCore.pf2_congruence
#print axioms MajoranaPfaffianProjectionCore.det4_antisym_eq_pf4_sq
#print axioms MajoranaPfaffianProjectionCore.pf4_congruence
#print axioms MajoranaPfaffianProjectionCore.pf4_swap_first_two_flips
#print axioms MajoranaPfaffianProjectionCore.ptrace_parity_state
#print axioms MajoranaPfaffianProjectionCore.ground_proj_ne_parity_proj
#print axioms MajoranaPfaffianProjectionCore.jw1_commutes_bondH
#print axioms MajoranaPfaffianProjectionCore.jw1_anticommutes_boundaryH
