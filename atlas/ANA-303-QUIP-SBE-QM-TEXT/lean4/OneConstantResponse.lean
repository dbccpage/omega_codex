/-!
# OneConstantResponse — ANA-303-QUIP-SBE-QM-TEXT

Distilled from the uploaded QM/GR + One-Constant package (2027-01-01):
the controlled-phase (CZ) identities of TS-R002, the `d = 2` Weyl
relation and the finite trace obstruction. Core Lean only (no
Mathlib, no imports). AuthorityEffect: None. Complex numbers are
Rat-pairs (`Qi`); all matrix entries are exact; no `native_decide`
is used. The `Qi`/`Mat2` infrastructure is the same core-only block
as in the sibling distillations, included so this file is standalone.

## Claims mechanized here (evidence class per claim)

1. CZ conjugation — PROVED/CHECKED (TS-R002 exact suite, extracted
   and re-run 2027-01-01, exit 0): for `U = CZ = diag(1, 1, 1, -1)`,
   `U† X_B U = Z_A X_B` as exact 4×4 `Qi` matrices, where
   `X_B = I ⊗ X` and `Z_A = Z ⊗ I`.
2. CZ commutator — PROVED/CHECKED (TS-R002): 
   `[X_A, U† X_B U] = -2i · (Y_A X_B)`, with `X_A = X ⊗ I`,
   `Y_A = Y ⊗ I`; the scalar is the `Qi` value `(0, -2)`.
3. Weyl relation at `d = 2` — PROVED/CHECKED: `XZ = -ZX`, the
   `ω = -1` case of the Weyl commutation relation (the `d = 4`
   clock form is mechanized in ANA-300-TFQM's file).
4. Finite trace obstruction — PROVED (TS-R002): every 2×2 `Qi`
   commutator is traceless, while `tr (iħ I) = 2i ≠ 0` at `ħ = 1`;
   so `[T, H] = iħ I` has no finite-dimensional solution.

## Does NOT establish

- Nothing here distinguishes gravitational from fixed-background
  circuit mediation: TS-R002's single-instance no-go (a rival
  circuit matching the step entry-by-entry) stands, and these CZ
  identities are exactly the circuit-side identities that make the
  rival possible. They are mechanized as circuit identities, not
  as evidence for any gravitational reading.
- REFUTED in the source package and excluded: the mixed commutator
  selecting gravity; dynamical halting; continuum recovery.
  Named as fences only.
-/

namespace QuipOneConstant

/-- Complex numbers as Rat-pairs. -/
structure Qi where
  re : Rat
  im : Rat

namespace Qi

def add : Qi → Qi → Qi
  | ⟨a, b⟩, ⟨c, d⟩ => ⟨a + c, b + d⟩

def mul : Qi → Qi → Qi
  | ⟨a, b⟩, ⟨c, d⟩ => ⟨a * c - b * d, a * d + b * c⟩

def neg : Qi → Qi
  | ⟨a, b⟩ => ⟨-a, -b⟩

def conj : Qi → Qi
  | ⟨a, b⟩ => ⟨a, -b⟩

/-- The imaginary unit. -/
def i : Qi := ⟨0, 1⟩

theorem ext {a b : Qi} (h1 : a.re = b.re) (h2 : a.im = b.im) : a = b := by
  cases a; cases b; simp only [Qi.mk.injEq]; exact ⟨h1, h2⟩

theorem rat_add_add_add_comm (a b c d : Rat) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Rat.add_assoc, ← Rat.add_assoc b c d, Rat.add_comm b c, Rat.add_assoc c b d,
    ← Rat.add_assoc]

theorem rat_zero_sub (a : Rat) : 0 - a = -a := by
  rw [Rat.sub_eq_add_neg, Rat.zero_add]

theorem rat_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

theorem add_add_add_comm (a b c d : Qi) :
    Qi.add (Qi.add a b) (Qi.add c d) = Qi.add (Qi.add a c) (Qi.add b d) := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨c1, c2⟩ := c; obtain ⟨d1, d2⟩ := d
  refine Qi.ext ?_ ?_ <;> simp only [Qi.add] <;> exact rat_add_add_add_comm _ _ _ _

theorem mul_comm (a b : Qi) : Qi.mul a b = Qi.mul b a := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  refine Qi.ext ?_ ?_ <;> simp only [Qi.mul]
  · rw [Rat.mul_comm a1 b1, Rat.mul_comm a2 b2]
  · rw [Rat.mul_comm a1 b2, Rat.mul_comm a2 b1, Rat.add_comm]

theorem mul_neg (a b : Qi) : Qi.mul a (Qi.neg b) = Qi.neg (Qi.mul a b) := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  refine Qi.ext ?_ ?_ <;>
    simp only [Qi.mul, Qi.neg, Rat.mul_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]

theorem neg_mul (a b : Qi) : Qi.mul (Qi.neg a) b = Qi.neg (Qi.mul a b) := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  refine Qi.ext ?_ ?_ <;>
    simp only [Qi.mul, Qi.neg, Rat.neg_mul, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]

theorem neg_neg (a : Qi) : Qi.neg (Qi.neg a) = a := by
  obtain ⟨a1, a2⟩ := a
  refine Qi.ext ?_ ?_ <;> simp only [Qi.neg, Rat.neg_neg]

theorem sub_self (a : Qi) : Qi.add a (Qi.neg a) = ⟨0, 0⟩ := by
  obtain ⟨a1, a2⟩ := a
  refine Qi.ext ?_ ?_ <;> simp only [Qi.add, Qi.neg, Rat.add_neg_cancel]

/-- `i * (i * q) = -q` for every `q`. -/
theorem i_mul_i_mul (q : Qi) : Qi.mul Qi.i (Qi.mul Qi.i q) = Qi.neg q := by
  obtain ⟨q1, q2⟩ := q
  refine Qi.ext ?_ ?_ <;>
    simp only [Qi.i, Qi.mul, Qi.neg, Rat.zero_mul, Rat.one_mul, Rat.mul_zero, Rat.mul_one,
      rat_zero_sub, rat_sub_zero, Rat.zero_add, Rat.add_zero]

/-- `i * (-(i * q)) = q` for every `q`. -/
theorem i_mul_neg_i_mul (q : Qi) : Qi.mul Qi.i (Qi.neg (Qi.mul Qi.i q)) = q := by
  rw [Qi.mul_neg, Qi.i_mul_i_mul, Qi.neg_neg]

end Qi

/-- 2×2 matrices over `Qi`, as four entries. -/
structure Mat2 where
  a : Qi
  b : Qi
  c : Qi
  d : Qi

namespace Mat2

def mul : Mat2 → Mat2 → Mat2
  | ⟨a, b, c, d⟩, ⟨e, f, g, h⟩ =>
    ⟨Qi.add (Qi.mul a e) (Qi.mul b g), Qi.add (Qi.mul a f) (Qi.mul b h),
     Qi.add (Qi.mul c e) (Qi.mul d g), Qi.add (Qi.mul c f) (Qi.mul d h)⟩

def sub : Mat2 → Mat2 → Mat2
  | ⟨a, b, c, d⟩, ⟨e, f, g, h⟩ =>
    ⟨Qi.add a (Qi.neg e), Qi.add b (Qi.neg f), Qi.add c (Qi.neg g), Qi.add d (Qi.neg h)⟩

def trace (M : Mat2) : Qi := Qi.add M.a M.d

theorem trace_sub (M N : Mat2) :
    (Mat2.sub M N).trace = Qi.add M.trace (Qi.neg N.trace) := by
  cases M; cases N
  rename_i ma mb mc md na nb nc nd
  obtain ⟨a1, a2⟩ := ma; obtain ⟨b1, b2⟩ := mb; obtain ⟨c1, c2⟩ := mc; obtain ⟨d1, d2⟩ := md
  obtain ⟨e1, e2⟩ := na; obtain ⟨f1, f2⟩ := nb; obtain ⟨g1, g2⟩ := nc; obtain ⟨h1, h2⟩ := nd
  refine Qi.ext ?_ ?_ <;>
    simp only [Mat2.sub, Mat2.trace, Qi.add, Qi.neg, Rat.neg_add] <;>
    exact Qi.rat_add_add_add_comm _ _ _ _

theorem trace_mul_expand (M N : Mat2) :
    (Mat2.mul M N).trace
      = Qi.add (Qi.add (Qi.mul M.a N.a) (Qi.mul M.b N.c))
          (Qi.add (Qi.mul M.c N.b) (Qi.mul M.d N.d)) := by
  cases M; cases N; rfl

/-- Trace of a product is symmetric: `tr (M N) = tr (N M)`. -/
theorem trace_mul_comm (M N : Mat2) : (Mat2.mul M N).trace = (Mat2.mul N M).trace := by
  rw [trace_mul_expand, trace_mul_expand, Qi.mul_comm N.a M.a, Qi.mul_comm N.b M.c,
    Qi.mul_comm N.c M.b, Qi.mul_comm N.d M.d, Qi.add_add_add_comm]

/-- The finite trace obstruction: every commutator is traceless. -/
theorem trace_commutator_zero (M N : Mat2) :
    (Mat2.sub (Mat2.mul M N) (Mat2.mul N M)).trace = ⟨0, 0⟩ := by
  rw [Mat2.trace_sub, Mat2.trace_mul_comm, Qi.sub_self]

/-- The would-be clock identity matrix `iħ I` at `ħ = 1`. -/
def iEye : Mat2 := ⟨Qi.i, ⟨0, 0⟩, ⟨0, 0⟩, Qi.i⟩

theorem trace_iEye : iEye.trace = ⟨0, 2⟩ := by
  refine Qi.ext ?_ ?_
  · show (0 : Rat) + 0 = 0; exact Rat.add_zero _
  · show (1 : Rat) + 1 = 2
    rw [← Rat.intCast_one, ← Rat.intCast_add]
    show ((2 : Int) : Rat) = 2
    exact Rat.intCast_ofNat

/-- No finite clock: there are no 2×2 `Qi` matrices `T, H` with
`[T, H] = iħ I` at `ħ = 1` (the commutator is written with the
explicit `Mat2` operations). -/
theorem no_finite_clock :
    ∀ T H : Mat2, Mat2.sub (Mat2.mul T H) (Mat2.mul H T) ≠ iEye := by
  intro T H h
  have ht := congrArg Mat2.trace h
  rw [Mat2.trace_commutator_zero, trace_iEye] at ht
  have hi := congrArg Qi.im ht
  change (0 : Rat) = 2 at hi
  have hnum := congrArg Rat.num hi
  simp only [Rat.num_ofNat] at hnum
  omega

theorem ext {M N : Mat2} (ha : M.a = N.a) (hb : M.b = N.b)
    (hc : M.c = N.c) (hd : M.d = N.d) : M = N := by
  cases M; cases N; simp only [Mat2.mk.injEq]; exact ⟨ha, hb, hc, hd⟩

/-- Componentwise negation. -/
def neg : Mat2 → Mat2
  | ⟨a, b, c, d⟩ => ⟨Qi.neg a, Qi.neg b, Qi.neg c, Qi.neg d⟩

end Mat2


/-- Literal arithmetic: `(-1) * (-1) = 1` over `Rat`. -/
theorem rat_neg1_mul_neg1 : (-1 : Rat) * (-1) = 1 := by
  have h1 : (-1 : Rat) = Rat.divInt (-1) 1 := by
    rw [show (1 : Rat) = Rat.divInt 1 1 from rfl, Rat.neg_divInt]
  rw [h1, show (1 : Rat) = Rat.divInt 1 1 from rfl, Rat.divInt_mul_divInt,
    Rat.divInt_eq_divInt_iff (by decide) (by decide)]
  omega

/-- Literal arithmetic: `(1 : Rat) + 1 = 2`. -/
theorem rat_one_add_one : (1 : Rat) + 1 = 2 := by
  rw [← Rat.intCast_one, ← Rat.intCast_add]
  show ((2 : Int) : Rat) = 2
  exact Rat.intCast_ofNat

/-- Literal arithmetic: `(-1) + (-1) = -2` over `Rat`. -/
theorem rat_neg1_add_neg1 : (-1 : Rat) + (-1) = -2 := by
  rw [← Rat.neg_add, rat_one_add_one]

/-- Pauli matrices over `Qi`. -/
def X2 : Mat2 := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩
def Z2 : Mat2 := ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩⟩

theorem xz_val : Mat2.mul X2 Z2 = ⟨⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩ := by
  refine Mat2.ext ?_ ?_ ?_ ?_ <;> refine Qi.ext ?_ ?_ <;>
    simp only [X2, Z2, Mat2.mul, Qi.mul, Qi.add, Rat.mul_zero, Rat.zero_mul, Rat.mul_one,
      Rat.one_mul, Rat.add_zero, Rat.zero_add, Qi.rat_zero_sub, Qi.rat_sub_zero, Rat.neg_zero]

theorem zx_val : Mat2.mul Z2 X2 = ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩⟩ := by
  refine Mat2.ext ?_ ?_ ?_ ?_ <;> refine Qi.ext ?_ ?_ <;>
    simp only [X2, Z2, Mat2.mul, Qi.mul, Qi.add, Rat.mul_zero, Rat.zero_mul, Rat.mul_one,
      Rat.one_mul, Rat.add_zero, Rat.zero_add, Qi.rat_zero_sub, Qi.rat_sub_zero, Rat.neg_zero]

/-- Weyl relation at `d = 2`: `XZ = -ZX`. -/
theorem weyl_d2 : Mat2.mul X2 Z2 = Mat2.neg (Mat2.mul Z2 X2) := by
  rw [xz_val, zx_val]
  refine Mat2.ext ?_ ?_ ?_ ?_ <;> refine Qi.ext ?_ ?_ <;>
    simp only [Mat2.neg, Qi.neg, Rat.neg_zero, Rat.neg_neg]

/-- 4×4 matrices over `Qi`, as sixteen entries. -/
structure Mat4 where
  m00 : Qi
  m01 : Qi
  m02 : Qi
  m03 : Qi
  m10 : Qi
  m11 : Qi
  m12 : Qi
  m13 : Qi
  m20 : Qi
  m21 : Qi
  m22 : Qi
  m23 : Qi
  m30 : Qi
  m31 : Qi
  m32 : Qi
  m33 : Qi
namespace Mat4

theorem ext {M N : Mat4} (hm00 : M.m00 = N.m00) (hm01 : M.m01 = N.m01) (hm02 : M.m02 = N.m02) (hm03 : M.m03 = N.m03) (hm10 : M.m10 = N.m10) (hm11 : M.m11 = N.m11) (hm12 : M.m12 = N.m12) (hm13 : M.m13 = N.m13) (hm20 : M.m20 = N.m20) (hm21 : M.m21 = N.m21) (hm22 : M.m22 = N.m22) (hm23 : M.m23 = N.m23) (hm30 : M.m30 = N.m30) (hm31 : M.m31 = N.m31) (hm32 : M.m32 = N.m32) (hm33 : M.m33 = N.m33) : M = N := by
  cases M; cases N; simp only [Mat4.mk.injEq]
  exact ⟨hm00, hm01, hm02, hm03, hm10, hm11, hm12, hm13, hm20, hm21, hm22, hm23, hm30, hm31, hm32, hm33⟩

def mul : Mat4 → Mat4 → Mat4
  | ⟨a00, a01, a02, a03, a10, a11, a12, a13, a20, a21, a22, a23, a30, a31, a32, a33⟩, ⟨b00, b01, b02, b03, b10, b11, b12, b13, b20, b21, b22, b23, b30, b31, b32, b33⟩ => ⟨Qi.add (Qi.add (Qi.mul a00 b00) (Qi.mul a01 b10)) (Qi.add (Qi.mul a02 b20) (Qi.mul a03 b30)), Qi.add (Qi.add (Qi.mul a00 b01) (Qi.mul a01 b11)) (Qi.add (Qi.mul a02 b21) (Qi.mul a03 b31)), Qi.add (Qi.add (Qi.mul a00 b02) (Qi.mul a01 b12)) (Qi.add (Qi.mul a02 b22) (Qi.mul a03 b32)), Qi.add (Qi.add (Qi.mul a00 b03) (Qi.mul a01 b13)) (Qi.add (Qi.mul a02 b23) (Qi.mul a03 b33)), Qi.add (Qi.add (Qi.mul a10 b00) (Qi.mul a11 b10)) (Qi.add (Qi.mul a12 b20) (Qi.mul a13 b30)), Qi.add (Qi.add (Qi.mul a10 b01) (Qi.mul a11 b11)) (Qi.add (Qi.mul a12 b21) (Qi.mul a13 b31)), Qi.add (Qi.add (Qi.mul a10 b02) (Qi.mul a11 b12)) (Qi.add (Qi.mul a12 b22) (Qi.mul a13 b32)), Qi.add (Qi.add (Qi.mul a10 b03) (Qi.mul a11 b13)) (Qi.add (Qi.mul a12 b23) (Qi.mul a13 b33)), Qi.add (Qi.add (Qi.mul a20 b00) (Qi.mul a21 b10)) (Qi.add (Qi.mul a22 b20) (Qi.mul a23 b30)), Qi.add (Qi.add (Qi.mul a20 b01) (Qi.mul a21 b11)) (Qi.add (Qi.mul a22 b21) (Qi.mul a23 b31)), Qi.add (Qi.add (Qi.mul a20 b02) (Qi.mul a21 b12)) (Qi.add (Qi.mul a22 b22) (Qi.mul a23 b32)), Qi.add (Qi.add (Qi.mul a20 b03) (Qi.mul a21 b13)) (Qi.add (Qi.mul a22 b23) (Qi.mul a23 b33)), Qi.add (Qi.add (Qi.mul a30 b00) (Qi.mul a31 b10)) (Qi.add (Qi.mul a32 b20) (Qi.mul a33 b30)), Qi.add (Qi.add (Qi.mul a30 b01) (Qi.mul a31 b11)) (Qi.add (Qi.mul a32 b21) (Qi.mul a33 b31)), Qi.add (Qi.add (Qi.mul a30 b02) (Qi.mul a31 b12)) (Qi.add (Qi.mul a32 b22) (Qi.mul a33 b32)), Qi.add (Qi.add (Qi.mul a30 b03) (Qi.mul a31 b13)) (Qi.add (Qi.mul a32 b23) (Qi.mul a33 b33))⟩

def dag : Mat4 → Mat4
  | ⟨a00, a01, a02, a03, a10, a11, a12, a13, a20, a21, a22, a23, a30, a31, a32, a33⟩ =>
    ⟨Qi.conj a00, Qi.conj a10, Qi.conj a20, Qi.conj a30,
     Qi.conj a01, Qi.conj a11, Qi.conj a21, Qi.conj a31,
     Qi.conj a02, Qi.conj a12, Qi.conj a22, Qi.conj a32,
     Qi.conj a03, Qi.conj a13, Qi.conj a23, Qi.conj a33⟩

def sub : Mat4 → Mat4 → Mat4
  | ⟨a00, a01, a02, a03, a10, a11, a12, a13, a20, a21, a22, a23, a30, a31, a32, a33⟩,
    ⟨b00, b01, b02, b03, b10, b11, b12, b13, b20, b21, b22, b23, b30, b31, b32, b33⟩ =>
    ⟨Qi.add a00 (Qi.neg b00), Qi.add a01 (Qi.neg b01), Qi.add a02 (Qi.neg b02),
     Qi.add a03 (Qi.neg b03), Qi.add a10 (Qi.neg b10), Qi.add a11 (Qi.neg b11),
     Qi.add a12 (Qi.neg b12), Qi.add a13 (Qi.neg b13), Qi.add a20 (Qi.neg b20),
     Qi.add a21 (Qi.neg b21), Qi.add a22 (Qi.neg b22), Qi.add a23 (Qi.neg b23),
     Qi.add a30 (Qi.neg b30), Qi.add a31 (Qi.neg b31), Qi.add a32 (Qi.neg b32),
     Qi.add a33 (Qi.neg b33)⟩

def smulQ (q : Qi) : Mat4 → Mat4
  | ⟨a00, a01, a02, a03, a10, a11, a12, a13, a20, a21, a22, a23, a30, a31, a32, a33⟩ =>
    ⟨Qi.mul q a00, Qi.mul q a01, Qi.mul q a02, Qi.mul q a03,
     Qi.mul q a10, Qi.mul q a11, Qi.mul q a12, Qi.mul q a13,
     Qi.mul q a20, Qi.mul q a21, Qi.mul q a22, Qi.mul q a23,
     Qi.mul q a30, Qi.mul q a31, Qi.mul q a32, Qi.mul q a33⟩

end Mat4

/-- `U = CZ = diag(1, 1, 1, -1)`. -/
def U : Mat4 := ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩⟩

/-- `X_B = I ⊗ X`. -/
def XB : Mat4 := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩

/-- `Z_A = Z ⊗ I`. -/
def ZA : Mat4 := ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩⟩

/-- `Y_A = Y ⊗ I`. -/
def YA : Mat4 := ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

/-- `X_A = X ⊗ I`. -/
def XA : Mat4 := ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

/-- The conjugated operator `U† X_B U`. -/
def conjXB : Mat4 := Mat4.mul (Mat4.mul (Mat4.dag U) XB) U

/-- CZ conjugation: `U† X_B U = Z_A X_B`, exact 4×4 `Qi` matrices. -/
theorem cz_conj : conjXB = Mat4.mul ZA XB := by
  refine Mat4.ext ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  <;> refine Qi.ext ?_ ?_ <;>
    simp only [U, XB, ZA, YA, XA, conjXB, Mat4.mul, Mat4.dag, Mat4.sub, Mat4.smulQ, Qi.mul, Qi.add, Qi.neg, Qi.conj, Rat.mul_zero, Rat.zero_mul, Rat.mul_one, Rat.one_mul, Rat.add_zero, Rat.zero_add, Rat.neg_zero, Rat.neg_neg, Rat.neg_mul, Rat.mul_neg, Qi.rat_zero_sub, Qi.rat_sub_zero, rat_neg1_mul_neg1]

/-- The product `Z_A X_B`, exhibited entry by entry. -/
theorem za_xb_val : Mat4.mul ZA XB = ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩⟩ := by
  refine Mat4.ext ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  <;> refine Qi.ext ?_ ?_ <;>
    simp only [U, XB, ZA, YA, XA, conjXB, Mat4.mul, Mat4.dag, Mat4.sub, Mat4.smulQ, Qi.mul, Qi.add, Qi.neg, Qi.conj, Rat.mul_zero, Rat.zero_mul, Rat.mul_one, Rat.one_mul, Rat.add_zero, Rat.zero_add, Rat.neg_zero, Rat.neg_neg, Rat.neg_mul, Rat.mul_neg, Qi.rat_zero_sub, Qi.rat_sub_zero, rat_neg1_mul_neg1]

/-- The conjugated operator `U† X_B U`, exhibited entry by entry
(it equals `Z_A X_B`, by `cz_conj` and `za_xb_val`). -/
theorem conjXB_val : conjXB = ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩⟩ := by
  rw [cz_conj]; exact za_xb_val

/-- CZ commutator: `[X_A, U† X_B U] = -2i · (Y_A X_B)`, with the
scalar the `Qi` value `(0, -2)`. -/
theorem cz_commutator :
    Mat4.sub (Mat4.mul XA conjXB) (Mat4.mul conjXB XA)
      = Mat4.smulQ ⟨0, -2⟩ (Mat4.mul YA XB) := by
  rw [conjXB_val]
  refine Mat4.ext ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  <;> refine Qi.ext ?_ ?_ <;>
    simp only [YA, XA, XB, Mat4.mul, Mat4.sub, Mat4.smulQ, Qi.mul, Qi.add, Qi.neg, Qi.conj, Rat.mul_zero, Rat.zero_mul, Rat.mul_one, Rat.one_mul, Rat.add_zero, Rat.zero_add, Rat.neg_zero, Rat.neg_neg, Rat.neg_mul, Rat.mul_neg, Qi.rat_zero_sub, Qi.rat_sub_zero, rat_neg1_mul_neg1, rat_neg1_add_neg1, rat_one_add_one]

end QuipOneConstant

#print axioms QuipOneConstant.cz_conj
#print axioms QuipOneConstant.cz_commutator
#print axioms QuipOneConstant.weyl_d2
#print axioms QuipOneConstant.Mat2.no_finite_clock
