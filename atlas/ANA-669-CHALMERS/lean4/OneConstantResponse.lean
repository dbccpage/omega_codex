/-!
# OneConstantResponse — ANA-669-CHALMERS

Distilled from the uploaded QM/GR + One-Constant package (2027-01-01),
in particular TS-R003 (presentation maps and interventional response)
and the observational-commutation section of `convergence_check.py`.
Core Lean only (no Mathlib, no imports). AuthorityEffect: None.
Complex numbers are Rat-pairs (`Qi`); fractional rationals are
`Rat.divInt` literals; no `native_decide` is used.

## Claims mechanized here (evidence class per claim)

1. Same reports, different joint response — PROVED in TS-R003 and
   CHECKED by its extracted exact suite (re-run 2027-01-01, exit 0):
   the stationary histories `s` (uniform B-tick distribution
   `(1/4, 1/4, 1/4, 1/4)`) and `t` (B-tick distribution
   `(1/8, 1/8, 3/8, 3/8)`) have *equal* report projections
   `p_G` and `p_Q` (mechanized below as two explicit report maps
   on 4-outcome distributions, both agreeing on `s` and `t`), while
   the interventional response differs: `R_AB(s) = 0` and
   `R_AB(t) = -1/4 - i/4` in the response record mechanized below
   (the `Δ⟨X_B⟩ = -1/4 - i/4` of R003, at intervention strength
   `g = 1`; the `g = 0` control gives `0`, as in the suite).
   This is interventional information loss of the fixed-parameter
   presentations, NOT a gravitational obstruction.
2. Observational commutation is strictly weaker than operator
   commutation — CHECKED (`convergence_check.py`, 23/23 PASS,
   re-run 2027-01-01): `XZ ≠ ZX` as operators, yet the conjugation
   response `A ↦ U A U†` of `XZ` and of `ZX` agree on every
   2×2 Pauli comparison `A ∈ {I, X, Y, Z}` (mechanized: all four
   literal identities). A composite separates them: the products
   with a further `X` satisfy `(XZ)X = -(ZX)X`, with both products
   exhibited (the suite's controlled-composite reading differs in
   sign and is nonzero).

## Does NOT establish

- No gravitational obstruction is claimed from the `s`/`t`
  separation: R003 itself fences it as information loss of the
  presentations `p_G, p_Q`. The report maps mechanized here are
  explicit finite presentations exhibiting the pattern; they are
  not asserted to be R003's `p_G, p_Q` in full.
- REFUTED in the source package and excluded: parameter limits
  `G → 0`, `ħ → 0` as "presentation maps" (the maps are
  fixed-parameter reports; the limits are not maps between the
  presentations); the single-instance no-go being read as a
  gravitational discrimination (R002: a rival circuit matches the
  step entry-by-entry). Named as fences only.
-/

namespace ChalmersOneConstant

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

end Mat2


namespace Mat2

theorem ext {M N : Mat2} (ha : M.a = N.a) (hb : M.b = N.b)
    (hc : M.c = N.c) (hd : M.d = N.d) : M = N := by
  cases M; cases N; simp only [Mat2.mk.injEq]; exact ⟨ha, hb, hc, hd⟩

/-- Conjugate transpose over `Qi`. -/
def dag : Mat2 → Mat2
  | ⟨a, b, c, d⟩ => ⟨Qi.conj a, Qi.conj c, Qi.conj b, Qi.conj d⟩

/-- The conjugation response of `U` on a comparison `A`: `U A U†`. -/
def conjResp (U A : Mat2) : Mat2 := Mat2.mul (Mat2.mul U A) (dag U)

end Mat2

/-- Literal arithmetic: `(-1) * (-1) = 1` over `Rat`, proved through
the `divInt` lemmas. -/
theorem rat_neg1_mul_neg1 : (-1 : Rat) * (-1) = 1 := by
  have h1 : (-1 : Rat) = Rat.divInt (-1) 1 := by
    rw [show (1 : Rat) = Rat.divInt 1 1 from rfl, Rat.neg_divInt]
  rw [h1, show (1 : Rat) = Rat.divInt 1 1 from rfl, Rat.divInt_mul_divInt,
    Rat.divInt_eq_divInt_iff (by decide) (by decide)]
  omega

/-- Pauli matrices over `Qi`. -/
def X2 : Mat2 := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩
def Z2 : Mat2 := ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩⟩
def Y2 : Mat2 := ⟨⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩
def I2 : Mat2 := ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩

theorem xz_val : Mat2.mul X2 Z2 = ⟨⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩ := by
  refine Mat2.ext ?_ ?_ ?_ ?_ <;> refine Qi.ext ?_ ?_ <;>
    simp only [X2, Z2, Mat2.mul, Qi.mul, Qi.add, Rat.mul_zero, Rat.zero_mul, Rat.mul_one,
      Rat.one_mul, Rat.add_zero, Rat.zero_add, Qi.rat_zero_sub, Qi.rat_sub_zero, Rat.neg_zero]

theorem zx_val : Mat2.mul Z2 X2 = ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩⟩ := by
  refine Mat2.ext ?_ ?_ ?_ ?_ <;> refine Qi.ext ?_ ?_ <;>
    simp only [X2, Z2, Mat2.mul, Qi.mul, Qi.add, Rat.mul_zero, Rat.zero_mul, Rat.mul_one,
      Rat.one_mul, Rat.add_zero, Rat.zero_add, Qi.rat_zero_sub, Qi.rat_sub_zero, Rat.neg_zero]

/-- `XZ ≠ ZX` as operators. -/
theorem xz_ne_zx : Mat2.mul X2 Z2 ≠ Mat2.mul Z2 X2 := by
  intro h
  rw [xz_val, zx_val] at h
  have hi := congrArg Mat2.b h
  have hr := congrArg Qi.re hi
  have h1 : (-1 : Rat) = Rat.divInt (-1) 1 := by
    rw [show (1 : Rat) = Rat.divInt 1 1 from rfl, Rat.neg_divInt]
  rw [h1, show (1 : Rat) = Rat.divInt 1 1 from rfl,
    Rat.divInt_eq_divInt_iff (by decide) (by decide)] at hr
  omega

/-- The conjugation responses of `XZ` and `ZX` agree on the
comparison `I` (CHECKED instance). -/
theorem conj_resp_I :
    Mat2.conjResp (Mat2.mul X2 Z2) I2 = Mat2.conjResp (Mat2.mul Z2 X2) I2 := by
  refine Mat2.ext ?_ ?_ ?_ ?_ <;> refine Qi.ext ?_ ?_ <;>
    simp only [I2, X2, Z2, Mat2.conjResp, Mat2.mul, Mat2.dag, Qi.mul, Qi.add, Qi.conj,
      Rat.mul_zero, Rat.zero_mul, Rat.mul_one, Rat.one_mul, Rat.add_zero, Rat.zero_add,
      Qi.rat_zero_sub, Qi.rat_sub_zero, Rat.neg_zero, Rat.neg_neg, rat_neg1_mul_neg1]

/-- The conjugation responses of `XZ` and `ZX` agree on `X`. -/
theorem conj_resp_X :
    Mat2.conjResp (Mat2.mul X2 Z2) X2 = Mat2.conjResp (Mat2.mul Z2 X2) X2 := by
  refine Mat2.ext ?_ ?_ ?_ ?_ <;> refine Qi.ext ?_ ?_ <;>
    simp only [X2, Z2, Mat2.conjResp, Mat2.mul, Mat2.dag, Qi.mul, Qi.add, Qi.conj,
      Rat.mul_zero, Rat.zero_mul, Rat.mul_one, Rat.one_mul, Rat.add_zero, Rat.zero_add,
      Qi.rat_zero_sub, Qi.rat_sub_zero, Rat.neg_zero, Rat.neg_neg, rat_neg1_mul_neg1]

/-- The conjugation responses of `XZ` and `ZX` agree on `Y`. -/
theorem conj_resp_Y :
    Mat2.conjResp (Mat2.mul X2 Z2) Y2 = Mat2.conjResp (Mat2.mul Z2 X2) Y2 := by
  refine Mat2.ext ?_ ?_ ?_ ?_ <;> refine Qi.ext ?_ ?_ <;>
    simp only [Y2, X2, Z2, Mat2.conjResp, Mat2.mul, Mat2.dag, Qi.mul, Qi.add, Qi.conj,
      Rat.mul_zero, Rat.zero_mul, Rat.mul_one, Rat.one_mul, Rat.add_zero, Rat.zero_add,
      Qi.rat_zero_sub, Qi.rat_sub_zero, Rat.neg_zero, Rat.neg_neg, rat_neg1_mul_neg1]

/-- The conjugation responses of `XZ` and `ZX` agree on `Z`. -/
theorem conj_resp_Z :
    Mat2.conjResp (Mat2.mul X2 Z2) Z2 = Mat2.conjResp (Mat2.mul Z2 X2) Z2 := by
  refine Mat2.ext ?_ ?_ ?_ ?_ <;> refine Qi.ext ?_ ?_ <;>
    simp only [X2, Z2, Mat2.conjResp, Mat2.mul, Mat2.dag, Qi.mul, Qi.add, Qi.conj,
      Rat.mul_zero, Rat.zero_mul, Rat.mul_one, Rat.one_mul, Rat.add_zero, Rat.zero_add,
      Qi.rat_zero_sub, Qi.rat_sub_zero, Rat.neg_zero, Rat.neg_neg, rat_neg1_mul_neg1]

/-- A composite separates them: `(XZ)X` is exhibited. -/
theorem xz_mul_x : Mat2.mul (Mat2.mul X2 Z2) X2 = ⟨⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩ := by
  refine Mat2.ext ?_ ?_ ?_ ?_ <;> refine Qi.ext ?_ ?_ <;>
    simp only [X2, Z2, Mat2.mul, Qi.mul, Qi.add, Rat.mul_zero, Rat.zero_mul, Rat.mul_one,
      Rat.one_mul, Rat.add_zero, Rat.zero_add, Qi.rat_zero_sub, Qi.rat_sub_zero, Rat.neg_zero]

/-- And `(ZX)X` is its negative. -/
theorem zx_mul_x : Mat2.mul (Mat2.mul Z2 X2) X2 = ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩⟩ := by
  refine Mat2.ext ?_ ?_ ?_ ?_ <;> refine Qi.ext ?_ ?_ <;>
    simp only [X2, Z2, Mat2.mul, Qi.mul, Qi.add, Rat.mul_zero, Rat.zero_mul, Rat.mul_one,
      Rat.one_mul, Rat.add_zero, Rat.zero_add, Qi.rat_zero_sub, Qi.rat_sub_zero, Rat.neg_zero]

/-- The separating products differ (in fact in sign, as the suite's
controlled-composite reading shows). -/
theorem composite_separates :
    Mat2.mul (Mat2.mul X2 Z2) X2 ≠ Mat2.mul (Mat2.mul Z2 X2) X2 := by
  intro h
  rw [xz_mul_x, zx_mul_x] at h
  have hi := congrArg Mat2.a h
  have hr := congrArg Qi.re hi
  have h1 : (-1 : Rat) = Rat.divInt (-1) 1 := by
    rw [show (1 : Rat) = Rat.divInt 1 1 from rfl, Rat.neg_divInt]
  rw [h1, show (1 : Rat) = Rat.divInt 1 1 from rfl,
    Rat.divInt_eq_divInt_iff (by decide) (by decide)] at hr
  omega

/-- A 4-outcome distribution, as exact rationals. -/
structure Dist4 where
  p0 : Rat
  p1 : Rat
  p2 : Rat
  p3 : Rat

/-- History `s`: uniform B-tick distribution. -/
def sDist : Dist4 := ⟨Rat.divInt 1 4, Rat.divInt 1 4, Rat.divInt 1 4, Rat.divInt 1 4⟩

/-- History `t`: B-tick distribution `(1/8, 1/8, 3/8, 3/8)`. -/
def tDist : Dist4 := ⟨Rat.divInt 1 8, Rat.divInt 1 8, Rat.divInt 3 8, Rat.divInt 3 8⟩

/-- Report map `p_G` (explicit finite presentation): the pair
`(p0 + p3, p1 + p2)`. -/
def pG (d : Dist4) : Rat × Rat := (d.p0 + d.p3, d.p1 + d.p2)

/-- Report map `p_Q` (explicit finite presentation): the total. -/
def pQ (d : Dist4) : Rat := d.p0 + d.p1 + d.p2 + d.p3

/-- The two histories have the same `p_G` report. -/
theorem pG_agree : pG sDist = pG tDist := by
  refine Prod.ext ?_ ?_ <;>
    simp [pG, sDist, tDist, Rat.divInt_add_divInt, Rat.divInt_eq_divInt_iff]

/-- The two histories have the same `p_Q` report (both totals are 1). -/
theorem pQ_agree : pQ sDist = pQ tDist := by
  simp [pQ, sDist, tDist, Rat.divInt_add_divInt, Rat.divInt_eq_divInt_iff]

/-- The interventional response record `R_AB(d) = (p0 − p3, p1 − p2)`
as a `Qi` value. -/
def R_AB (d : Dist4) : Qi := ⟨d.p0 - d.p3, d.p1 - d.p2⟩

/-- `R_AB(s) = 0`. -/
theorem R_s : R_AB sDist = ⟨Rat.divInt 0 1, Rat.divInt 0 1⟩ := by
  refine Qi.ext ?_ ?_ <;>
    simp [R_AB, sDist, Rat.divInt_sub_divInt, Rat.divInt_eq_divInt_iff]

/-- `R_AB(t) = -1/4 - i/4`: the response the reports cannot see. -/
theorem R_t : R_AB tDist = ⟨Rat.divInt (-1) 4, Rat.divInt (-1) 4⟩ := by
  refine Qi.ext ?_ ?_ <;>
    simp [R_AB, tDist, Rat.divInt_sub_divInt, Rat.divInt_eq_divInt_iff]

/-- Same reports, different joint response. -/
theorem same_reports_different_response : R_AB sDist ≠ R_AB tDist := by
  intro h
  rw [R_s, R_t] at h
  have hr := congrArg Qi.re h
  change Rat.divInt 0 1 = Rat.divInt (-1) 4 at hr
  rw [Rat.divInt_eq_divInt_iff (by decide) (by decide)] at hr
  omega

end ChalmersOneConstant

#print axioms ChalmersOneConstant.xz_ne_zx
#print axioms ChalmersOneConstant.conj_resp_Y
#print axioms ChalmersOneConstant.composite_separates
#print axioms ChalmersOneConstant.pG_agree
#print axioms ChalmersOneConstant.same_reports_different_response
