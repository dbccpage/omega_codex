/-
FrameTransport.lean -- finite algebraic core for the Two Ships Walk IV
consolidation of Lemma 2.2 (ANA-200-SR-GR, section TS-IV).

STATUS: DRAFTED, BUILD NOT RUN.  This file was produced on the
connector-only route (no local clone), so no Lean build receipt exists
for it.  It is written against Lean 4 core only (no Mathlib import, no
`sorry`, no `admit`, no `axiom` declarations; rational identities use
the core `grind`/`decide` tactics, as in ANA-301's
`MultidimObstruction.lean` at the same toolchain) and is NOT wired into
the package lakefile.  Compile it module-by-module before citing any
declaration here as Lean-checked; until then the evidence class of
these results is "written proof + exact SymPy checker"
(`code/python/frame_transport_check.py`, 49/49), not "Derived [Lean 4]".

Content.  The analytic content of Lemma 2.2 (structure functions,
divergences, Jacobi's formula) is discharged in the paper and the SymPy
checker.  Formalized here is the finite algebraic core that remains
once the two product-rule inputs are named:

  * `R` -- frame-derivative data,  `R_a = sum_b v_b (Lambda_a^b)`,
  * `J` -- log-determinant data,   `J_a = v'_a (log |det Lambda|)`,

each obeying a composition rule under successive frame changes
(product rule for `R`; determinant multiplicativity for `J`).  Given
those two rules as explicit hypotheses -- theorem arguments, not
axioms -- the obstruction `O = R - J` obeys the composition law

    O (M after Lambda) = O (M at Lambda v) + M * O (Lambda),

and the affine repair `T_Lambda t = Lambda * t - O (Lambda)` composes:
`T_M (T_Lambda t) = T_{M * Lambda} t`.  In the analytic setting the two
hypotheses are proved in ANA-200 section TS-IV and checked exactly by
the Python checker.  No covariance statement is assumed anywhere.
Concrete rational instances (shear, TR-001) are drafted `decide` proofs; compilation owed.
-/

namespace FrameTransport

/-- A 2-vector over `Rat`, as a pair. -/
structure Vec2 where
  fst : Rat
  snd : Rat
deriving DecidableEq

/-- A 2x2 matrix over `Rat`, row-major. -/
structure Mat2 where
  a b c d : Rat
deriving DecidableEq

namespace Mat2

def mul (M N : Mat2) : Mat2 where
  a := M.a * N.a + M.b * N.c
  b := M.a * N.b + M.b * N.d
  c := M.c * N.a + M.d * N.c
  d := M.c * N.b + M.d * N.d

def apply (M : Mat2) (v : Vec2) : Vec2 where
  fst := M.a * v.fst + M.b * v.snd
  snd := M.c * v.fst + M.d * v.snd

end Mat2

/-- Componentwise addition of 2-vectors. -/
def vadd (u v : Vec2) : Vec2 where
  fst := u.fst + v.fst
  snd := u.snd + v.snd

/-- Componentwise subtraction of 2-vectors. -/
def vsub (u v : Vec2) : Vec2 where
  fst := u.fst - v.fst
  snd := u.snd - v.snd

/-- Derivative data for one frame change: the `R` and `J` vectors of
the consolidation, packaged so the obstruction is a definition. -/
structure DerivData where
  R : Vec2
  J : Vec2

/-- The frame-comparison obstruction `O = R - J`. -/
def obstruction (D : DerivData) : Vec2 := vsub D.R D.J

/-- The affine repair `T t = Lambda * t - O`. -/
def repair (Lam : Mat2) (D : DerivData) (t : Vec2) : Vec2 :=
  vsub (Lam.apply t) (obstruction D)

/-- Composition law for the obstruction, from the two product-rule
inputs, each an explicit hypothesis:

* `hR`: `R (M after Lambda) = R (M at Lambda v) + M * R (Lambda)`,
* `hJ`: `J (M after Lambda) = J (M at Lambda v) + M * J (Lambda)`.

Pure algebra: subtraction of the two rules. -/
theorem obstruction_comp (Lam M : Mat2) (DL DM DML : DerivData)
    (hR : DML.R = vadd DM.R (Mat2.apply M DL.R))
    (hJ : DML.J = vadd DM.J (Mat2.apply M DL.J)) :
    obstruction DML = vadd (obstruction DM) (Mat2.apply M (obstruction DL)) := by
  cases DL with | mk rR rJ =>
  cases DM with | mk mR mJ =>
  cases DML with | mk lR lJ =>
  cases rR with | mk r1 r2 =>
  cases rJ with | mk j1 j2 =>
  cases mR with | mk m1 m2 =>
  cases mJ with | mk n1 n2 =>
  cases lR with | mk k1 k2 =>
  cases lJ with | mk q1 q2 =>
  cases Lam with | mk la lb lc ld =>
  cases M with | mk ma mb mc md =>
  simp [obstruction, vsub, vadd, Mat2.apply] at hR hJ ⊢
  constructor <;> grind

/-- The affine repair composes, given the obstruction composition law
as an explicit hypothesis. -/
theorem repair_comp (Lam M : Mat2) (DL DM DML : DerivData) (t : Vec2)
    (hO : obstruction DML = vadd (obstruction DM) (Mat2.apply M (obstruction DL))) :
    repair M DM (repair Lam DL t) = repair (Mat2.mul M Lam) DML t := by
  cases DL with | mk rR rJ =>
  cases DM with | mk mR mJ =>
  cases DML with | mk lR lJ =>
  cases rR with | mk r1 r2 =>
  cases rJ with | mk j1 j2 =>
  cases mR with | mk m1 m2 =>
  cases mJ with | mk n1 n2 =>
  cases lR with | mk k1 k2 =>
  cases lJ with | mk q1 q2 =>
  cases t with | mk t1 t2 =>
  cases Lam with | mk la lb lc ld =>
  cases M with | mk ma mb mc md =>
  simp [repair, obstruction, vsub, vadd, Mat2.apply, Mat2.mul] at hO ⊢
  constructor <;> grind

/-! ## Concrete rational instances (drafted decide proofs; compilation owed) -/

/-- Shear counterexample data: `R = (1, 0)`, `J = (0, 0)`, so
`O = (1, 0)` and the ordinary-lift defect at `psi = 1` is `O_1 / 2`. -/
def shearData : DerivData where
  R := ⟨1, 0⟩
  J := ⟨0, 0⟩

theorem shear_obstruction : obstruction shearData = ⟨1, 0⟩ := by decide

theorem shear_defect : (obstruction shearData).fst / 2 = 1 / 2 := by decide

/-- With the structure-trace definition, the same shear has
`t'_1 = -1`: for `t = (0, 0)`, `T_Lambda t = Lambda * t - O = -O`
(here at the identity matrix, since `t = 0`). -/
theorem shear_defined_tprime :
    repair (⟨1, 0, 0, 1⟩ : Mat2) shearData ⟨0, 0⟩ = ⟨-1, 0⟩ := by decide

/-- TR-001 witness arithmetic (`v_2 = e^x d/dy`, `Lambda = diag(1, e^x)`):
`t_1 = 1`, `R_1 = 0`, `J_1 = 1`, hence the defined
`t'_1 = t_1 + J_1 - R_1 = 2` -- the value the walk's own TR-001
record reports. -/
theorem tr001_tprime : (1 : Rat) + 1 - 0 = 2 := by decide

/-- Constant frame changes have `R = J = 0`, hence `O = 0`: vanishing
of `O` -- not of `det Lambda - 1` -- is the operative condition for the
ordinary lift to intertwine. -/
theorem constant_obstruction_zero (D : DerivData) (hR : D.R = ⟨0, 0⟩) (hJ : D.J = ⟨0, 0⟩) :
    obstruction D = ⟨0, 0⟩ := by
  simp [obstruction, vsub, hR, hJ]

end FrameTransport
