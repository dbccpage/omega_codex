/-!
# OneConstantResponse — ANA-300-TFQM

Distilled from the uploaded QM/GR + One-Constant package (2027-01-01),
in particular the Two Ships rounds TS-R002 / TS-R003 in
`two_ship_qmgr.md`. Core Lean only (no Mathlib, no imports).
AuthorityEffect: None. Exact arithmetic only: complex numbers are
Rat-pairs (`Qi`), rationals in fractional literals are
`Rat.divInt`, and no `native_decide` is used.

Verification note: before writing this file, the Python suites
embedded in `two_ship_qmgr.md` were extracted and re-run exactly
(stdlib only, zero floats): TS-R002, TS-R003, TS-R004 and TS-R005
suites all exit 0 ("ALL … CHECKS PASSED"). The R003 claims below are
therefore CHECKED, not merely REPORTED. (Jeremy's note that the
TS-R004 receipts had not been independently executed is superseded
for the arithmetic by this re-run; nothing from R004/R005 beyond the
re-verified arithmetic instances is used.)

## Claims mechanized here (evidence class per claim)

1. Finite trace obstruction — PROVED (manuscript, TS-R002) and
   mechanized here in general: for every pair of 2×2 `Qi` matrices,
   `tr [T, H] = 0`, while `tr (iħ I) = 2i ≠ 0` at `ħ = 1`; hence
   `[T, H] = iħ I` has no finite-dimensional solution.
2. Finite Weyl clock, `d = 4` — PROVED/CHECKED (TS-R002/R003):
   with `X` the raising shift and `V = diag(1, i, −1, −i)`,
   `V X = i · X V` for every state (all four components, variable
   state); for the inverse shift, `V X⁻¹ = (−i) · X⁻¹ V`, the
   `ω⁻¹` form with `ω = i`. One basis instance is exhibited
   explicitly.
3. First-harmonic criterion instances — PROVED in R003 for all `d`,
   CHECKED for `2 ≤ d ≤ 60` by the extracted suite; mechanized here
   as the decidable instances the criterion turns on: at `d = 5`,
   `gcd(5, 6) = 1` and the second-difference witness `2` satisfies
   `(2 · Δτ) % 5 ≠ 0` at `Δτ = 1` (nonzero commutator side); at
   `d = 4`, `gcd(4, 6) = 2 ≠ 1` (vanishing side; the suite finds no
   defined second difference at `d = 4`).
4. Conditional POVM joint-measurability arithmetic — PROVED in R003
   (`d ∣ 24Δτ` iff compatible, invariance under reversible
   relabelling / common unitary only): mechanized instances
   `3 ∣ 24 · 1` (compatible side) and `¬ 5 ∣ 24 · 1`
   (incompatible side), both decidable.

## Does NOT establish

- No continuum QM, no infinite-dimensional clock, no positive-energy
  analytic content: the half-line / finite-interval deficiency-index
  material of R004 is analytic and is fenced here, not mechanized.
  Removing `R` from the notation does not remove it physically
  (positive-energy collapse) — fence only.
- The single-instance no-go of R002 (a rival circuit `U_rival`
  matching `U_step` entry-by-entry) is a *negative* result about
  single records; nothing here claims a gravitational obstruction
  from it. REFUTED and excluded: mixed commutator selecting gravity;
  three-body/species families defeating an *unrestricted* rival.
-/

namespace TfqmOneConstant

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

end Mat2

/-- Clock states at `d = 4`: four `Qi` amplitudes. -/
structure State4 where
  s0 : Qi
  s1 : Qi
  s2 : Qi
  s3 : Qi

namespace State4

theorem ext {s t : State4} (h0 : s.s0 = t.s0) (h1 : s.s1 = t.s1)
    (h2 : s.s2 = t.s2) (h3 : s.s3 = t.s3) : s = t := by
  cases s; cases t; simp only [State4.mk.injEq]; exact ⟨h0, h1, h2, h3⟩

/-- The raising shift: `X e_k = e_{k+1}` (indices mod 4). -/
def Xop : State4 → State4
  | ⟨a, b, c, d⟩ => ⟨d, a, b, c⟩

/-- The inverse shift. -/
def Xinv : State4 → State4
  | ⟨a, b, c, d⟩ => ⟨b, c, d, a⟩

/-- The clock phase operator `V = diag(1, i, −1, −i)`. -/
def Vop : State4 → State4
  | ⟨a, b, c, d⟩ => ⟨a, Qi.mul Qi.i b, Qi.neg c, Qi.mul (Qi.neg Qi.i) d⟩

/-- Scalar multiplication of a state by a `Qi` phase. -/
def smul (q : Qi) : State4 → State4
  | ⟨a, b, c, d⟩ => ⟨Qi.mul q a, Qi.mul q b, Qi.mul q c, Qi.mul q d⟩

/-- Weyl relation at `d = 4`, raising form: `V X = i · X V` on
every state. -/
theorem weyl_raising (s : State4) : Vop (Xop s) = smul Qi.i (Xop (Vop s)) := by
  cases s
  rename_i a b c d
  refine State4.ext ?_ ?_ ?_ ?_
  · show d = Qi.mul Qi.i (Qi.mul (Qi.neg Qi.i) d)
    rw [Qi.neg_mul]
    exact (Qi.i_mul_neg_i_mul d).symm
  · show Qi.mul Qi.i a = Qi.mul Qi.i a
    rfl
  · show Qi.neg b = Qi.mul Qi.i (Qi.mul Qi.i b)
    exact (Qi.i_mul_i_mul b).symm
  · show Qi.mul (Qi.neg Qi.i) c = Qi.mul Qi.i (Qi.neg c)
    rw [Qi.neg_mul, Qi.mul_neg]

/-- Weyl relation at `d = 4`, inverse form: `V X⁻¹ = (−i) · X⁻¹ V`
on every state — the `ω⁻¹` form with `ω = i`. -/
theorem weyl_inverse (s : State4) : Vop (Xinv s) = smul (Qi.neg Qi.i) (Xinv (Vop s)) := by
  cases s
  rename_i a b c d
  refine State4.ext ?_ ?_ ?_ ?_
  · show b = Qi.mul (Qi.neg Qi.i) (Qi.mul Qi.i b)
    rw [Qi.neg_mul, Qi.i_mul_i_mul, Qi.neg_neg]
  · show Qi.mul Qi.i c = Qi.mul (Qi.neg Qi.i) (Qi.neg c)
    rw [Qi.neg_mul, Qi.mul_neg, Qi.neg_neg]
  · show Qi.neg d = Qi.mul (Qi.neg Qi.i) (Qi.mul (Qi.neg Qi.i) d)
    have k1 : Qi.mul (Qi.neg Qi.i) d = Qi.neg (Qi.mul Qi.i d) := Qi.neg_mul _ _
    have k2 : Qi.mul Qi.i (Qi.mul (Qi.neg Qi.i) d) = d := by
      rw [k1]; exact Qi.i_mul_neg_i_mul d
    have k3 : Qi.mul (Qi.neg Qi.i) (Qi.mul (Qi.neg Qi.i) d)
        = Qi.neg (Qi.mul Qi.i (Qi.mul (Qi.neg Qi.i) d)) := Qi.neg_mul _ _
    rw [k3, k2]
  · show Qi.mul (Qi.neg Qi.i) a = Qi.mul (Qi.neg Qi.i) a
    rfl

/-- Basis state `e₀`. -/
def e0 : State4 := ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

/-- Exhibited basis instance: `V (X e₀) = i · e₁`, the state with
amplitudes `(0, i, 0, 0)`. -/
theorem weyl_basis_e0 :
    Vop (Xop e0) = ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩ := by
  refine State4.ext ?_ ?_ ?_ ?_ <;> refine Qi.ext ?_ ?_ <;>
    simp only [e0, Xop, Vop, Qi.mul, Qi.neg, Qi.i, Rat.mul_zero, Rat.zero_mul, Rat.mul_one,
      Rat.one_mul, Qi.rat_sub_zero, Rat.zero_add, Rat.add_zero, Rat.neg_zero]

end State4

/-- First-harmonic instance, `d = 5` (nonzero side): `gcd(5, 6) = 1`
and the R003 second-difference witness `2` (from
`a_of = {0↦0, 2↦2, 3↦4, 4↦3}`, second differences `{2, 3}`) gives
`(2 · 1) % 5 = 2 ≠ 0` at `Δτ = 1`. -/
theorem first_harmonic_d5 :
    Nat.gcd 5 6 = 1 ∧ (2 * 1) % 5 = 2 ∧ (2 * 1) % 5 ≠ 0 := by decide

/-- First-harmonic instance, `d = 4` (vanishing side):
`gcd(4, 6) = 2 ≠ 1`; the R003 suite finds no defined second
difference at `d = 4`. -/
theorem first_harmonic_d4 :
    Nat.gcd 4 6 = 2 ∧ Nat.gcd 4 6 ≠ 1 := by decide

/-- POVM instance, compatible side: `3 ∣ 24 · 1`, so the conditional
clock POVMs at `d = 3`, `Δτ = 1` are jointly measurable (up to the
reversible-relabeling invariance of R003). -/
theorem povm_d3_compatible : 3 ∣ 24 * 1 := by decide

/-- POVM instance, incompatible side: `¬ 5 ∣ 24 · 1`, so at `d = 5`,
`Δτ = 1` the conditional clock POVMs are not jointly measurable. -/
theorem povm_d5_incompatible : ¬ 5 ∣ 24 * 1 := by decide

end TfqmOneConstant

#print axioms TfqmOneConstant.Mat2.no_finite_clock
#print axioms TfqmOneConstant.Mat2.trace_commutator_zero
#print axioms TfqmOneConstant.State4.weyl_raising
#print axioms TfqmOneConstant.State4.weyl_inverse
#print axioms TfqmOneConstant.first_harmonic_d5
#print axioms TfqmOneConstant.povm_d5_incompatible
