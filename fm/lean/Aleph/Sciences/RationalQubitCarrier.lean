import FiniteStateEffectReadout
import Std

/-!
# AlephExternal.Sciences.Physics.Quantum.RationalQubitCarrier

Moved verbatim from `fm/lean/Sciences/Physics/Quantum/RationalQubitCarrier.lean` (pin `abc966fa`) when the
`fm/lean/Sciences` folder was eliminated (no shims). Route: aleph-external-unresolved-bare-imports.
AuthorityEffect: None. Original sha256: b4ef8823543384d00fbb95723304e51dc482227c7600289cdc20d2ef5ace65b3
-/

/-! Two-by-two Hermitian forms over ordinary rationals, using the existing
Gaussian-rational matrix product and trace for the actual effect readout. -/

namespace OmegaCodex.Cosmos.RationalQubitCarrier

open WitnessedDifference.FiniteHermitianization WitnessedDifference.FiniteStateEffectReadout

/-- Evaluate an archived rational fraction in Lean's normalized rational carrier. -/
def scalar : Q → _root_.Rat :=
  Quotient.lift (fun a : RawRat => Rat.divInt a.num a.den)
    (fun a b h => (Rat.divInt_eq_divInt_iff (Int.ne_of_gt a.den_pos) (Int.ne_of_gt b.den_pos)).2 h)

def encode (r : _root_.Rat) : Q :=
  Q.mk ⟨r.num, r.den, Int.natCast_pos.mpr (Nat.pos_of_ne_zero r.den_nz)⟩

theorem scalar_encode (r : _root_.Rat) : scalar (encode r) = r := Rat.num_divInt_den r

theorem scalar_injective (p q : Q) : scalar p = scalar q → p = q := by
  induction p using Quotient.inductionOn with | _ a =>
    induction q using Quotient.inductionOn with | _ b =>
      intro eq
      apply Quotient.sound
      exact (Rat.divInt_eq_divInt_iff (Int.ne_of_gt a.den_pos) (Int.ne_of_gt b.den_pos)).1 eq

theorem encode_scalar (q : Q) : encode (scalar q) = q :=
  scalar_injective _ _ (scalar_encode _)

theorem scalar_zero : scalar (0 : Q) = 0 := by decide +kernel

theorem scalar_one : scalar (1 : Q) = 1 := by decide +kernel

theorem scalar_add (p q : Q) : scalar (p+q) = scalar p + scalar q := by
  induction p using Quotient.inductionOn with | _ a =>
    induction q using Quotient.inductionOn with | _ b =>
      change Rat.divInt (a.num*b.den+b.num*a.den) (a.den*b.den) =
        Rat.divInt a.num a.den + Rat.divInt b.num b.den
      rw [Rat.divInt_add_divInt a.num b.num (Int.ne_of_gt a.den_pos) (Int.ne_of_gt b.den_pos)]

theorem scalar_mul (p q : Q) : scalar (p*q) = scalar p * scalar q := by
  induction p using Quotient.inductionOn with | _ a =>
    induction q using Quotient.inductionOn with | _ b =>
      exact (Rat.divInt_mul_divInt a.num b.num).symm

theorem scalar_neg (p : Q) : scalar (-p) = -scalar p := by
  induction p using Quotient.inductionOn with | _ a => exact (Rat.neg_divInt a.num a.den).symm

theorem scalar_sub (p q : Q) : scalar (p-q) = scalar p - scalar q := by
  rw [Q.sub_eq_add_neg, scalar_add, scalar_neg, Rat.sub_eq_add_neg]

/-- Transfer division as used in the normalized Gram formula. -/
theorem scalar_div (p q : Q) : scalar (p/q) = scalar p / scalar q := by
  by_cases hq : q = 0
  · subst q
    rw [Q.div_def, Q.inv_zero, Q.mul_zero, scalar_zero]
    grind
  · have hn : scalar q ≠ 0 := fun h => hq (scalar_injective q 0 (h.trans scalar_zero.symm))
    have prod := congrArg scalar (Q.div_mul_cancel (a := p) hq)
    rw [scalar_mul] at prod
    grind

theorem scalar_nonnegative (q : Q) : 0 ≤ scalar q ↔ 0 ≤ q := by
  induction q using Quotient.inductionOn with | _ a =>
    change 0 ≤ Rat.divInt a.num a.den ↔ 0 * a.den ≤ a.num * 1
    rw [Rat.divInt_nonneg_iff_of_pos_right a.den_pos]
    simp

theorem scalar_le (p q : Q) : scalar p ≤ scalar q ↔ p ≤ q := by
  rw [Q.le_iff_sub_nonneg, ← scalar_nonnegative, scalar_sub]
  grind

structure Hermitian where
  a : _root_.Rat
  b : _root_.Rat
  x : _root_.Rat
  y : _root_.Rat
  deriving DecidableEq, Repr

/-- The lower off-diagonal entry is the conjugate of the upper one. -/
def matrix (h : Hermitian) : GMatrix2 :=
  ⟨⟨encode h.a, 0⟩, ⟨encode h.x, encode h.y⟩, ⟨encode h.x, -(encode h.y)⟩, ⟨encode h.b, 0⟩⟩

def quadratic (m : Hermitian) (u v w z : _root_.Rat) : _root_.Rat :=
  m.a*(u*u+v*v) + m.b*(w*w+z*z) + 2*(m.x*(u*w+v*z) + m.y*(v*w-u*z))

def Positive (m : Hermitian) : Prop := ∀ u v w z, 0 ≤ quadratic m u v w z

def complement (m : Hermitian) : Hermitian := ⟨1-m.a, 1-m.b, -m.x, -m.y⟩

structure Density where
  m : Hermitian
  positive : Positive m
  trace_one : m.a + m.b = 1

structure Effect where
  m : Hermitian
  positive : Positive m
  complement_positive : Positive (complement m)

def diag (a b : _root_.Rat) : Hermitian := ⟨a,b,0,0⟩

theorem square_nonnegative (v : _root_.Rat) : 0 ≤ v*v := by
  by_cases h : 0 ≤ v
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -v := by grind
    have hsq := Rat.mul_nonneg hn hn
    grind

theorem diag_positive (a b : _root_.Rat) (ha : 0 ≤ a) (hb : 0 ≤ b) : Positive (diag a b) := by
  intro u v w z
  have left := Rat.mul_nonneg ha (Rat.add_nonneg (square_nonnegative u) (square_nonnegative v))
  have right := Rat.mul_nonneg hb (Rat.add_nonneg (square_nonnegative w) (square_nonnegative z))
  dsimp [quadratic, diag]
  grind

def diagDensity (p : _root_.Rat) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Density :=
  ⟨diag (1-p) p, diag_positive _ _ (by grind) hp0, by dsimp [diag]; grind⟩

def diagEffect (r s : _root_.Rat) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : Effect :=
  ⟨diag r s, diag_positive r s hr0 hs0, by
    have h := diag_positive (1-r) (1-s) (by grind) (by grind)
    simpa [complement, diag] using h⟩

def read (d : Density) (e : Effect) : _root_.Rat :=
  scalar (mtrace (mmul (matrix d.m) (matrix e.m))).re

theorem read_formula (d : Density) (e : Effect) :
    read d e = d.m.a*e.m.a + d.m.b*e.m.b + 2*(d.m.x*e.m.x + d.m.y*e.m.y) := by
  simp only [read, matrix, mtrace, mmul, gadd, gmul, scalar_add, scalar_sub,
    scalar_neg, scalar_mul, scalar_encode, scalar_zero]
  grind

/-- For these Hermitian inputs the existing Gaussian trace has zero imaginary
coordinate, including when either off-diagonal entry is genuinely complex. -/
theorem trace_imaginary_zero (d : Density) (e : Effect) :
    (mtrace (mmul (matrix d.m) (matrix e.m))).im = 0 := by
  apply scalar_injective
  simp only [matrix, mtrace, mmul, gadd, gmul, scalar_add, scalar_neg,
    scalar_mul, scalar_encode, scalar_zero]
  grind

end OmegaCodex.Cosmos.RationalQubitCarrier
