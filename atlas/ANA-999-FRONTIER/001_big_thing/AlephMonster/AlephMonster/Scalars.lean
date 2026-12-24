/- RETIRED (PR #1285 remediation): superseded by Unit.lean (scalar line), Arithmetic.lean (Rat residues), EulerCore.lean (EulerTerm). The EulerTerm below is SUPERSEDED: it required only expS iPi = -1 (vacuously inhabited); EulerCore.EulerTerm requires exp_zero/exp_add/exp_iPi. Do not use this EulerTerm for new work. See MIGRATION_LEDGER.md. Retained compiled until Jeremy deletes this file. -/

/-
Scalars.lean — the scalar line, finite pre-analytic residue, and the
conditional (priced) Euler transport.

holds_on Terms: the `UnitalAlgebra` laws from Unit.lean, plus, for the
Euler statement only, an explicitly supplied `EulerTerm`.
Domain/codomain: scalars are `Rat`; the algebra carrier is arbitrary.
Does NOT establish: analytic `exp`, convergence of any series, `ℂ`, `π`,
or `i`. No complex numbers are imported and no derivation of Euler's
identity is claimed: the identity `expS iπ = -1` enters as a priced
hypothesis (a Term) and only its transport into the algebra is proved.
What is proved unconditionally is the finite residue: `-1 ≠ 1` in `Rat`,
`(-1) * (-1) = 1`, and uniqueness of additive inverses.
-/

import AlephMonster.Unit

namespace AlephMonster.Scalars

open AlephMonster

/-! ## Finite pre-analytic residue in `Rat` -/

/-- `-1 ≠ 1` in `Rat`: the two roots-of-unity values are distinct.
Finite exact check; no analysis. -/
theorem neg_one_ne_one_rat : (-1 : Rat) ≠ 1 := by decide

/-- `(-1) * (-1) = 1` in `Rat`, derived from core `Rat` lemmas
(`decide` does not reduce `Rat` multiplication of literals in core,
so the lemma route is used and stated). -/
theorem neg_one_mul_neg_one_rat : (-1 : Rat) * (-1) = 1 := by
  have h1 : (-1 : Rat) * (-1) = - (1 * (-1)) := by rw [Rat.neg_mul]
  rw [h1, Rat.one_mul, Rat.neg_neg]

/-- Additive inverses in `Rat` are unique.

holds_on Terms: core `Rat` additive group lemmas.
Does NOT establish: existence of inverses in any other structure. -/
theorem add_inv_unique_rat {a b c : Rat} (hb : a + b = 0) (hc : a + c = 0) :
    b = c := by
  have h : b = (-a + a) + b := by rw [Rat.neg_add_cancel, Rat.zero_add]
  rw [h, Rat.add_assoc, show -a + (a + b) = -a + 0 from by rw [hb],
    Rat.add_zero]
  have h2 : c = (-a + a) + c := by rw [Rat.neg_add_cancel, Rat.zero_add]
  rw [h2, Rat.add_assoc, show -a + (a + c) = -a + 0 from by rw [hc],
    Rat.add_zero]

/-- `Rat` has no zero divisors (derived from core inverse lemmas, since
core has no `Rat.mul_ne_zero`). Used by the rival-algebra invariant in
Rivals.lean.

holds_on Terms: core `Rat.inv_mul_cancel`.
Does NOT establish: anything about zero divisors in a general algebra —
Rivals.lean shows they can exist there. -/
theorem rat_mul_ne_zero {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  apply hb
  have h1 : a⁻¹ * (a * b) = 0 := by rw [h, Rat.mul_zero]
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel a ha, Rat.one_mul] at h1
  exact h1

/-! ## The scalar line is a commutative associative copy of `Rat` -/

/-- Scalar-line product law, derived from `smul_mul_smul` + unit law
(not assumed separately): `(a • 1) * (b • 1) = (a * b) • 1`.

holds_on Terms: `smul_mul_smul`, `mul_one`.
Does NOT establish: commutativity/associativity of `mul` off the
scalar line. -/
theorem scalar_line_mul {A : Type} (alg : UnitalAlgebra A) (a b : Rat) :
    alg.mul (alg.smul a alg.one) (alg.smul b alg.one) =
      alg.smul (a * b) alg.one := by
  rw [alg.smul_mul_smul, alg.mul_one]

/-- Scalar-line addition law: `(a • 1) + (b • 1) = (a + b) • 1`.

holds_on Terms: `smul_add_scalar`. -/
theorem scalar_line_add {A : Type} (alg : UnitalAlgebra A) (a b : Rat) :
    alg.add (alg.smul a alg.one) (alg.smul b alg.one) =
      alg.smul (a + b) alg.one :=
  (alg.smul_add_scalar a b alg.one).symm

/-- The scalar line is commutative under `mul`, even though `mul` in
general is not assumed commutative.

holds_on Terms: `scalar_line_mul` and `Rat.mul_comm`.
Does NOT establish: commutativity anywhere off the scalar line. -/
theorem scalar_line_mul_comm {A : Type} (alg : UnitalAlgebra A) (a b : Rat) :
    alg.mul (alg.smul a alg.one) (alg.smul b alg.one) =
      alg.mul (alg.smul b alg.one) (alg.smul a alg.one) := by
  rw [scalar_line_mul, scalar_line_mul, Rat.mul_comm]

/-- The scalar line is associative under `mul` (in fact this follows
from the ambient `mul_assoc` Term; stated separately because the
scalar-line copy of `Rat` is what later selection arguments use).

holds_on Terms: `scalar_line_mul` and `Rat.mul_assoc`. -/
theorem scalar_line_mul_assoc {A : Type} (alg : UnitalAlgebra A)
    (a b c : Rat) :
    alg.mul (alg.mul (alg.smul a alg.one) (alg.smul b alg.one))
        (alg.smul c alg.one) =
      alg.mul (alg.smul a alg.one)
        (alg.mul (alg.smul b alg.one) (alg.smul c alg.one)) := by
  rw [scalar_line_mul, scalar_line_mul, scalar_line_mul, scalar_line_mul,
    Rat.mul_assoc]

/-- The scalar line is closed under scalar action:
`a • (b • 1) = (a * b) • 1`.

holds_on Terms: `smul_smul`. -/
theorem scalar_line_smul {A : Type} (alg : UnitalAlgebra A) (a b : Rat) :
    alg.smul a (alg.smul b alg.one) = alg.smul (a * b) alg.one :=
  alg.smul_smul a b alg.one

/-! ## Conditional Euler transport (priced Term, not a derivation) -/

/-- A supplied Euler datum: a scalar exponential function, a scalar
element playing the role of `iπ`, and the identity `expS iπ = -1`,
all supplied as priced Terms.

Does NOT establish: that `expS` is the analytic exponential, that
`iπ` is `i` times `π`, or that the identity holds for any concrete
analytic objects. Those are analytic Terms this project does not
import, let alone derive. -/
structure EulerTerm where
  expS : Rat → Rat
  iPi : Rat
  exp_iPi : expS iPi = -1

/-- Conditional Euler transport: *given* an `EulerTerm`, its identity
transports into any unital algebra as `expS(iπ) • 1 + 1 = 0`.

holds_on Terms: the supplied `EulerTerm` (in particular
`expS iPi = -1`) and the algebra laws `smul_add_scalar`, `smul_one`,
`smul_zero_scalar`.
Does NOT establish: Euler's identity itself, analytic `exp`,
convergence, `ℂ`, `π`, or `i`. The analytic content is entirely in
the priced hypothesis; the theorem is the transport step only. -/
theorem euler_transport {A : Type} (alg : UnitalAlgebra A) (e : EulerTerm) :
    alg.add (alg.smul (e.expS e.iPi) alg.one) alg.one = alg.zero := by
  rw [e.exp_iPi]
  calc alg.add (alg.smul (-1) alg.one) alg.one
      = alg.add (alg.smul (-1) alg.one) (alg.smul 1 alg.one) := by
        rw [alg.smul_one]
    _ = alg.smul (-1 + 1) alg.one := (alg.smul_add_scalar (-1) 1 alg.one).symm
    _ = alg.smul 0 alg.one := by rw [Rat.neg_add_cancel]
    _ = alg.zero := alg.smul_zero_scalar alg.one

end AlephMonster.Scalars
