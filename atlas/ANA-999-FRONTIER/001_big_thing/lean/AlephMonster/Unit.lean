/-
Unit.lean — the price of admission: abstract unital algebra over
`Rat`, without associativity of multiplication.

holds_on Terms: exactly the fields of `UnitalAlgebra` below. Nothing
else is assumed: no `mul_assoc`, no commutativity of `mul`, no
distributivity of `mul` over `add`, no negation, no topology, no
completeness, no `ℂ`. Associativity is a separate priced extension
(`AssocUnitalAlgebra`), and a concrete non-associative,
non-commutative model below shows the base laws do not secretly
force either.
Domain/codomain: an arbitrary carrier type `A : Type` with the stated
operations; scalars are `Rat` (exact rationals, no floats anywhere).
Does NOT establish: existence of any particular algebra (in
particular not a Griess algebra or a Monster), finite-dimensionality,
simplicity, or any analytic structure. Conditional theorems name
their hypotheses.

Field audit (Cycle 1–2): every field is used in a named theorem in
this module — `add_comm` (zero_add, scalar_line_add_comm),
`add_assoc` (scalar_line_add_assoc), `add_zero`
(generatedZeroSeeded_empty), `mul_one`/`one_mul` (unit uniqueness,
scalar_line_mul), `smul_one` (map_smul_one_of_scalar_linear),
`smul_add_scalar` (generated_empty, scalar_line_add),
`smul_zero_scalar` (mul_zero derivation), `smul_smul`
(generated_empty, scalar_line_smul), `smul_mul_smul`
(scalar_line_mul, mul_zero derivation). Laws derivable from these
(`zero_add`, `mul_zero`, `zero_mul`, `smul_zero_elem`) are theorems,
not fields; `mul_assoc` was removed from the Pass-1 structure and
priced separately in `AssocUnitalAlgebra`.

Standalone restatement note: minimal abstract interface only.
Existing Aleph owners (ObservationalAdequacy, TransformationDescent,
Projection Obstruction) are cited in comments, not imported.
AuthorityEffect: None.
-/

import AlephMonster.Engine
import AlephMonster.Arithmetic

namespace AlephMonster

open AlephMonster.Engine

/-- A unital algebra over `Rat`, with exactly the laws used
downstream. Multiplication is *not* assumed associative or
commutative; the scalar line nevertheless is both
(`scalar_line_mul_comm`, `scalar_line_mul_assoc`).

The priced Terms (fields) are:
* additive commutative monoid laws for `add`/`zero` (`zero_add` is
  derived, not a field);
* two-sided unit laws for `mul`/`one` (`mul_zero`/`zero_mul` are
  derived, not fields);
* scalar compatibilities: `1 • x = x`, `(a + b) • x = a • x + b • x`,
  `0 • x = zero`, `a • (b • x) = (a * b) • x`, and the
  bilinearity-shaped law `(a • x) * (b • y) = (a * b) • (x * y)`,
  from which the scalar-line product law is derived, not assumed.

Does NOT include: `mul_assoc`, distributivity, negation/subtraction,
commutativity of `mul`, nontriviality (`zero ≠ one`), or any
dimension/simplicity/analytic data. -/
structure UnitalAlgebra (A : Type) where
  zero : A
  one : A
  add : A → A → A
  mul : A → A → A
  smul : Rat → A → A
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_zero : ∀ x, add x zero = x
  mul_one : ∀ x, mul x one = x
  one_mul : ∀ x, mul one x = x
  smul_one : ∀ x, smul 1 x = x
  smul_add_scalar : ∀ a b x, smul (a + b) x = add (smul a x) (smul b x)
  smul_zero_scalar : ∀ x, smul 0 x = zero
  smul_smul : ∀ a b x, smul a (smul b x) = smul (a * b) x
  smul_mul_smul : ∀ a b x y, mul (smul a x) (smul b y) = smul (a * b) (mul x y)

/-- The priced associativity extension: a unital algebra whose
multiplication is associative. Strictly stronger than
`UnitalAlgebra` (`nonAssoc_no_assoc_extension` below).

holds_on Terms: the `UnitalAlgebra` fields plus `mul_assoc`.
Does NOT include: commutativity of `mul`. -/
structure AssocUnitalAlgebra (A : Type) extends UnitalAlgebra A where
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)

namespace UnitalAlgebra

variable {A : Type} (alg : UnitalAlgebra A)

/-- `zero` is a left unit (derived from commutativity; not a field).

holds_on Terms: `add_comm`, `add_zero`. -/
theorem zero_add (x : A) : alg.add alg.zero x = x := by
  rw [alg.add_comm, alg.add_zero]

/-- `x * zero = zero` (derived from the scalar laws; not a field):
write `x = 1 • x` and `zero = 0 • one` and use `smul_mul_smul`.

holds_on Terms: `smul_one`, `smul_zero_scalar`, `smul_mul_smul`,
`mul_one`. -/
theorem mul_zero (x : A) : alg.mul x alg.zero = alg.zero := by
  calc alg.mul x alg.zero
      = alg.mul (alg.smul 1 x) (alg.smul 0 alg.one) := by
        rw [alg.smul_one, alg.smul_zero_scalar]
    _ = alg.smul (1 * 0) (alg.mul x alg.one) := alg.smul_mul_smul 1 0 x alg.one
    _ = alg.smul 0 x := by rw [alg.mul_one]; congr 1; exact Rat.one_mul 0
    _ = alg.zero := alg.smul_zero_scalar x

/-- `zero * x = zero` (derived; not a field).

holds_on Terms: `smul_one`, `smul_zero_scalar`, `smul_mul_smul`,
`one_mul`. -/
theorem zero_mul (x : A) : alg.mul alg.zero x = alg.zero := by
  calc alg.mul alg.zero x
      = alg.mul (alg.smul 0 alg.one) (alg.smul 1 x) := by
        rw [alg.smul_one, alg.smul_zero_scalar]
    _ = alg.smul (0 * 1) (alg.mul alg.one x) :=
        alg.smul_mul_smul 0 1 alg.one x
    _ = alg.smul 0 x := by rw [alg.one_mul]; congr 1; exact Rat.zero_mul 1
    _ = alg.zero := alg.smul_zero_scalar x

/-- `a • zero = zero` (derived; not a field).

holds_on Terms: `smul_zero_scalar`, `smul_smul`. -/
theorem smul_zero_elem (a : Rat) : alg.smul a alg.zero = alg.zero := by
  calc alg.smul a alg.zero
      = alg.smul a (alg.smul 0 alg.one) := by rw [alg.smul_zero_scalar]
    _ = alg.smul (a * 0) alg.one := alg.smul_smul a 0 alg.one
    _ = alg.smul 0 alg.one := by rw [Rat.mul_zero]
    _ = alg.zero := alg.smul_zero_scalar alg.one

/-- A unital algebra carrier is nonempty: it contains `one`. This is
the empty-carrier side of the empty-carrier/empty-generating-set
distinction.

holds_on Terms: the `one` field.
Does NOT establish: that the carrier has any element distinct from
`one`/`zero` (e.g. `zero` may equal `one` in a degenerate model; no
nontriviality law `zero ≠ one` is among the Terms). -/
theorem carrier_nonempty (alg : UnitalAlgebra A) : Nonempty A :=
  ⟨alg.one⟩

/-- The empty type admits no unital algebra structure at all: there
is no element available to serve as `one`. Contrast with an empty
*generating set* inside a nonempty carrier (see `generated_empty`
below), which yields the scalar line, not nothing.

holds_on Terms: none.
Does NOT establish: anything about nonempty carriers. -/
theorem empty_carrier_no_unital_algebra :
    ¬ Nonempty (UnitalAlgebra Empty) := by
  rintro ⟨alg⟩
  exact Empty.elim alg.one

/-- Unit uniqueness for a bare operation: two two-sided units for
the same `mul` are equal.

holds_on Terms: both two-sided unit laws, as hypotheses.
Does NOT establish: that a unit exists (Genesis.lean gives a finite
countermodel to automatic existence). -/
theorem unit_unique_op {mul : A → A → A} {e f : A}
    (he : (∀ x, mul e x = x) ∧ ∀ x, mul x e = x)
    (hf : (∀ x, mul f x = x) ∧ ∀ x, mul x f = x) : e = f := by
  have h1 : mul e f = f := he.1 f
  have h2 : mul e f = e := hf.2 e
  rw [h1] at h2
  exact h2.symm

/-- Any two-sided unit for `alg.mul` equals `alg.one`.

holds_on Terms: the unit laws in the structure plus the hypothesis
that `e` is a two-sided unit.
Does NOT establish: uniqueness of anything else (e.g. idempotents). -/
theorem eq_one_of_isUnit {e : A}
    (he : (∀ x, alg.mul e x = x) ∧ ∀ x, alg.mul x e = x) :
    e = alg.one :=
  unit_unique_op he ⟨alg.one_mul, alg.mul_one⟩

/-- A surjective multiplicative map sends unit to unit. Exact
hypotheses: `φ` preserves `mul` and is surjective.
Additivity/scalar-linearity are not needed for this conclusion and
are not assumed. No associativity is used.

holds_on Terms: `mul_pres`, `surj`, and both algebras' unit laws.
Does NOT establish: that `φ` preserves `zero`, `add`, or scalars. -/
theorem map_one_of_mul_pres_surj {B : Type}
    (algB : UnitalAlgebra B) (φ : A → B)
    (mul_pres : ∀ x y, φ (alg.mul x y) = algB.mul (φ x) (φ y))
    (surj : Function.Surjective φ) : φ alg.one = algB.one := by
  apply algB.eq_one_of_isUnit
  constructor
  · intro y
    obtain ⟨x, rfl⟩ := surj y
    rw [← mul_pres, alg.one_mul]
  · intro y
    obtain ⟨x, rfl⟩ := surj y
    rw [← mul_pres, alg.mul_one]

/-- Corollary for automorphisms (bijective multiplicative
self-maps): the unit is fixed. Only surjectivity + multiplicativity
are used.

holds_on Terms: as in `map_one_of_mul_pres_surj`.
Does NOT establish: that an automorphism fixes anything else. -/
theorem automorphism_fixes_one (φ : A → A)
    (mul_pres : ∀ x y, φ (alg.mul x y) = alg.mul (φ x) (φ y))
    (surj : Function.Surjective φ) : φ alg.one = alg.one :=
  alg.map_one_of_mul_pres_surj alg φ mul_pres surj

/-- If moreover `φ` is scalar-linear (extra priced hypothesis),
then it preserves the scalar line pointwise: `φ (a • 1) = a • 1`
for every rational `a`.

holds_on Terms: multiplicativity, surjectivity, and
scalar-linearity `smul_pres`.
Does NOT establish: pointwise fixing of any non-scalar element. -/
theorem map_smul_one_of_scalar_linear {B : Type}
    (algB : UnitalAlgebra B) (φ : A → B)
    (mul_pres : ∀ x y, φ (alg.mul x y) = algB.mul (φ x) (φ y))
    (surj : Function.Surjective φ)
    (smul_pres : ∀ (a : Rat) x, φ (alg.smul a x) = algB.smul a (φ x))
    (a : Rat) :
    φ (alg.smul a alg.one) = algB.smul a algB.one := by
  rw [smul_pres, alg.map_one_of_mul_pres_surj algB φ mul_pres surj]

/-! ## The scalar line

The scalar line is the *image* `{a • 1 | a : Rat}` of the scalar map
`scalarLine`. That image is always commutative and associative under
`mul` (and under `add`), even though the ambient multiplication is
assumed neither: the laws on the image come from `Rat`, transported
through `smul_mul_smul` / `smul_add_scalar`, not from any ambient law.

Image versus embedding: `scalarLine` is a scalar *embedding* (i.e.
injective, a genuine copy of `Rat`) only under the extra
nontriviality Term `zero ≠ one`, which is not a field of
`UnitalAlgebra`. Precisely,
`scalarLine_injective_iff : Function.Injective alg.scalarLine ↔
alg.zero ≠ alg.one`. Without nontriviality the image can collapse
to a point (`trivialAlgebra_scalarLine_not_injective` below), so no
unconditional "copy of `Rat`" is claimed. -/

/-- The scalar map `a ↦ a • 1`. Its image is the scalar line; it is
an embedding only under nontriviality (`zero ≠ one`), see
`scalarLine_injective_iff`.

holds_on Terms: none; definition. -/
def scalarLine : Rat → A :=
  fun a => alg.smul a alg.one

/-- Scalar-line product law, derived from `smul_mul_smul` + unit law
(not assumed separately): `(a • 1) * (b • 1) = (a * b) • 1`.

holds_on Terms: `smul_mul_smul`, `mul_one`.
Does NOT establish: commutativity/associativity of `mul` off the
scalar line. -/
theorem scalar_line_mul (a b : Rat) :
    alg.mul (alg.smul a alg.one) (alg.smul b alg.one) =
      alg.smul (a * b) alg.one := by
  rw [alg.smul_mul_smul, alg.mul_one]

/-- Scalar-line addition law: `(a • 1) + (b • 1) = (a + b) • 1`.

holds_on Terms: `smul_add_scalar`. -/
theorem scalar_line_add (a b : Rat) :
    alg.add (alg.smul a alg.one) (alg.smul b alg.one) =
      alg.smul (a + b) alg.one :=
  (alg.smul_add_scalar a b alg.one).symm

/-- The scalar line is commutative under `mul`, even though `mul`
in general is not assumed commutative.

holds_on Terms: `scalar_line_mul` and `Rat.mul_comm`.
Does NOT establish: commutativity anywhere off the scalar line. -/
theorem scalar_line_mul_comm (a b : Rat) :
    alg.mul (alg.smul a alg.one) (alg.smul b alg.one) =
      alg.mul (alg.smul b alg.one) (alg.smul a alg.one) := by
  rw [alg.scalar_line_mul, alg.scalar_line_mul, Rat.mul_comm]

/-- The scalar line is associative under `mul`. In Cycle 1–2 this
is genuinely derived from `Rat.mul_assoc` through
`scalar_line_mul`: the ambient algebra has no `mul_assoc` field to
borrow.

holds_on Terms: `scalar_line_mul` and `Rat.mul_assoc`.
Does NOT establish: associativity anywhere off the scalar line
(false in general; see `nonAssocNonComm_not_assoc`). -/
theorem scalar_line_mul_assoc (a b c : Rat) :
    alg.mul (alg.mul (alg.smul a alg.one) (alg.smul b alg.one))
        (alg.smul c alg.one) =
      alg.mul (alg.smul a alg.one)
        (alg.mul (alg.smul b alg.one) (alg.smul c alg.one)) := by
  rw [alg.scalar_line_mul, alg.scalar_line_mul, alg.scalar_line_mul,
    alg.scalar_line_mul, Rat.mul_assoc]

/-- The scalar line is commutative under `add` (via the ambient
`add_comm` field).

holds_on Terms: `add_comm`. -/
theorem scalar_line_add_comm (a b : Rat) :
    alg.add (alg.smul a alg.one) (alg.smul b alg.one) =
      alg.add (alg.smul b alg.one) (alg.smul a alg.one) :=
  alg.add_comm _ _

/-- The scalar line is associative under `add` (via the ambient
`add_assoc` field).

holds_on Terms: `add_assoc`. -/
theorem scalar_line_add_assoc (a b c : Rat) :
    alg.add (alg.add (alg.smul a alg.one) (alg.smul b alg.one))
        (alg.smul c alg.one) =
      alg.add (alg.smul a alg.one)
        (alg.add (alg.smul b alg.one) (alg.smul c alg.one)) :=
  alg.add_assoc _ _ _

/-- The scalar line is closed under scalar action:
`a • (b • 1) = (a * b) • 1`.

holds_on Terms: `smul_smul`. -/
theorem scalar_line_smul (a b : Rat) :
    alg.smul a (alg.smul b alg.one) = alg.smul (a * b) alg.one :=
  alg.smul_smul a b alg.one

/-- The scalar line contains `zero` and `one` as `0 • 1` and
`1 • 1`: the price of admission includes both.

holds_on Terms: `smul_zero_scalar`, `smul_one`. -/
theorem scalar_line_zero_one :
    alg.smul 0 alg.one = alg.zero ∧ alg.smul 1 alg.one = alg.one :=
  ⟨alg.smul_zero_scalar alg.one, alg.smul_one alg.one⟩

/-- `scalarLine 0 = zero`.

holds_on Terms: `smul_zero_scalar`. -/
theorem scalarLine_zero : alg.scalarLine 0 = alg.zero :=
  alg.smul_zero_scalar alg.one

/-- `scalarLine 1 = one`.

holds_on Terms: `smul_one`. -/
theorem scalarLine_one : alg.scalarLine 1 = alg.one :=
  alg.smul_one alg.one

/-- Nontriviality makes the scalar map an embedding: if
`zero ≠ one` then `a ↦ a • 1` is injective.

Proof: if `a • 1 = b • 1` with `a ≠ b`, add `(-b) • 1` to both
sides (scalar-line elements have additive inverses on the line,
even though the ambient algebra prices no negation) to get
`(a - b) • 1 = zero` via `scalar_line_add`; then scale by
`(a - b)⁻¹` (core `Rat.inv_mul_cancel`, `a - b ≠ 0`) using
`smul_smul` and `smul_zero_elem` to get `one = zero`,
contradicting nontriviality.

holds_on Terms: `smul_add_scalar` (via `scalar_line_add`),
`smul_smul`, `smul_zero_scalar` (via `smul_zero_elem`), `smul_one`,
plus the hypothesis `zero ≠ one` and core `Rat` inverse laws.
Does NOT establish: injectivity without nontriviality (false; see
`trivialAlgebra_scalarLine_not_injective`), nor that the scalar
image is proper in the carrier. -/
theorem scalarLine_injective_of_zero_ne_one
    (h : alg.zero ≠ alg.one) : Function.Injective alg.scalarLine := by
  intro a b hab
  by_cases hab' : a = b
  · exact hab'
  · exfalso
    -- `hab : a • 1 = b • 1`, unfolded from `scalarLine`.
    have hab'' : alg.smul a alg.one = alg.smul b alg.one := hab
    have hdiff : alg.smul (a - b) alg.one = alg.zero := by
      have key : alg.add (alg.smul a alg.one) (alg.smul (-b) alg.one) =
          alg.add (alg.smul b alg.one) (alg.smul (-b) alg.one) := by
        rw [hab'']
      rw [alg.scalar_line_add, alg.scalar_line_add] at key
      have h1 : a + -b = a - b := by grind
      have h2 : b + -b = 0 := Rat.add_neg_cancel b
      rw [h1, h2] at key
      rw [key]
      exact alg.smul_zero_scalar alg.one
    have hdne : a - b ≠ 0 := by grind
    have hone : alg.one = alg.zero := by
      calc alg.one = alg.smul 1 alg.one := (alg.smul_one alg.one).symm
        _ = alg.smul ((a - b)⁻¹ * (a - b)) alg.one := by
            rw [Rat.inv_mul_cancel (a - b) hdne]
        _ = alg.smul (a - b)⁻¹ (alg.smul (a - b) alg.one) :=
            (alg.smul_smul (a - b)⁻¹ (a - b) alg.one).symm
        _ = alg.smul (a - b)⁻¹ alg.zero := by rw [hdiff]
        _ = alg.zero := alg.smul_zero_elem _
    exact h hone.symm

/-- Converse: if the scalar map is injective then the algebra is
nontrivial, since `scalarLine 0 = zero` and `scalarLine 1 = one`
while `(0 : Rat) ≠ 1`.

holds_on Terms: `smul_zero_scalar`, `smul_one`, plus the
injectivity hypothesis.
Does NOT establish: anything about non-scalar elements. -/
theorem zero_ne_one_of_scalarLine_injective
    (h : Function.Injective alg.scalarLine) : alg.zero ≠ alg.one := by
  intro hzo
  have h01 : (0 : Rat) = 1 := by
    apply h
    rw [alg.scalarLine_zero, alg.scalarLine_one, hzo]
  exact absurd h01 (by decide)

/-- The scalar map is an embedding iff the algebra is nontrivial:
`Function.Injective alg.scalarLine ↔ alg.zero ≠ alg.one`. The
scalar *image* (with its commutative, associative laws above)
exists unconditionally; the *embedding* costs exactly the
nontriviality Term.

holds_on Terms: as in `scalarLine_injective_of_zero_ne_one` and
`zero_ne_one_of_scalarLine_injective`.
Does NOT establish: nontriviality of any particular algebra, or
properness of the scalar image. -/
theorem scalarLine_injective_iff :
    Function.Injective alg.scalarLine ↔ alg.zero ≠ alg.one :=
  ⟨alg.zero_ne_one_of_scalarLine_injective,
   alg.scalarLine_injective_of_zero_ne_one⟩

/-! ## Subalgebra generated by a set, as a Galois closure

Chosen notion (stated, defensible, unital): the smallest predicate
containing the generators and the whole scalar line `{a • 1}`
(hence `zero = 0 • 1` and `one = 1 • 1`), closed under `add`,
`mul`, and `smul`. Sets are predicates `A → Prop` (core Lean; no
Mathlib `Set` API is imported). Generation is an Engine Tier-2
closure operator: inflationary, monotone, idempotent, hence a
Galois pair between predicates and closed predicates. -/

/-- Inductive closure defining the unital subalgebra generated by
`S`: generators, the scalar line, and closure under the
operations. -/
inductive Generated (S : A → Prop) : A → Prop where
  | of_mem {x : A} : S x → Generated S x
  | scalar (a : Rat) : Generated S (alg.smul a alg.one)
  | add {x y : A} : Generated S x → Generated S y →
      Generated S (alg.add x y)
  | mul {x y : A} : Generated S x → Generated S y →
      Generated S (alg.mul x y)
  | smul (a : Rat) {x : A} : Generated S x → Generated S (alg.smul a x)

/-- Generation is monotone: enlarging the generating set enlarges
the generated subalgebra.

holds_on Terms: the inductive definition.
Does NOT establish: strict enlargement (adding an already-generated
element changes nothing; that is idempotence below). -/
theorem generated_mono {S T : A → Prop} (h : ∀ x, S x → T x)
    {x : A} (hx : Generated alg S x) : Generated alg T x := by
  induction hx with
  | of_mem hx => exact Generated.of_mem (h _ hx)
  | scalar a => exact Generated.scalar a
  | add _ _ ihx ihy => exact Generated.add ihx ihy
  | mul _ _ ihx ihy => exact Generated.mul ihx ihy
  | smul a _ ihx => exact Generated.smul a ihx

/-- Generation is idempotent: generating from the generated
subalgebra adds nothing. Together with inflationarity
(`Generated.of_mem`) and monotonicity, this is the Tier-2 closure
structure.

holds_on Terms: the inductive definition.
Does NOT establish: that `Generated alg S` is a subalgebra in any
richer sense (e.g. closed under negation — there is no negation). -/
theorem generated_idempotent (S : A → Prop) (x : A) :
    Generated alg (Generated alg S) x ↔ Generated alg S x := by
  constructor
  · intro h
    induction h with
    | of_mem hx => exact hx
    | scalar a => exact Generated.scalar a
    | add _ _ ihx ihy => exact Generated.add ihx ihy
    | mul _ _ ihx ihy => exact Generated.mul ihx ihy
    | smul a _ ihx => exact Generated.smul a ihx
  · exact Generated.of_mem

/-- Engine Tier-2 instance: generation is a closure operator on
predicates over `A`.

holds_on Terms: `Generated.of_mem`, `generated_mono`,
`generated_idempotent`.
Does NOT establish: lattice structure on closed predicates beyond
the Galois pair below. -/
def generatedClosureOp : ClosureOp A where
  cl S := Generated alg S
  inflationary _ _ hx := Generated.of_mem hx
  monotone h _ hx := alg.generated_mono h hx
  idempotent S x := alg.generated_idempotent S x

/-- Engine Tier-2 instance: generation is a Galois pair between
predicates (base) and generated-closed predicates (upper):
`lift` generates, `forget` includes.

holds_on Terms: `generatedClosureOp` and
`Engine.ClosureOp.toGaloisPair`.
Does NOT establish: that every closed predicate is generated by a
small set, or any cardinality bound. -/
def generatedGaloisPair :
    GaloisPair (A → Prop) {S : A → Prop // (alg.generatedClosureOp).IsClosed S} :=
  alg.generatedClosureOp.toGaloisPair

/-- The subalgebra generated by the empty generating set is exactly
the scalar unit line `{a • 1}`. "Generated by nothing" in the
unital sense is not nothing and not merely `{zero}`: the unit
clause contributes the whole scalar line. This is the price of
admission made concrete.

holds_on Terms: the `UnitalAlgebra` laws, in particular
`smul_add_scalar`, `smul_smul`, `smul_mul_smul`, `mul_one`. No
associativity of `mul` is used.
Does NOT establish: that the scalar line is distinct from `{zero}`
or from the whole carrier; that depends on the model (no
nontriviality or dimension Term is assumed). -/
theorem generated_empty (x : A) :
    Generated alg (fun _ => False) x ↔
      ∃ a : Rat, x = alg.smul a alg.one := by
  constructor
  · intro h
    induction h with
    | of_mem hx => exact False.elim hx
    | scalar a => exact ⟨a, rfl⟩
    | add _ _ ihx ihy =>
        obtain ⟨a, rfl⟩ := ihx
        obtain ⟨b, rfl⟩ := ihy
        exact ⟨a + b, (alg.smul_add_scalar a b alg.one).symm⟩
    | mul _ _ ihx ihy =>
        obtain ⟨a, rfl⟩ := ihx
        obtain ⟨b, rfl⟩ := ihy
        exact ⟨a * b, alg.scalar_line_mul a b⟩
    | smul a _ ihx =>
        obtain ⟨b, rfl⟩ := ihx
        exact ⟨a * b, alg.smul_smul a b alg.one⟩
  · rintro ⟨a, rfl⟩
    exact Generated.scalar a

/-- Nonunital contrast, variant 1: keep a `zero` clause and closure
under `add`/`mul`/`smul`, but drop the scalar-line (unit) clause.
This is the zero-seeded closure. -/
inductive GeneratedZeroSeeded (S : A → Prop) : A → Prop where
  | of_mem {x : A} : S x → GeneratedZeroSeeded S x
  | zero : GeneratedZeroSeeded S alg.zero
  | add {x y : A} : GeneratedZeroSeeded S x → GeneratedZeroSeeded S y →
      GeneratedZeroSeeded S (alg.add x y)
  | mul {x y : A} : GeneratedZeroSeeded S x → GeneratedZeroSeeded S y →
      GeneratedZeroSeeded S (alg.mul x y)
  | smul (a : Rat) {x : A} : GeneratedZeroSeeded S x →
      GeneratedZeroSeeded S (alg.smul a x)

/-- Without the unit/scalar-line clause, the empty generating set
generates only `{zero}` (zero-seeded variant). The gap between this
and `generated_empty` is exactly what the unit clause buys.

holds_on Terms: `add_zero`, derived `zero_mul` and
`smul_zero_elem`.
Does NOT establish: that `{zero}` is proper in any given model. -/
theorem generatedZeroSeeded_empty (x : A) :
    GeneratedZeroSeeded alg (fun _ => False) x ↔ x = alg.zero := by
  constructor
  · intro h
    induction h with
    | of_mem hx => exact False.elim hx
    | zero => rfl
    | add _ _ ihx ihy => rw [ihx, ihy, alg.add_zero]
    | mul _ _ ihx _ => rw [ihx, alg.zero_mul]
    | smul a _ ihx => rw [ihx, alg.smul_zero_elem]
  · intro h
    rw [h]
    exact GeneratedZeroSeeded.zero

/-- Zero-seeded generation is also a Tier-2 closure operator.

holds_on Terms: the inductive definition.
Does NOT establish: unitality of the closure (it has no unit clause;
that is the point of the contrast). -/
def generatedZeroSeededClosureOp : ClosureOp A where
  cl S := GeneratedZeroSeeded alg S
  inflationary _ _ hx := GeneratedZeroSeeded.of_mem hx
  monotone h _ hx := by
    induction hx with
    | of_mem hx => exact GeneratedZeroSeeded.of_mem (h _ hx)
    | zero => exact GeneratedZeroSeeded.zero
    | add _ _ ihx ihy => exact GeneratedZeroSeeded.add ihx ihy
    | mul _ _ ihx ihy => exact GeneratedZeroSeeded.mul ihx ihy
    | smul a _ ihx => exact GeneratedZeroSeeded.smul a ihx
  idempotent S x := by
    constructor
    · intro h
      induction h with
      | of_mem hx => exact hx
      | zero => exact GeneratedZeroSeeded.zero
      | add _ _ ihx ihy => exact GeneratedZeroSeeded.add ihx ihy
      | mul _ _ ihx ihy => exact GeneratedZeroSeeded.mul ihx ihy
      | smul a _ ihx => exact GeneratedZeroSeeded.smul a ihx
    · exact GeneratedZeroSeeded.of_mem

/-- Nonunital contrast, variant 2: no seed clause at all — only
generators and closure. -/
inductive GeneratedBare (S : A → Prop) : A → Prop where
  | of_mem {x : A} : S x → GeneratedBare S x
  | add {x y : A} : GeneratedBare S x → GeneratedBare S y →
      GeneratedBare S (alg.add x y)
  | mul {x y : A} : GeneratedBare S x → GeneratedBare S y →
      GeneratedBare S (alg.mul x y)
  | smul (a : Rat) {x : A} : GeneratedBare S x →
      GeneratedBare S (alg.smul a x)

/-- With no seed clause, the empty generating set generates the
empty predicate: closure alone creates nothing.

holds_on Terms: none beyond the inductive definition.
Does NOT establish: that the bare closure is a subalgebra in any
unital sense — it is not, which is the point. -/
theorem generatedBare_empty (x : A) :
    ¬ GeneratedBare alg (fun _ => False) x := by
  intro h
  induction h with
  | of_mem hx => exact hx
  | add _ _ ihx _ => exact ihx
  | mul _ _ ihx _ => exact ihx
  | smul _ _ ihx => exact ihx

/-- Bare generation is also a Tier-2 closure operator — closure
laws alone do not create a unit; the seed clause is the priced
difference between the three variants.

holds_on Terms: the inductive definition.
Does NOT establish: any seed/unit content. -/
def generatedBareClosureOp : ClosureOp A where
  cl S := GeneratedBare alg S
  inflationary _ _ hx := GeneratedBare.of_mem hx
  monotone h _ hx := by
    induction hx with
    | of_mem hx => exact GeneratedBare.of_mem (h _ hx)
    | add _ _ ihx ihy => exact GeneratedBare.add ihx ihy
    | mul _ _ ihx ihy => exact GeneratedBare.mul ihx ihy
    | smul a _ ihx => exact GeneratedBare.smul a ihx
  idempotent S x := by
    constructor
    · intro h
      induction h with
      | of_mem hx => exact hx
      | add _ _ ihx ihy => exact GeneratedBare.add ihx ihy
      | mul _ _ ihx ihy => exact GeneratedBare.mul ihx ihy
      | smul a _ ihx => exact GeneratedBare.smul a ihx
    · exact GeneratedBare.of_mem

/-- The three-way empty split, packaged: bare closure of `∅` is
`∅`, zero-seeded closure of `∅` is `{zero}`, unital closure of `∅`
is the scalar line `{a • 1}`. What "generated by nothing" means is
exactly the seed clause one pays for.

holds_on Terms: the three empty-generation theorems above.
Does NOT establish: that the three results are distinct in a given
model (in the trivial algebra all three collapse; see
`trivialAlgebra`). -/
theorem generated_empty_three_way :
    (∀ x, ¬ GeneratedBare alg (fun _ => False) x) ∧
    (∀ x, GeneratedZeroSeeded alg (fun _ => False) x ↔ x = alg.zero) ∧
    (∀ x, Generated alg (fun _ => False) x ↔
      ∃ a : Rat, x = alg.smul a alg.one) :=
  ⟨alg.generatedBare_empty, alg.generatedZeroSeeded_empty,
    alg.generated_empty⟩

end UnitalAlgebra

/-! ## Models: the laws do not force more than they state -/

/-- IMPORTED carrier: `Rat` as a unital algebra over itself
(`smul` is multiplication). The scalar image is everything and the
scalar map is the identity (hence, in this model, an embedding:
its `zero ≠ one`).

holds_on Terms: host `Rat` ring lemmas (IMPORTED).
Does NOT establish: nontriviality of any other algebra. -/
def ratAlgebra : UnitalAlgebra Rat where
  zero := 0
  one := 1
  add := Rat.add
  mul := Rat.mul
  smul := Rat.mul
  add_comm := Rat.add_comm
  add_assoc := Rat.add_assoc
  add_zero := Rat.add_zero
  mul_one := Rat.mul_one
  one_mul := Rat.one_mul
  smul_one := Rat.one_mul
  smul_add_scalar a b x := Rat.add_mul a b x
  smul_zero_scalar := Rat.zero_mul
  smul_smul a b x := (Rat.mul_assoc a b x).symm
  smul_mul_smul a b x y :=
    Arithmetic.CommRing.mul_mul_mul_comm Arithmetic.commRingRat a x b y

/-- The trivial algebra on `Unit`: `zero = one`, scalar line
collapsed to a point. Shows nontriviality is genuinely extra data.

holds_on Terms: none; every law holds by cases on `Unit`.
Does NOT establish: anything about nontrivial algebras. -/
def trivialAlgebra : UnitalAlgebra Unit where
  zero := ()
  one := ()
  add _ _ := ()
  mul _ _ := ()
  smul _ _ := ()
  add_comm _ _ := rfl
  add_assoc _ _ _ := rfl
  add_zero x := by cases x; rfl
  mul_one x := by cases x; rfl
  one_mul x := by cases x; rfl
  smul_one x := by cases x; rfl
  smul_add_scalar _ _ x := by cases x; rfl
  smul_zero_scalar x := by cases x; rfl
  smul_smul _ _ x := by cases x; rfl
  smul_mul_smul _ _ _ _ := rfl

/-- Engine instance: in the trivial algebra the scalar map
collapses `0` and `1` — its residual is nonempty. Scalar-line
faithfulness is not forced by the algebra laws.

holds_on Terms: none; explicit model.
Does NOT establish: collapse in any nontrivial algebra. -/
theorem trivialAlgebra_scalarLine_residual :
    Residual trivialAlgebra.scalarLine 0 1 :=
  ⟨rfl, by decide⟩

/-- Negative control for `scalarLine_injective_iff`: the trivial
algebra has `zero = one`, and its scalar map is not injective.
So the nontriviality hypothesis in
`scalarLine_injective_of_zero_ne_one` cannot be dropped: the
scalar image always exists, the scalar embedding does not.

holds_on Terms: none; explicit model.
Does NOT establish: non-injectivity in any nontrivial algebra
(the opposite holds there, by the iff). -/
theorem trivialAlgebra_scalarLine_not_injective :
    trivialAlgebra.zero = trivialAlgebra.one ∧
    ¬ Function.Injective trivialAlgebra.scalarLine := by
  refine ⟨rfl, ?_⟩
  intro hinj
  have h01 : (0 : Rat) = 1 := hinj rfl
  exact absurd h01 (by decide)

/-- Engine instance: in `ratAlgebra` the scalar map is the
identity, so its residual is empty.

holds_on Terms: host `Rat` (IMPORTED).
Does NOT establish: faithfulness of the scalar line in a general
algebra (false; see `trivialAlgebra_scalarLine_residual`). -/
theorem ratAlgebra_scalarLine_no_residual (a b : Rat) :
    ¬ Residual ratAlgebra.scalarLine a b := by
  intro h
  apply h.2
  have h1 : ratAlgebra.scalarLine a = a := Rat.mul_one a
  have h2 : ratAlgebra.scalarLine b = b := Rat.mul_one b
  have hEq := h.1
  rw [h1, h2] at hEq
  exact hEq

/-- A concrete non-associative, non-commutative unital algebra:
carrier `Rat × Rat × Rat`, componentwise `add`/`smul`, and
`(a,b,c) * (d,e,f) = (a*d, a*e + b*d + b*f, a*f + c*d + b*e)`
(basis `1, u, v` with `u*u = v`, `u*v = u`, `v*u = 0`, `v*v = 0`).
Its scalar line is still commutative and associative by the general
theorems; the ambient multiplication is neither.

holds_on Terms: host `Rat` ring identities (IMPORTED), checked by
`grind` componentwise.
Does NOT establish: simplicity, finite-dimensionality in any formal
sense, or any Griess/Monster structure. -/
def nonAssocNonCommAlg : UnitalAlgebra (Rat × Rat × Rat) where
  zero := (0, 0, 0)
  one := (1, 0, 0)
  add x y := (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)
  mul x y := (x.1 * y.1,
    x.1 * y.2.1 + x.2.1 * y.1 + x.2.1 * y.2.2,
    x.1 * y.2.2 + x.2.2 * y.1 + x.2.1 * y.2.1)
  smul a x := (a * x.1, a * x.2.1, a * x.2.2)
  add_comm x y := by
    obtain ⟨a, b, c⟩ := x
    obtain ⟨d, e, f⟩ := y
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> grind
  add_assoc x y z := by
    obtain ⟨a, b, c⟩ := x
    obtain ⟨d, e, f⟩ := y
    obtain ⟨g, h, i⟩ := z
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> grind
  add_zero x := by
    obtain ⟨a, b, c⟩ := x
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> grind
  mul_one x := by
    obtain ⟨a, b, c⟩ := x
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> grind
  one_mul x := by
    obtain ⟨a, b, c⟩ := x
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> grind
  smul_one x := by
    obtain ⟨a, b, c⟩ := x
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> grind
  smul_add_scalar a b x := by
    obtain ⟨c, d, e⟩ := x
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> grind
  smul_zero_scalar x := by
    obtain ⟨a, b, c⟩ := x
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> grind
  smul_smul a b x := by
    obtain ⟨c, d, e⟩ := x
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> grind
  smul_mul_smul a b x y := by
    obtain ⟨c, d, e⟩ := x
    obtain ⟨f, g, h⟩ := y
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> grind

/-- The model multiplication is not associative:
`(u*u)*u = 0` but `u*(u*u) = u` for `u = (0,1,0)`. Hence
`mul_assoc` is a genuine extra Term over the `UnitalAlgebra` laws.

holds_on Terms: none; explicit model, exact `Rat` computation.
Does NOT establish: non-associativity of any other algebra. -/
theorem nonAssocNonComm_not_assoc :
    ¬ ∀ x y z : Rat × Rat × Rat,
      nonAssocNonCommAlg.mul (nonAssocNonCommAlg.mul x y) z =
        nonAssocNonCommAlg.mul x (nonAssocNonCommAlg.mul y z) := by
  intro h
  have h1 := h (0, 1, 0) (0, 1, 0) (0, 1, 0)
  have hL : nonAssocNonCommAlg.mul
      (nonAssocNonCommAlg.mul (0, 1, 0) (0, 1, 0)) (0, 1, 0) =
      (0, 0, 0) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> grind [nonAssocNonCommAlg]
  have hR : nonAssocNonCommAlg.mul (0, 1, 0)
      (nonAssocNonCommAlg.mul (0, 1, 0) (0, 1, 0)) = (0, 1, 0) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> grind [nonAssocNonCommAlg]
  rw [hL, hR] at h1
  have h2 : (0 : Rat) = 1 := congrArg Prod.fst (congrArg Prod.snd h1)
  exact absurd h2 (by decide)

/-- The model multiplication is not commutative: `u*v = u` but
`v*u = 0`. Hence commutativity is likewise a genuine extra Term,
while the scalar line remains commutative by
`scalar_line_mul_comm`.

holds_on Terms: none; explicit model, exact `Rat` computation.
Does NOT establish: non-commutativity of any other algebra. -/
theorem nonAssocNonComm_not_comm :
    ¬ ∀ x y : Rat × Rat × Rat,
      nonAssocNonCommAlg.mul x y = nonAssocNonCommAlg.mul y x := by
  intro h
  have h1 := h (0, 1, 0) (0, 0, 1)
  have hL : nonAssocNonCommAlg.mul (0, 1, 0) (0, 0, 1) = (0, 1, 0) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> grind [nonAssocNonCommAlg]
  have hR : nonAssocNonCommAlg.mul (0, 0, 1) (0, 1, 0) = (0, 0, 0) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> grind [nonAssocNonCommAlg]
  rw [hL, hR] at h1
  have h2 : (1 : Rat) = 0 := congrArg Prod.fst (congrArg Prod.snd h1)
  exact absurd h2 (by decide)

/-- The non-associative model admits no `AssocUnitalAlgebra`
extension with the same underlying unital algebra: associativity
cannot be adjoined for free to this multiplication; it must be
paid for by changing the structure.

holds_on Terms: `nonAssocNonComm_not_assoc`.
Does NOT establish: that no associative algebra exists on the same
carrier with different operations (there are many). -/
theorem nonAssoc_no_assoc_extension :
    ¬ ∃ alg' : AssocUnitalAlgebra (Rat × Rat × Rat),
      alg'.toUnitalAlgebra = nonAssocNonCommAlg := by
  rintro ⟨alg', hEq⟩
  apply nonAssocNonComm_not_assoc
  intro x y z
  have h := alg'.mul_assoc x y z
  rw [← hEq]
  exact h

end AlephMonster
