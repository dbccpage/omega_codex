/-
Unit.lean — the price of admission: abstract unital algebra over `Rat`.

holds_on Terms: exactly the fields of `UnitalAlgebra` below. Nothing else
is assumed: no distributivity of `mul` over `add`, no negation, no
commutativity of `mul`, no topology, no completeness, no `ℂ`.
Domain/codomain: an arbitrary carrier type `A : Type` with the stated
operations; scalars are `Rat` (exact rationals, no floats anywhere).
Does NOT establish: existence of any particular algebra (in particular
not a Griess algebra or a Monster), finite-dimensionality, simplicity, or
any analytic structure. Conditional theorems name their hypotheses.

Standalone restatement note: minimal abstract interface only. Existing
Aleph owners (ObservationalAdequacy, TransformationDescent, Projection
Obstruction) are cited in comments, not imported.
-/

namespace AlephMonster

/-- A unital algebra over `Rat`, with exactly the laws used downstream.

The priced Terms (fields) are:
* additive commutative monoid laws for `add`/`zero`;
* associativity and two-sided unit laws for `mul`/`one`, plus
  `mul` annihilating `zero` on both sides;
* scalar compatibilities: `1 • x = x`, `(a + b) • x = a • x + b • x`,
  `0 • x = zero`, `a • (b • x) = (a * b) • x`, `a • zero = zero`, and
  the bilinearity-shaped law `(a • x) * (b • y) = (a * b) • (x * y)`,
  from which the scalar-line product law is derived (Scalars.lean),
  not assumed separately.

Does NOT include: distributivity, negation/subtraction, commutativity
of `mul`, or any dimension/simplicity/analytic data. -/
structure UnitalAlgebra (A : Type) where
  zero : A
  one : A
  add : A → A → A
  mul : A → A → A
  smul : Rat → A → A
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_zero : ∀ x, add x zero = x
  zero_add : ∀ x, add zero x = x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_one : ∀ x, mul x one = x
  one_mul : ∀ x, mul one x = x
  mul_zero : ∀ x, mul x zero = zero
  zero_mul : ∀ x, mul zero x = zero
  smul_one : ∀ x, smul 1 x = x
  smul_add_scalar : ∀ a b x, smul (a + b) x = add (smul a x) (smul b x)
  smul_zero_scalar : ∀ x, smul 0 x = zero
  smul_smul : ∀ a b x, smul a (smul b x) = smul (a * b) x
  smul_mul_smul : ∀ a b x y, mul (smul a x) (smul b y) = smul (a * b) (mul x y)
  smul_zero_elem : ∀ a, smul a zero = zero

namespace UnitalAlgebra

/-- A unital algebra carrier is nonempty: it contains `one`. This is the
empty-carrier side of the empty-carrier/empty-generating-set distinction.

holds_on Terms: the `one` field.
Does NOT establish: that the carrier has any element distinct from
`one`/`zero` (e.g. `zero` may equal `one` in a degenerate model; no
nontriviality law `zero ≠ one` is among the Terms). -/
theorem carrier_nonempty {A : Type} (alg : UnitalAlgebra A) : Nonempty A :=
  ⟨alg.one⟩

/-- The empty type admits no unital algebra structure at all: there is
no element available to serve as `one`. Contrast with an empty
*generating set* inside a nonempty carrier (see `generated_empty`
below), which yields the scalar line, not nothing.

holds_on Terms: none.
Does NOT establish: anything about nonempty carriers. -/
theorem empty_carrier_no_unital_algebra : ¬ Nonempty (UnitalAlgebra Empty) := by
  rintro ⟨alg⟩
  exact Empty.elim alg.one

/-- Unit uniqueness for a bare operation: two two-sided units for the
same `mul` are equal.

holds_on Terms: both two-sided unit laws, as hypotheses.
Does NOT establish: that a unit exists (Genesis.lean gives a finite
countermodel to automatic existence). -/
theorem unit_unique_op {A : Type} {mul : A → A → A} {e f : A}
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
theorem eq_one_of_isUnit {A : Type} (alg : UnitalAlgebra A) {e : A}
    (he : (∀ x, alg.mul e x = x) ∧ ∀ x, alg.mul x e = x) : e = alg.one :=
  unit_unique_op he ⟨alg.one_mul, alg.mul_one⟩

/-- A surjective multiplicative map sends unit to unit. Exact hypotheses:
`φ` preserves `mul` and is surjective. Additivity/scalar-linearity are
not needed for this conclusion and are not assumed.

holds_on Terms: `mul_pres`, `surj`, and both algebras' unit laws.
Does NOT establish: that `φ` preserves `zero`, `add`, or scalars. -/
theorem map_one_of_mul_pres_surj {A B : Type}
    (algA : UnitalAlgebra A) (algB : UnitalAlgebra B) (φ : A → B)
    (mul_pres : ∀ x y, φ (algA.mul x y) = algB.mul (φ x) (φ y))
    (surj : Function.Surjective φ) : φ algA.one = algB.one := by
  apply algB.eq_one_of_isUnit
  constructor
  · intro y
    obtain ⟨x, rfl⟩ := surj y
    rw [← mul_pres, algA.one_mul]
  · intro y
    obtain ⟨x, rfl⟩ := surj y
    rw [← mul_pres, algA.mul_one]

/-- Corollary for automorphisms (bijective multiplicative self-maps):
the unit is fixed. Only surjectivity + multiplicativity are used.

holds_on Terms: as in `map_one_of_mul_pres_surj`.
Does NOT establish: that an automorphism fixes anything else. -/
theorem automorphism_fixes_one {A : Type} (alg : UnitalAlgebra A) (φ : A → A)
    (mul_pres : ∀ x y, φ (alg.mul x y) = alg.mul (φ x) (φ y))
    (surj : Function.Surjective φ) : φ alg.one = alg.one :=
  map_one_of_mul_pres_surj alg alg φ mul_pres surj

/-- If moreover `φ` is scalar-linear (extra priced hypothesis), then it
preserves the scalar line pointwise: `φ (a • 1) = a • 1` for every
rational `a`.

holds_on Terms: multiplicativity, surjectivity, and scalar-linearity
`smul_pres`.
Does NOT establish: pointwise fixing of any non-scalar element. -/
theorem map_smul_one_of_scalar_linear {A B : Type}
    (algA : UnitalAlgebra A) (algB : UnitalAlgebra B) (φ : A → B)
    (mul_pres : ∀ x y, φ (algA.mul x y) = algB.mul (φ x) (φ y))
    (surj : Function.Surjective φ)
    (smul_pres : ∀ (a : Rat) x, φ (algA.smul a x) = algB.smul a (φ x))
    (a : Rat) :
    φ (algA.smul a algA.one) = algB.smul a algB.one := by
  rw [smul_pres, map_one_of_mul_pres_surj algA algB φ mul_pres surj]

/-! ## Subalgebra generated by a set

Chosen notion (stated, defensible, unital): the smallest predicate
containing the generators and the whole scalar line `{a • 1 | a : Rat}`
(hence `zero = 0 • 1` and `one = 1 • 1`), closed under `add`, `mul`,
and `smul`. Sets are predicates `A → Prop` (core Lean; no Mathlib `Set`
API is imported). -/

/-- Inductive closure defining the unital subalgebra generated by `S`. -/
inductive Generated {A : Type} (alg : UnitalAlgebra A) (S : A → Prop) : A → Prop where
  | of_mem {x : A} : S x → Generated alg S x
  | scalar (a : Rat) : Generated alg S (alg.smul a alg.one)
  | add {x y : A} : Generated alg S x → Generated alg S y →
      Generated alg S (alg.add x y)
  | mul {x y : A} : Generated alg S x → Generated alg S y →
      Generated alg S (alg.mul x y)
  | smul (a : Rat) {x : A} : Generated alg S x →
      Generated alg S (alg.smul a x)

/-- The subalgebra generated by the empty generating set is exactly the
scalar unit line `{a • 1}`. "Generated by nothing" in the unital sense
is not nothing and not merely `{zero}`: the unit clause contributes the
whole scalar line. This is the price of admission made concrete.

holds_on Terms: the `UnitalAlgebra` laws, in particular
`smul_add_scalar`, `smul_smul`, `smul_mul_smul`, `mul_one`.
Does NOT establish: that the scalar line is distinct from `{zero}` or
from the whole carrier; that depends on the model (no nontriviality or
dimension Term is assumed). -/
theorem generated_empty {A : Type} (alg : UnitalAlgebra A) (x : A) :
    Generated alg (fun _ => False) x ↔ ∃ a : Rat, x = alg.smul a alg.one := by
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
        refine ⟨a * b, ?_⟩
        rw [alg.smul_mul_smul, alg.mul_one]
    | smul a _ ihx =>
        obtain ⟨b, rfl⟩ := ihx
        exact ⟨a * b, alg.smul_smul a b alg.one⟩
  · rintro ⟨a, rfl⟩
    exact Generated.scalar a

/-- Nonunital contrast, variant 1: keep a `zero` clause and closure
under `add`/`mul`/`smul`, but drop the scalar-line (unit) clause.
This is the zero-seeded closure. -/
inductive GeneratedZeroSeeded {A : Type} (alg : UnitalAlgebra A)
    (S : A → Prop) : A → Prop where
  | of_mem {x : A} : S x → GeneratedZeroSeeded alg S x
  | zero : GeneratedZeroSeeded alg S alg.zero
  | add {x y : A} : GeneratedZeroSeeded alg S x → GeneratedZeroSeeded alg S y →
      GeneratedZeroSeeded alg S (alg.add x y)
  | mul {x y : A} : GeneratedZeroSeeded alg S x → GeneratedZeroSeeded alg S y →
      GeneratedZeroSeeded alg S (alg.mul x y)
  | smul (a : Rat) {x : A} : GeneratedZeroSeeded alg S x →
      GeneratedZeroSeeded alg S (alg.smul a x)

/-- Without the unit/scalar-line clause, the empty generating set
generates only `{zero}` (zero-seeded variant). The gap between this
and `generated_empty` is exactly what the unit clause buys.

holds_on Terms: `add_zero`, `mul_zero`, `smul_zero_elem`.
Does NOT establish: that `{zero}` is proper in any given model. -/
theorem generatedZeroSeeded_empty {A : Type} (alg : UnitalAlgebra A) (x : A) :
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

/-- Nonunital contrast, variant 2: no seed clause at all — only
generators and closure. -/
inductive GeneratedBare {A : Type} (alg : UnitalAlgebra A)
    (S : A → Prop) : A → Prop where
  | of_mem {x : A} : S x → GeneratedBare alg S x
  | add {x y : A} : GeneratedBare alg S x → GeneratedBare alg S y →
      GeneratedBare alg S (alg.add x y)
  | mul {x y : A} : GeneratedBare alg S x → GeneratedBare alg S y →
      GeneratedBare alg S (alg.mul x y)
  | smul (a : Rat) {x : A} : GeneratedBare alg S x →
      GeneratedBare alg S (alg.smul a x)

/-- With no seed clause, the empty generating set generates the empty
predicate: closure alone creates nothing. Together with
`generatedZeroSeeded_empty` and `generated_empty` this separates the
three notions: nothing / `{zero}` / scalar line.

holds_on Terms: none beyond the inductive definition.
Does NOT establish: that the bare closure is a subalgebra in any
unital sense — it is not, which is the point. -/
theorem generatedBare_empty {A : Type} (alg : UnitalAlgebra A) (x : A) :
    ¬ GeneratedBare alg (fun _ => False) x := by
  intro h
  induction h with
  | of_mem hx => exact hx
  | add _ _ ihx _ => exact ihx
  | mul _ _ ihx _ => exact ihx
  | smul _ _ ihx => exact ihx

end UnitalAlgebra

end AlephMonster
