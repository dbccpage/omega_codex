/-
Genesis.lean — the genesis minimum, mechanized at its smallest honest
size, now stated in Engine language.

holds_on Terms: none beyond Lean core logic and the stated hypotheses.
Domain/codomain: arbitrary types and relations as stated per
declaration, plus finite countermodels on `Bool`.
Does NOT establish: any algebra, scalar, unit, or Monster structure.
It separates: (i) a witnessed irreflexive comparison forces two
distinct elements; (ii) the first distinction is a non-constant
forgetful map separating two elements, and constant forgetful maps
separate nothing (their residual is everything distinct); (iii) a unit
for a binary operation is extra structure, not automatic; (iv)
associativity of a binary operation is extra structure, not automatic.

Standalone restatement note: this file restates minimal abstract
interfaces only. Existing Aleph owners (ObservationalAdequacy,
TransformationDescent, Projection Obstruction) are cited in comments
in this project, not imported. AuthorityEffect: None.
-/

import AlephMonster.Engine

namespace AlephMonster.Genesis

open AlephMonster.Engine

/-- A witnessed irreflexive relation gives apartness of the two
relata.

holds_on Terms: `R a b` and `¬ R a a`, both supplied as hypotheses.
Does NOT establish: that any such `R`, `a`, or `b` exists in a given
situation; existence is the priced input, not the output. -/
theorem ne_of_irrefl_witness {α : Type} {R : α → α → Prop} {a b : α}
    (hab : R a b) (haa : ¬ R a a) : a ≠ b := by
  intro h
  subst h
  exact haa hab

/-- Packaged form: an irreflexive relation with one witnessed pair
forces the carrier to contain two distinct elements.

holds_on Terms: the existential witness `⟨a, b, R a b, ¬ R a a⟩`.
Does NOT establish: a comparison operation, a sameness predicate, or
any further structure on `α`. -/
theorem exists_two_distinct_of_irrefl_witness {α : Type}
    {R : α → α → Prop}
    (h : ∃ a b, R a b ∧ ¬ R a a) : ∃ a b : α, a ≠ b := by
  obtain ⟨a, b, hab, haa⟩ := h
  exact ⟨a, b, ne_of_irrefl_witness hab haa⟩

/-! ## The first distinction, in Engine language

A distinction is a forgetful map that is not constant: it separates
two elements. This is minimal in both directions — a constant
forgetful map has maximal residual (every distinct pair), and any
separating forgetful map already forces two distinct elements in the
domain and two distinct values in the codomain. The cheapest
separating forgetful map has codomain `Prop` (two truth values) and
is constructively available from any apartness witness. -/

/-- A forgetful map is a distinction when it is non-constant: some
two elements get different base images.

holds_on Terms: none; definition. -/
def IsDistinction {U B : Type} (forget : U → B) : Prop :=
  ∃ a b, forget a ≠ forget b

/-- A constant forgetful map separates nothing: its residual is
exactly the distinct pairs. Maximal loss.

holds_on Terms: constancy of `forget`, supplied as
`∀ a b, forget a = forget b`.
Does NOT establish: that any given forgetful map is constant. -/
theorem residual_const_forget {U B : Type} {forget : U → B}
    (hconst : ∀ a b, forget a = forget b) (a b : U) :
    Residual forget a b ↔ a ≠ b :=
  ⟨fun h => h.2, fun h => ⟨hconst a b, h⟩⟩

/-- A constant forgetful map is not a distinction.

holds_on Terms: constancy as above.
Does NOT establish: the converse for a specific map (a non-constant
map is a distinction by definition). -/
theorem not_isDistinction_of_const {U B : Type} {forget : U → B}
    (hconst : ∀ a b, forget a = forget b) : ¬ IsDistinction forget := by
  rintro ⟨a, b, hab⟩
  exact hab (hconst a b)

/-- A distinction forces two distinct elements in the domain: the
separated pair was already distinct upstairs. Separation cannot be
manufactured by forgetting; it can only be revealed or lost.

holds_on Terms: `IsDistinction forget`.
Does NOT establish: a distinction in the other direction (a lift),
or any structure on the pair. -/
theorem exists_two_distinct_of_isDistinction {U B : Type}
    {forget : U → B} (h : IsDistinction forget) : ∃ a b : U, a ≠ b := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨a, b, fun heq => hab (by rw [heq])⟩

/-- A separated pair is not residual: distinction and residual are
complementary at a pair — either the forgetful map separates `a`
from `b`, or (when `a ≠ b`) they are residual.

holds_on Terms: `forget a ≠ forget b`.
Does NOT establish: anything about other pairs. -/
theorem not_residual_of_separated {U B : Type} {forget : U → B}
    {a b : U} (h : forget a ≠ forget b) : ¬ Residual forget a b :=
  fun hres => h hres.1

/-- The minimal distinction from an apartness witness: forgetting to
the proposition `x = a` separates `a` from any `b ≠ a`. Codomain
`Prop` is the two-valued minimum; the construction is constructive
(no decidability of equality on `α` is assumed).

holds_on Terms: `a ≠ b`.
Does NOT establish: a `Bool`-valued distinction (that would price
decidable equality on `α`), or a lift back. -/
theorem exists_separating_forget_prop {α : Type} {a b : α} (h : a ≠ b) :
    ∃ forget : α → Prop, forget a ∧ ¬ forget b :=
  ⟨fun x => x = a, rfl, fun hb => h hb.symm⟩

/-- The first distinction from an irreflexive witness, as an Engine
instance: `forget x := R a x` separates `b` (where it holds) from `a`
(where it fails), so the pair `(a, b)` is not residual for it, while
`a ≠ b` by `ne_of_irrefl_witness`.

holds_on Terms: `R a b` and `¬ R a a`.
Does NOT establish: any further reports, comparisons, or structure;
one distinction is all the witness buys. -/
theorem first_distinction_of_irrefl_witness {α : Type}
    {R : α → α → Prop} {a b : α} (hab : R a b) (haa : ¬ R a a) :
    a ≠ b ∧ ∃ forget : α → Prop, forget b ∧ ¬ forget a ∧
      ¬ Residual forget a b := by
  refine ⟨ne_of_irrefl_witness hab haa, fun x => R a x, hab, haa, ?_⟩
  rintro ⟨hEq, -⟩
  dsimp only at hEq
  rw [hEq] at haa
  exact haa hab

/-! ## Unit and associativity are extra structure (finite
countermodels, retained from Pass 1) -/

/-- The constant-false operation on `Bool`, used as a finite
countermodel for automatic unit existence. -/
def constFalseOp : Bool → Bool → Bool := fun _ _ => false

/-- A bare binary operation need not have a two-sided unit: identity
is extra structure that must be supplied (a priced Term), not derived
from the mere existence of an operation.

holds_on Terms: none; finite countermodel on `Bool`, checked by
cases.
Does NOT establish: anything about operations that do carry a unit
law. -/
theorem constFalseOp_no_unit :
    ¬ ∃ e : Bool, (∀ x, constFalseOp e x = x) ∧
      ∀ x, constFalseOp x e = x := by
  rintro ⟨e, hleft, -⟩
  have h := hleft true
  simp [constFalseOp] at h

/-- A finite nonassociative operation on `Bool`: negation of the
left argument. Associativity, like unit existence, is extra
structure.

holds_on Terms: none; finite countermodel, checked by computation on
closed `Bool` values.
Does NOT establish: anything about operations that do carry an
associativity law. -/
def negLeftOp : Bool → Bool → Bool := fun x _ => !x

theorem negLeftOp_not_assoc :
    ¬ ∀ x y z : Bool,
      negLeftOp (negLeftOp x y) z = negLeftOp x (negLeftOp y z) := by
  intro h
  have h1 := h false false false
  simp [negLeftOp] at h1

/-- The same operation is also noncommutative, so commutativity is
likewise extra structure, not automatic.

holds_on Terms: none; finite countermodel.
Does NOT establish: anything about operations carrying a
commutativity law. -/
theorem negLeftOp_not_comm :
    ¬ ∀ x y : Bool, negLeftOp x y = negLeftOp y x := by
  intro h
  have h1 := h true false
  simp [negLeftOp] at h1

end AlephMonster.Genesis
