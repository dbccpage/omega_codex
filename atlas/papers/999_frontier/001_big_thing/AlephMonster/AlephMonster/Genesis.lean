/-
Genesis.lean — the genesis minimum, mechanized at its smallest honest size.

holds_on Terms: none beyond Lean core logic and the stated hypotheses.
Domain/codomain: arbitrary types and relations as stated per declaration.
Does NOT establish: any algebra, scalar, unit, or Monster structure. It only
separates three things that are often run together: (i) a witnessed
irreflexive comparison forces two distinct elements; (ii) a unit for a
binary operation is extra structure, not automatic; (iii) associativity of
a binary operation is extra structure, not automatic.

Standalone restatement note: this file restates minimal abstract interfaces
only. Existing Aleph owners (ObservationalAdequacy, TransformationDescent,
Projection Obstruction) are cited in comments in this project, not imported.
-/

namespace AlephMonster.Genesis

/-- A witnessed irreflexive relation gives apartness of the two relata.

holds_on Terms: `R a b` and `¬ R a a`, both supplied as hypotheses.
Does NOT establish: that any such `R`, `a`, or `b` exists in a given
situation; existence is the priced input, not the output. -/
theorem ne_of_irrefl_witness {α : Type} {R : α → α → Prop} {a b : α}
    (hab : R a b) (haa : ¬ R a a) : a ≠ b := by
  intro h
  subst h
  exact haa hab

/-- Packaged form: an irreflexive relation with one witnessed pair forces
the carrier to contain two distinct elements.

holds_on Terms: the existential witness `⟨a, b, R a b, ¬ R a a⟩`.
Does NOT establish: a comparison operation, a sameness predicate, or any
further structure on `α`. -/
theorem exists_two_distinct_of_irrefl_witness {α : Type} {R : α → α → Prop}
    (h : ∃ a b, R a b ∧ ¬ R a a) : ∃ a b : α, a ≠ b := by
  obtain ⟨a, b, hab, haa⟩ := h
  exact ⟨a, b, ne_of_irrefl_witness hab haa⟩

/-- The constant-false operation on `Bool`, used as a finite countermodel
for automatic unit existence. -/
def constFalseOp : Bool → Bool → Bool := fun _ _ => false

/-- A bare binary operation need not have a two-sided unit: identity is
extra structure that must be supplied (a priced Term), not derived from
the mere existence of an operation.

holds_on Terms: none; finite countermodel on `Bool`, checked by cases.
Does NOT establish: anything about operations that do carry a unit law. -/
theorem constFalseOp_no_unit :
    ¬ ∃ e : Bool, (∀ x, constFalseOp e x = x) ∧ ∀ x, constFalseOp x e = x := by
  rintro ⟨e, hleft, -⟩
  have h := hleft true
  simp [constFalseOp] at h

/-- A finite nonassociative operation on `Bool`: negation of the left
argument. Associativity, like unit existence, is extra structure.

holds_on Terms: none; finite countermodel, checked by `decide`-free
computation (`rfl`-level evaluation on closed `Bool` values).
Does NOT establish: anything about operations that do carry an
associativity law. -/
def negLeftOp : Bool → Bool → Bool := fun x _ => !x

theorem negLeftOp_not_assoc :
    ¬ ∀ x y z : Bool, negLeftOp (negLeftOp x y) z = negLeftOp x (negLeftOp y z) := by
  intro h
  have h1 := h false false false
  simp [negLeftOp] at h1

end AlephMonster.Genesis
