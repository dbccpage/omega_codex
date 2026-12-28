import Aleph.«0.0.0.0.1.Relation»

/-!
# Comparisons with a supplied zero predicate

AuthorityEffect: None.

A comparison takes two ordered inputs and returns a value. The supplied
predicate says which values count as zero.
Each law names its additional terms.
-/

set_option autoImplicit false

namespace OmegaCodex.Cosmos.PrimitiveVocabulary

universe u v

abbrev Difference (X : Type u) (R : Type v) := X → X → R

/-- A proposition about one result of Difference. -/
abbrev ZeroRelation (R : Type v) := R → Prop

variable {X : Type u} {R : Type v}

def Sameness (D : Difference X R) (Z : ZeroRelation R) (x y : X) : Prop :=
  Aleph.Relation.ofComparison D Z x y

def NoSameness (D : Difference X R) (Z : ZeroRelation R) (x y : X) : Prop :=
  ¬ Sameness D Z x y

/-- Only the diagonal law is needed to deduce that these inputs differ. -/
theorem noSameness_ne {D : Difference X R} {Z : ZeroRelation R}
    (diagonal : ∀ x, Sameness D Z x x) {x y : X} (h : NoSameness D Z x y) : x ≠ y := by
  intro sameInput
  cases sameInput
  exact h (diagonal x)

/-- At least one of the alternatives distinguishes x in the stated argument order. -/
def Somethingness (D : Difference X R) (Z : ZeroRelation R) (against : X → Prop) (x : X) : Prop :=
  ∃ y, against y ∧ NoSameness D Z x y

/-- Every allowed comparison of x counts as zero, and there is an alternative to compare. -/
def Nothingness (D : Difference X R) (Z : ZeroRelation R) (against : X → Prop) (x : X) : Prop :=
  (∃ y, against y) ∧ ∀ y, against y → Sameness D Z x y

theorem nothingness_excludes_somethingness {D : Difference X R} {Z : ZeroRelation R}
    {against : X → Prop} {x : X} (collapse : Nothingness D Z against x) :
    ¬ Somethingness D Z against x := by
  rintro ⟨y, allowed, different⟩
  exact different (collapse.2 y allowed)

/-- Refuting every offered nonzero witness gives pointwise double-negated zero. -/
theorem not_somethingness_iff {D : Difference X R} {Z : ZeroRelation R}
    {against : X → Prop} {x : X} :
    (¬ Somethingness D Z against x) ↔ ∀ y, against y → ¬ ¬ Sameness D Z x y :=
  ⟨fun none y allowed different => none ⟨y, allowed, different⟩,
   fun all ⟨y, allowed, different⟩ => all y allowed different⟩

/-- The offered alternative and the proof about its result survive the inequality step. -/
theorem somethingness_with_unequal_input {D : Difference X R} {Z : ZeroRelation R}
    {against : X → Prop} {x : X} (diagonal : ∀ p, Sameness D Z p p)
    (someDifference : Somethingness D Z against x) :
    ∃ y, against y ∧ NoSameness D Z x y ∧ x ≠ y := by
  obtain ⟨y, allowed, different⟩ := someDifference
  exact ⟨y, allowed, different, noSameness_ne diagonal different⟩

/-- Pairwise sameness from universal sameness with `x` (does not require
`∃ y, against y`). -/
theorem nothingness_pairwise_of_all {D : Difference X R} {Z : ZeroRelation R}
    {against : X → Prop} {x : X}
    (all : ∀ y, against y → Sameness D Z x y)
    (symm : ∀ {p q}, Sameness D Z p q → Sameness D Z q p)
    (trans : ∀ {p q r}, Sameness D Z p q → Sameness D Z q r → Sameness D Z p r)
    {y z : X} (hy : against y) (hz : against z) : Sameness D Z y z :=
  trans (symm (all y hy)) (all z hz)

/-- Symmetry reverses the first comparison to `x`. Transitivity joins it to the second.
(Note: `collapse.1` is unused; see `nothingness_pairwise_of_all`.) -/
theorem nothingness_pairwise_of_symm_trans {D : Difference X R} {Z : ZeroRelation R}
    {against : X → Prop} {x : X} (collapse : Nothingness D Z against x)
    (symm : ∀ {p q}, Sameness D Z p q → Sameness D Z q p)
    (trans : ∀ {p q r}, Sameness D Z p q → Sameness D Z q r → Sameness D Z p r)
    {y z : X} (hy : against y) (hz : against z) : Sameness D Z y z :=
  nothingness_pairwise_of_all collapse.2 symm trans hy hz

/-- The converse uses a nonempty range and stability of each zero verdict.
Stability means that refuting a refutation of this verdict suffices to prove it. -/
theorem nothingness_iff_no_somethingness_of_stable {D : Difference X R} {Z : ZeroRelation R}
    {against : X → Prop} {x : X} (offered : ∃ y, against y)
    (stable : ∀ y, against y → (¬ ¬ Sameness D Z x y) → Sameness D Z x y) :
    Nothingness D Z against x ↔ ¬ Somethingness D Z against x := by
  constructor
  · exact nothingness_excludes_somethingness
  · intro none
    refine ⟨offered, ?_⟩
    intro y allowed
    exact stable y allowed (not_somethingness_iff.mp none y allowed)

#print axioms noSameness_ne
#print axioms nothingness_excludes_somethingness
#print axioms not_somethingness_iff
#print axioms somethingness_with_unequal_input
#print axioms nothingness_pairwise_of_all
#print axioms nothingness_pairwise_of_symm_trans
#print axioms nothingness_iff_no_somethingness_of_stable

end OmegaCodex.Cosmos.PrimitiveVocabulary
