import Aleph.«0.0.1.2.0.Apartness»
import Aleph.«0.0.2.1.1.ZeroEquivalence»
import Aleph.«0.0.0.0.2.Relation»

/-!
AuthorityEffect: None.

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

/-! ## Public theorem axiom census -/

#print axioms OmegaCodex.Cosmos.PrimitiveVocabulary.noSameness_ne
#print axioms OmegaCodex.Cosmos.PrimitiveVocabulary.not_somethingness_iff
#print axioms OmegaCodex.Cosmos.PrimitiveVocabulary.nothingness_excludes_somethingness
#print axioms OmegaCodex.Cosmos.PrimitiveVocabulary.nothingness_iff_no_somethingness_of_stable
#print axioms OmegaCodex.Cosmos.PrimitiveVocabulary.nothingness_pairwise_of_symm_trans
#print axioms OmegaCodex.Cosmos.PrimitiveVocabulary.somethingness_with_unequal_input


/-!
AuthorityEffect: None.

# Difference and what the parties can establish from it

The inputs, result type, and zero predicate are supplied. The declarations below
let us ask questions at a supplied pair. They do not produce that pair.
-/


namespace OmegaCodex.Cosmos.PrimitiveVocabulary

universe u v

variable {X : Type u} {R : Type v}

/-- The frozen observer supplies diagonal zero, symmetry, and transitivity. -/
theorem sameness_equivalence_of_observer {A B : Type} (O : Aleph.ZeroEquivalence.Kernel A B) :
    Equivalence (Sameness O.delta O.Zero) :=
  Aleph.ZeroEquivalence.zeroRel_equivalence O

/-- An empty range refutes both verdicts. -/
theorem empty_range_yields_neither (D : Difference X R) (Z : ZeroRelation R) (x : X) :
    (¬ Somethingness D Z (fun _ => False) x) ∧ (¬ Nothingness D Z (fun _ => False) x) := by
  constructor
  · rintro ⟨_, impossible, _⟩
    exact impossible
  · rintro ⟨⟨_, impossible⟩, _⟩
    exact impossible

/-- On one input an always-false zero predicate permits a nonzero self-comparison. -/
theorem singleton_nonzero_self :
    Somethingness (fun (_ _ : Unit) => ()) (fun _ => False) (fun _ => True) () ∧
      (∀ y : Unit, y = ()) :=
  ⟨⟨(), True.intro, fun impossible => impossible⟩, fun _ => rfl⟩

/-- On three points the zero rule is reflexive and symmetric. Every allowed
comparison from 2 counts as zero, while the offered points 0 and 1 separate. -/
theorem fixed_input_zero_can_separate_alternatives :
    let D := fun p q : Fin 3 => p = q ∨ p = 2 ∨ q = 2
    (∀ p, Sameness D id p p) ∧ (∀ p q, Sameness D id p q → Sameness D id q p) ∧
      Nothingness D id (fun y => y = 0 ∨ y = 1) 2 ∧ NoSameness D id 0 1 := by
  refine ⟨fun _ => Or.inl rfl, ?_, ⟨⟨0, Or.inl rfl⟩, fun _ _ => Or.inr (Or.inl rfl)⟩, ?_⟩
  · intro p q h
    rcases h with eq | hp | hq
    · exact Or.inl eq.symm
    · exact Or.inr (Or.inr hp)
    · exact Or.inr (Or.inl hq)
  · change ¬ ((0 : Fin 3) = 1 ∨ (0 : Fin 3) = 2 ∨ (1 : Fin 3) = 2)
    decide

/-- ObsDescent's all-zero Boolean observer, with two distinct raw outputs. -/
theorem distinct_results_can_count_as_nothing :
    let D : Difference Bool Bool := fun x _ => x
    let Z : ZeroRelation Bool := fun _ => True
    Nothingness D Z (fun _ => True) false ∧ D false true ≠ D true false :=
  ⟨⟨⟨true, True.intro⟩, fun _ _ => True.intro⟩, fun h => Bool.noConfusion h⟩

/-- Keep the item and the observer fixed. Changing which alternative is offered
can change the verdict from zero on every comparison from that item to a surviving distinction. -/
theorem alternatives_change_verdict :
    let O := Aleph.ZeroEquivalence.kernelObs (fun b : Bool => b)
    Nothingness O.delta O.Zero (fun y => y = false) false ∧
      Somethingness O.delta O.Zero (fun y => y = true) false := by
  constructor
  · exact ⟨⟨false, rfl⟩, fun _ allowed => allowed.symm⟩
  · exact ⟨true, rfl, fun same => Bool.noConfusion same⟩

/-- Laws of a supplied positive separation relation, as in frozen Apartness.IsApart. -/
structure Apartness {A : Type} (apart : A → A → Prop) : Prop where
  irrefl : Aleph.Relation.Irrefl apart
  symm : ∀ {x y}, apart x y → apart y x
  cotrans : (∀ x y, apart x y → ∀ z, apart x z ∨ apart z y)

/-- Both presentations ask for exactly the same three laws, with different binder conventions. -/
theorem apartness_iff_isApart {A : Type} (r : A → A → Prop) :
    Apartness r ↔ Aleph.Apartness.IsApart r :=
  ⟨fun h => ⟨h.irrefl, fun _ _ => h.symm, h.cotrans⟩,
   fun h => ⟨h.irrefl, fun {x y} => h.symm x y, h.cotrans⟩⟩

/-- Under these three laws the negation of apartness is an equivalence. -/
theorem not_apart_equivalence {A : Type} {apart : A → A → Prop} (laws : Apartness apart) :
    Equivalence (fun x y => ¬ apart x y) := by
  constructor
  · exact laws.irrefl
  · intro x y h reverse
    exact h (laws.symm reverse)
  · intro x y z hxy hyz hxz
    exact (laws.cotrans x z hxz y).elim hxy hyz

/-- The three laws alone permit zero separated pairs on any carrier. -/
theorem inactive_apartness (A : Type) :
    Apartness (fun (_ _ : A) => False) ∧ ¬ ∃ x y : A, (fun _ _ : A => False) x y :=
  ⟨⟨fun _ impossible => impossible, fun impossible => impossible,
    fun _ _ impossible => impossible.elim⟩, fun ⟨_, _, impossible⟩ => impossible⟩

/-- The symmetric three-point example in Eschaton fails the third law. -/
theorem bystander_blocks_apartness : ¬ Apartness Aleph.Apartness.edge3Sym :=
  fun laws => Aleph.Apartness.edge3Sym_not_cotrans laws.cotrans

/-- The four names in Jeremy's father's “4 Sides of a Circle”. -/
inductive Side where
  | inside | outside | upside | downside

/-- A reading for a particular circle and the parties' chosen orientation. -/
abbrev SideReading (Site : Type u) := Side → Site → Prop

/-- One possible reading uses two supplied comparisons. For the rim, lt means
inward and gt means outward. For the reference level, gt means above and lt
means below. Equality assigns neither side of that comparison. -/
def sidesFromComparisons {Site : Type u} (rim level : Site → Ordering) : SideReading Site
  | .inside, x => rim x = .lt
  | .outside, x => rim x = .gt
  | .upside, x => level x = .gt
  | .downside, x => level x = .lt

/-- A single site can count as both inside and upside in the same reading. -/
theorem inside_and_upside_can_coincide :
    let reading := sidesFromComparisons (fun _ : Unit => .lt) (fun _ => .gt)
    reading .inside () ∧ reading .upside () :=
  ⟨rfl, rfl⟩

/-- At the rim and the agreed reference level, both comparisons tie. -/
theorem tied_comparisons_have_no_side {Site : Type u} (rim level : Site → Ordering)
    (x : Site) (onRim : rim x = .eq) (onLevel : level x = .eq) :
    ∀ side, ¬ sidesFromComparisons rim level side x := by
  intro side reading
  cases side with
  | inside => exact Ordering.noConfusion (onRim.symm.trans reading)
  | outside => exact Ordering.noConfusion (onRim.symm.trans reading)
  | upside => exact Ordering.noConfusion (onLevel.symm.trans reading)
  | downside => exact Ordering.noConfusion (onLevel.symm.trans reading)

end OmegaCodex.Cosmos.PrimitiveVocabulary

/-! ## Public theorem axiom census -/

/-! ## Public theorem axiom census -/

#print axioms OmegaCodex.Cosmos.PrimitiveVocabulary.alternatives_change_verdict
#print axioms OmegaCodex.Cosmos.PrimitiveVocabulary.apartness_iff_isApart
#print axioms OmegaCodex.Cosmos.PrimitiveVocabulary.bystander_blocks_apartness
#print axioms OmegaCodex.Cosmos.PrimitiveVocabulary.distinct_results_can_count_as_nothing
#print axioms OmegaCodex.Cosmos.PrimitiveVocabulary.empty_range_yields_neither
#print axioms OmegaCodex.Cosmos.PrimitiveVocabulary.fixed_input_zero_can_separate_alternatives
#print axioms OmegaCodex.Cosmos.PrimitiveVocabulary.inactive_apartness
#print axioms OmegaCodex.Cosmos.PrimitiveVocabulary.inside_and_upside_can_coincide
#print axioms OmegaCodex.Cosmos.PrimitiveVocabulary.not_apart_equivalence
#print axioms OmegaCodex.Cosmos.PrimitiveVocabulary.sameness_equivalence_of_observer
#print axioms OmegaCodex.Cosmos.PrimitiveVocabulary.singleton_nonzero_self
#print axioms OmegaCodex.Cosmos.PrimitiveVocabulary.tied_comparisons_have_no_side
