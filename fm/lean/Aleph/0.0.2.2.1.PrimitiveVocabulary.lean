import Aleph.«0.0.1.2.0.Apartness»
import Aleph.«0.0.2.2.0.DifferenceVocabulary»
import Aleph.«0.0.2.4.0.RelationFoundations»
import Aleph.«0.2.5.0.5.EncounterAlignment»
import Aleph.«1.2.0.0.22.EncounterPerformance»

/-!
# Difference and what the parties can establish from it

The inputs, result type, and zero predicate are supplied. The declarations below
let us ask questions at a supplied pair. They do not produce that pair.
-/

set_option autoImplicit false

namespace OmegaCodex.Cosmos.PrimitiveVocabulary

universe u v

variable {X : Type u} {R : Type v}

/-- The frozen observer supplies diagonal zero, symmetry, and transitivity. -/
theorem sameness_equivalence_of_observer {A B : Type} (O : Eschaton.DiffObs A B) :
    Equivalence (Sameness O.delta O.Zero) :=
  Eschaton.zeroRel_equivalence O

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
    let O := Eschaton.kernelObs (fun b : Bool => b)
    Nothingness O.delta O.Zero (fun y => y = false) false ∧
      Somethingness O.delta O.Zero (fun y => y = true) false := by
  constructor
  · exact ⟨⟨false, rfl⟩, fun _ allowed => allowed.symm⟩
  · exact ⟨true, rfl, fun same => Bool.noConfusion same⟩

/-- One party's warrant that it made this attestation here and that its claim holds.
The party supplies its own view and what counts as its attestation of this particular claim. -/
def Witness {H : Type u} {V : Type v} (view : H → V) (attestedHere claim : H → Prop)
    (here : H) : Prop :=
  EncounterPerformance.WarrantsAt view (fun k => attestedHere k ∧ claim k) here

theorem witness_iff {H : Type u} {V : Type v} (view : H → V)
    (attestedHere claim : H → Prop) (here : H) :
    Witness view attestedHere claim here ↔
      ∀ k, view k = view here → attestedHere k ∧ claim k :=
  EncounterPerformance.warrantsAt_iff _ _ _

/-- The same affirmative transcript can come from either one-sided replay. -/
theorem transcript_cannot_witness_both :
    ¬ Witness EncounterPerformance.Replay.transcript
      (fun k => EncounterPerformance.Replay.leftHere k = true)
      (fun k => EncounterPerformance.Replay.rightHere k = true) .live :=
  EncounterPerformance.Replay.transcript_cannot_warrant

/-- Laws of a supplied positive separation relation, as in frozen Apartness.IsApart. -/
structure Apartness {A : Type} (apart : A → A → Prop) : Prop where
  irrefl : Eschaton.Irrefl apart
  symm : ∀ {x y}, apart x y → apart y x
  cotrans : Eschaton.Cotrans apart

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
theorem bystander_blocks_apartness : ¬ Apartness Eschaton.edge3Sym :=
  fun laws => Eschaton.edge3Sym_not_cotrans laws.cotrans

/-- Each party's matching terms relate its own local entry to the other's entry. -/
def Togetherness {L : Type u} {M : Type v} (fromLeft : L → M → Prop)
    (fromRight : M → L → Prop) (l : L) (r : M) : Prop :=
  fromLeft l r ∧ fromRight r l

/-- Both matching rules accept two different right entries for one left entry. -/
theorem togetherness_can_leave_encounter_ambiguous :
    let pairing := Togetherness (fun (_ : Unit) (_ : Bool) => True) (fun _ _ => True)
    pairing () false ∧ pairing () true ∧ ¬ Eschaton.Encounter.RecognizedAt pairing () false := by
  refine ⟨⟨True.intro, True.intro⟩, ⟨True.intro, True.intro⟩, ?_⟩
  intro unique
  exact Bool.noConfusion (unique.2.1 true ⟨True.intro, True.intro⟩)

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
