import Aleph.«0.0.2.5.0.UnnamedStructure»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/FirstThings.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


namespace WitnessedDifference.FirstThings

open Aleph.Unpointed

def inscription : String := "<>"

/-- A propositional comparison of the carrier's two exchangeable ends. -/
def TwoPointCarrier (X : Type) : Prop :=
  ∃ a b : X, a ≠ b ∧ ∀ x : X, x = a ∨ x = b

theorem floor_has_two_ends {X : Type} (ends : Ends X) : TwoPointCarrier X := by
  obtain ⟨a, cover⟩ := ends.oneOrbit
  exact ⟨a, ends.swap a, (ends.free a).symm, cover⟩

theorem decidable_two_ends_supply_floor {X : Type} [DecidableEq X]
    (two : TwoPointCarrier X) : Nonempty (Ends X) := by
  obtain ⟨a, b, distinct, cover⟩ := two
  exact ⟨Ends.ofLabel ⟨a, b, distinct, cover⟩⟩

theorem carrier_pair_has_unique_occurrence {X : Type} (two : TwoPointCarrier X) :
    ∃ occurrence : UnorderedOccurrence X, ∀ other, other = occurrence := by
  obtain ⟨a, b, distinct, cover⟩ := two
  let label : PairLabel X := ⟨a, b, distinct, cover⟩
  refine ⟨Quot.mk _ label, fun other => Quot.inductionOn other ?_⟩
  intro p
  apply Quot.sound
  change SamePair p label
  rcases cover p.a with ha | ha <;> rcases cover p.b with hb | hb
  · exact False.elim (p.distinct (ha.trans hb.symm))
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr ⟨ha, hb⟩
  · exact False.elim (p.distinct (ha.trans hb.symm))

/-- A symmetric irreflexive edge covering its carrier presents precisely inequality. -/
theorem covering_relation_is_distinction {X : Type} (r : X → X → Prop)
    (irrefl : ∀ x, ¬ r x x) (symm : ∀ {x y}, r x y → r y x)
    (edge : ∃ a b, r a b ∧ ∀ x, x = a ∨ x = b) :
    TwoPointCarrier X ∧ ∀ x y, r x y ↔ x ≠ y := by
  obtain ⟨a, b, hab, cover⟩ := edge
  have distinct : ∀ {x y}, r x y → x ≠ y := by
    intro x y h equal
    subst y
    exact irrefl x h
  refine ⟨⟨a, b, distinct hab, cover⟩, fun x y => ⟨distinct, ?_⟩⟩
  intro h
  rcases cover x with hx | hx <;> rcases cover y with hy | hy
  · exact False.elim (h (hx.trans hy.symm))
  · simpa [hx, hy] using hab
  · simpa [hx, hy] using symm hab
  · exact False.elim (h (hx.trans hy.symm))

/-- The same raw inscription is compatible with a carrier admitting the floor
and one that does not. The classifier sees only the raw inscription. -/
theorem inscription_underdetermines_floor :
    ¬ ∃ classify : String → Bool,
      ∀ X : Type, classify inscription = true ↔ Nonempty (Ends X) := by
  rintro ⟨classify, correct⟩
  have yes := (correct Bool).mpr ⟨boolModel.ends⟩
  obtain ⟨ends⟩ := (correct Unit).mp yes
  exact ends.free () (Subsingleton.elim _ _)

/-- The literal inscription denotes a value only in a supplied type with that
value as its unique inhabitant. This rule supplies neither the type nor the value. -/
def Denotes {Occurrence : Type} (text : String) (occurrence : Occurrence) : Prop :=
  text = inscription ∧ ∀ other : Occurrence, other = occurrence

theorem interpreted_pair_seed_has_unique_occurrence {X : Type} (two : TwoPointCarrier X) :
    ∃ occurrence : UnorderedOccurrence X, Denotes inscription occurrence ∧
      ∀ other, Denotes inscription other → other = occurrence := by
  obtain ⟨occurrence, unique⟩ := carrier_pair_has_unique_occurrence two
  exact ⟨occurrence, ⟨rfl, unique⟩, fun other _ => unique other⟩

theorem interpreted_seed_has_unique_orbit (p : Unpointed) :
    ∃ orbit : p.Orbit, Denotes inscription orbit ∧
      ∀ other, Denotes inscription other → other = orbit := by
  obtain ⟨orbit, unique⟩ := unique_occurrence p
  exact ⟨orbit, ⟨rfl, unique⟩, fun other _ => unique other⟩

theorem other_text_has_no_denotation {Occurrence : Type} {text : String}
    (different : text ≠ inscription) : ¬ ∃ occurrence : Occurrence, Denotes text occurrence := by
  rintro ⟨_, denotes⟩
  exact different denotes.1

theorem literal_does_not_denote_on_bool : ¬ ∃ occurrence : Bool, Denotes inscription occurrence := by
  rintro ⟨occurrence, _, unique⟩
  cases occurrence
  · exact Bool.noConfusion (unique true)
  · exact Bool.noConfusion (unique false)

end WitnessedDifference.FirstThings

#print axioms WitnessedDifference.FirstThings.floor_has_two_ends
#print axioms WitnessedDifference.FirstThings.decidable_two_ends_supply_floor
#print axioms WitnessedDifference.FirstThings.carrier_pair_has_unique_occurrence
#print axioms WitnessedDifference.FirstThings.covering_relation_is_distinction
#print axioms WitnessedDifference.FirstThings.inscription_underdetermines_floor
#print axioms WitnessedDifference.FirstThings.interpreted_pair_seed_has_unique_occurrence
#print axioms WitnessedDifference.FirstThings.interpreted_seed_has_unique_orbit
#print axioms WitnessedDifference.FirstThings.other_text_has_no_denotation
#print axioms WitnessedDifference.FirstThings.literal_does_not_denote_on_bool
