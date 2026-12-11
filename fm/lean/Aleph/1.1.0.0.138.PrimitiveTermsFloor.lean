/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/PrimitiveTermsFloor.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/- Explicit terms floor. The inscription supplies none of these inputs.
   Core Lean; AuthorityEffect: None. -/

namespace WitnessedDifference.PrimitiveTermsFloor

structure ExhibitedCut (V : Type) where
  relation : V → V → Prop
  first : V
  second : V
  exhibited : relation first second
  protectedLaw : ∀ x, ¬ relation x x

theorem endpoints_apart {V : Type} (cut : ExhibitedCut V) : cut.first ≠ cut.second := by
  intro same
  have diagonal := cut.exhibited
  rw [same] at diagonal
  exact cut.protectedLaw cut.second diagonal

theorem no_cut_on_subsingleton {V : Type} [Subsingleton V] (cut : ExhibitedCut V) : False :=
  endpoints_apart cut (Subsingleton.elim _ _)

theorem identification_breaks_law {V W : Type} (cut : ExhibitedCut V)
    (q : V → W) (target : W → W → Prop)
    (preserves : ∀ x y, cut.relation x y → target (q x) (q y))
    (law : ∀ w, ¬ target w w) : q cut.first ≠ q cut.second := by
  intro same
  have transported := preserves cut.first cut.second cut.exhibited
  rw [same] at transported
  exact law (q cut.second) transported

/- Minimality of the witness hypotheses, independently of any glyph reading. -/
theorem instance_without_law_allows_singleton :
    ∃ (r : Unit → Unit → Prop), r () () :=
  ⟨fun _ _ => True, True.intro⟩

theorem law_without_instance_allows_singleton :
    ∃ (r : Unit → Unit → Prop), ∀ x, ¬ r x x :=
  ⟨fun _ _ => False, fun _ impossible => impossible⟩

def forwardCut : ExhibitedCut Bool where
  relation x y := x = false ∧ y = true
  first := false
  second := true
  exhibited := ⟨rfl, rfl⟩
  protectedLaw := by
    intro x diagonal
    cases x <;> simp at diagonal

def reverseCut : ExhibitedCut Bool where
  relation x y := x = true ∧ y = false
  first := true
  second := false
  exhibited := ⟨rfl, rfl⟩
  protectedLaw := by
    intro x diagonal
    cases x <;> simp at diagonal

theorem minimum_has_two_orientations : forwardCut.first ≠ reverseCut.first := by
  decide

/- Under a declared unary/binary separation language, either choice has two
   admitted items (one form, one instance). Only a priced arity tie-breaker
   distinguishes them. This is not a cost theorem for an undeclared language. -/
inductive SeparationResponse where
  | unaryMark
  | binaryLink
deriving DecidableEq

def itemCost (_ : SeparationResponse) : Nat := 2
def arityCost : SeparationResponse → Nat
  | .unaryMark => 1
  | .binaryLink => 2

theorem raw_item_cost_ties : itemCost .unaryMark = itemCost .binaryLink := rfl
theorem declared_arity_cost_selects : arityCost .unaryMark < arityCost .binaryLink := by decide

end WitnessedDifference.PrimitiveTermsFloor
