import WitnessedDifference.TwonessSupply

/-! The uniform semantic part of the open-declaration argument for OWE-206.
The accompanying derivation constructs the tag by the case eliminator of each fresh
data-valued inductive family. The index is fixed before comparing its inhabitants. -/
namespace WitnessedDifference.ConstructorFibreTwoness
universe u
variable {A : Type u}

def TwoValues (X : Type u) : Prop := ∃ a b : X, a ≠ b
def Fibre (tag : A → Nat) (i : Nat) := {x : A // tag x = i}

theorem unequal_tags {tag : A → Nat} {x y : A} (hne : tag x ≠ tag y) : x ≠ y :=
  fun e => hne (congrArg tag e)

theorem two_cases (tag : A → Nat) :
    TwoValues A ↔
    (∃ i j, i ≠ j ∧ Nonempty (Fibre tag i) ∧ Nonempty (Fibre tag j)) ∨
    (∃ i, TwoValues (Fibre tag i)) := by
  constructor
  · rintro ⟨x,y,hne⟩
    rcases Decidable.em (tag x = tag y) with eq | ne
    · right
      exact ⟨tag x,⟨x,rfl⟩,⟨y,eq.symm⟩, fun e => hne (congrArg Subtype.val e)⟩
    · exact Or.inl ⟨_,_,ne,⟨⟨x,rfl⟩⟩,⟨⟨y,rfl⟩⟩⟩
  · rintro (⟨i,j,hne,⟨x⟩,⟨y⟩⟩ | ⟨i,x,y,hne⟩)
    · exact ⟨x.val,y.val,unequal_tags (fun e => hne (x.property.symm.trans (e.trans y.property)))⟩
    · exact ⟨x.val,y.val,fun e => hne (Subtype.ext e)⟩

theorem at_most_one_iff (tag : A → Nat) :
    (∀ x y : A, x = y) ↔
    (∀ x y, tag x = tag y) ∧ (∀ i (x y : Fibre tag i), x = y) := by
  constructor
  · exact fun h => ⟨fun x y => congrArg tag (h x y),fun _ x y => Subtype.ext (h x.val y.val)⟩
  · rintro ⟨ht,hf⟩ x y
    exact congrArg Subtype.val (hf (tag x) ⟨x,rfl⟩ ⟨y,(ht x y).symm⟩)

theorem matches_derived_floor (X : Type) :
    TwoValues X ↔ WitnessedDifference.TwonessSupply.Two X := Iff.rfl

/-- A fresh indexed declaration has three constructor names. The third needs an
impossible argument and the second belongs to a different index from the first. -/
inductive Packet : Bool → Type where
  | empty : Packet false
  | bit (b : Bool) : Packet true
  | impossible (x : Empty) : Packet false

def packetTag {i : Bool} : Packet i → Nat
  | .empty => 0
  | .bit _ => 1
  | .impossible _ => 2

theorem false_index_at_most_one (x y : Packet false) : x = y := by
  cases x with
  | empty => cases y with | empty => rfl | impossible z => exact nomatch z
  | impossible z => exact nomatch z

theorem true_index_one_tag_two_values :
    (∀ x : Packet true, packetTag x = 1) ∧ TwoValues (Packet true) := by
  exact ⟨fun x => by cases x; rfl,
    ⟨.bit false,.bit true,fun eq => Bool.noConfusion (Packet.bit.inj eq)⟩⟩

end WitnessedDifference.ConstructorFibreTwoness
