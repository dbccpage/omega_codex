import QuotientRuleApplication

namespace Owe200.ForkSets.Quotients
open ConLeche ConLeche.SetTheory ConLeche.SetModel Owe200.CoreModel Primitives
universe u
variable {V : Type u} [SetTheory V]
noncomputable section

private theorem convert_root {x y A B : Value V} (h : x = y) (k : A = B) (p : Member y B) : Member x A := by
  cases h; cases k; exact p

private theorem convert_leaf {x y A B : V} (h : x = y) (k : A = B) (p : y ∈ˢ B) : x ∈ˢ A := by
  cases h; cases k; exact p

def constructor (V : Type u) [SetTheory V] (n : Nat) (A R a : Value V) :=
  [A,R,a].foldl applyFn (withLift V ``Quot.mk [n])

def leafConstructor (V : Type u) [SetTheory V] (i : Bool) (n : Nat) (A R a : V) :=
  [A,R,a].foldl app ((withLift V ``Quot.mk [n]).leaf i)

theorem constructed {n A R a} (small : Member A (sort (V := V) n)) (rel : Member R (relationType A)) (ha : Member a A) :
    constructor V n A R a = make n A R a := by
  unfold constructor
  rw [lookup_class]; exact class_apply _ small rel ha

theorem constructed_typed {n A R a} (small : Member A (sort (V := V) n)) (rel : Member R (relationType A)) (ha : Member a A) :
    Member (constructor V n A R a) (applyFn (applyFn (withInd V ``Quot [n]) A) R) := by
  rw [lookup_carrier]
  exact convert_root (constructed small rel ha) (quotient_apply _ small rel) (make_mem ha)

theorem constructed_leaf {n A R a} (i : Bool) (small : A ∈ˢ univ (V := V) n) (rel : R ∈ˢ leafRelationType A) (ha : a ∈ˢ A) :
    leafConstructor V i n A R a = quotClass n A R a := by
  unfold leafConstructor
  rw [lookup_class]; exact class_leaf _ i small rel ha

theorem constructed_leaf_typed {n A R a} (i : Bool) (small : A ∈ˢ univ (V := V) n) (rel : R ∈ˢ leafRelationType A) (ha : a ∈ˢ A) :
    leafConstructor V i n A R a ∈ˢ app (app ((withInd V ``Quot [n]).leaf i) A) R := by
  rw [lookup_carrier]
  exact convert_leaf (constructed_leaf i small rel ha) (quotient_leaf _ i small rel) (quotClass_mem ha)

#print axioms constructed_typed
#print axioms constructed_leaf_typed

end
end Owe200.ForkSets.Quotients
