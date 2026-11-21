import QuotientRuleInputs

namespace Owe200.ForkSets.Quotients
open Lean Lean4Lean ConLeche ConLeche.SetTheory ConLeche.SetModel Owe200.CoreModel Primitives
universe u
variable {V : Type u} [SetTheory V]
noncomputable section

/-- Compile the argument checks once with a symbolic interpretation of every
    constant. This keeps the set encodings out of conversion of the telescope. -/
theorem arguments {C : Symbols (Value V)} {n v A R B f d q}
    (hA : Member A (sort n)) (hR : Member R (relationType A)) (hB : Member B (sort v))
    (hf : Member f (arrow A B)) (hd : Member d (condition operations (C ``Eq [v]) B f R A))
    (hq : Member q (applyFn (applyFn (C ``Quot [n]) A) R)) :
    Arguments C [n,v] (fun _ => sort 0) [A,R,B,f,d,q] liftH.type := by
  refine .cons hA (.cons hR (.cons hB (.cons hf (.cons ?_ (.cons hq .nil)))))
  change Member d (eval operations C [n,v] (fill (fun _ => sort 0) [A,R,B,f]) invariantType)
  rw [condition_eval]; exact hd

theorem arguments_leaf {C : Symbols (Value V)} {i n v A R B f d q}
    (hA : A ∈ˢ univ n) (hR : R ∈ˢ leafRelationType A) (hB : B ∈ˢ univ v)
    (hf : f ∈ˢ piV A (fun _ => B)) (hd : d ∈ˢ condition ClassicalSets.operations ((C ``Eq [v]).leaf i) B f R A)
    (hq : q ∈ˢ app (app ((C ``Quot [n]).leaf i) A) R) :
    LeafArguments C [n,v] i (fun _ => univ 0) [A,R,B,f,d,q] liftH.type := by
  refine .cons hA (.cons hR (.cons hB (.cons hf (.cons ?_ (.cons hq .nil)))))
  change d ∈ˢ eval ClassicalSets.operations (leafSymbols i C) [n,v] (fill (fun _ => univ 0) [A,R,B,f]) invariantType
  rw [condition_eval]; exact hd

theorem apply_lift (C : Symbols (Value V)) {n v A R B f d q}
    (args : Arguments C [n,v] (fun _ => sort 0) [A,R,B,f,d,q] liftH.type) :
    [A,R,B,f,d,q].foldl applyFn (liftValue C [n,v]) = liftAt n A R f q :=
  value_beta (h := liftH) (liftBody [n,v]) args

theorem apply_lift_leaf (C : Symbols (Value V)) {n v i A R B f d q}
    (args : LeafArguments C [n,v] i (fun _ => univ 0) [A,R,B,f,d,q] liftH.type) :
    [A,R,B,f,d,q].foldl app ((liftValue C [n,v]).leaf i) = liftLeaf n A R f q :=
  value_leaf_beta (h := liftH) (liftBody [n,v]) args

theorem lookup_lift (V : Type u) [SetTheory V] (vs : List Nat) : withLift V ``Quot.lift vs = liftValue (withInd V) vs := rfl
theorem lookup_class (V : Type u) [SetTheory V] (vs : List Nat) : withLift V ``Quot.mk vs = classValue (withQuot V) vs := rfl
theorem lookup_carrier (V : Type u) [SetTheory V] (vs : List Nat) : withInd V ``Quot vs = quotientValue (withRecs V) vs := rfl
omit [SetTheory V] in
private theorem keep_other (C : Symbols (Value V)) (h : VConstVal) (val : List Nat → Value V) (n : Name)
    (vs : List Nat) (other : n ≠ h.name) : replace C h val n vs = C n vs := if_neg other

theorem lookup_eq (V : Type u) [SetTheory V] (vs : List Nat) : withLift V ``Eq vs = withInd V ``Eq vs :=
  keep_other (withInd V) liftH (liftValue (withInd V)) ``Eq vs (by decide)

#print axioms arguments
#print axioms arguments_leaf

end
end Owe200.ForkSets.Quotients
