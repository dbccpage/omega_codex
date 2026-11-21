import ForkQuotientCarrier

namespace Owe200.ForkSets.Quotients

open ConLeche ConLeche.SetTheory ConLeche.SetModel
universe u
variable {V : Type u} [SetTheory V]

noncomputable section

def LeafInvariant (A R f : V) : Prop :=
  ∀ a b, a ∈ˢ A → b ∈ˢ A → (∃ p, p ∈ˢ app (app R a) b) → app f a = app f b

structure Invariant (A R f : Value V) : Prop where
  left : LeafInvariant A.left R.left f.left
  right : LeafInvariant A.right R.right f.right
  root : ∀ a b, Member a A → Member b A → (∃ p, Member p (applyFn (applyFn R a) b)) → applyFn f a = applyFn f b

def liftLeaf (n : Nat) (A R f q : V) := app f (qrep n A R q)

theorem liftLeaf_beta {n : Nat} {A R f a : V} (small : A ∈ˢ univ n) (ha : a ∈ˢ A) (inv : LeafInvariant A R f) :
    liftLeaf n A R f (quotClass n A R a) = app f a := by
  have rep := qrep_spec (quotClass_mem (R := R) (u := n) ha)
  exact app_eq_of_quotClass_eq small rep.1 ha inv rep.2.symm

/-- Representative choice is used only externally. The descended value
    is independent of every choice, separately at the root and leaves. -/
def rootRep (n : Nat) (A R q : Value V) : Value V :=
  open Classical in if h : ∃ a, Member a A ∧ make n A R a = q then Classical.choose h else point

theorem rootRep_spec {n : Nat} {A R q : Value V} (hq : Member q (carrier n A R)) :
    Member (rootRep n A R q) A ∧ make n A R (rootRep n A R q) = q := by
  rw [rootRep, dif_pos (make_surj hq)]
  exact Classical.choose_spec (make_surj hq)

def liftAt (n : Nat) (A R f q : Value V) : Value V :=
  ⟨liftLeaf n A.left R.left f.left q.left, liftLeaf n A.right R.right f.right q.right,
    (applyFn f (rootRep n A R q)).witness⟩

theorem lift_beta {n : Nat} {A R f a : Value V} (small : Member A (sort n)) (ha : Member a A) (inv : Invariant A R f) :
    liftAt n A R f (make n A R a) = applyFn f a := by
  have rep := rootRep_spec (make_mem (n := n) (R := R) ha)
  apply Value.ext (liftLeaf_beta small.left ha.left inv.left) (liftLeaf_beta small.right ha.right inv.right)
  change (applyFn f (rootRep n A R (make n A R a))).witness = (applyFn f a).witness
  exact congrArg Value.witness (make_eq_preserves (applyFn f) small rep.1 ha inv.root rep.2)

theorem lift_member {n : Nat} {A R f q B : Value V} (small : Member A (sort n))
    (hf : Member f (arrow A B)) (inv : Invariant A R f) (hq : Member q (carrier n A R)) :
    Member (liftAt n A R f q) B := by
  obtain ⟨a,ha,rfl⟩ := make_surj hq
  rw [lift_beta small ha inv]
  exact apply_member (B := constant B) hf ha

theorem liftLeaf_member {n : Nat} {A R f q B : V} (small : A ∈ˢ univ n)
    (hf : f ∈ˢ piV A (fun _ => B)) (inv : LeafInvariant A R f) (hq : q ∈ˢ quotSet n A R) :
    liftLeaf n A R f q ∈ˢ B := by
  obtain ⟨a,ha,rfl⟩ := quotClass_surj hq
  rw [liftLeaf_beta small ha inv]
  exact app_mem_piV (B := fun _ => B) hf ha

#print axioms lift_beta
#print axioms lift_member
#print axioms liftLeaf_member

end
end Owe200.ForkSets.Quotients
