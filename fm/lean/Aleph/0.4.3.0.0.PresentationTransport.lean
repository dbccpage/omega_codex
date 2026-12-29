import WitnessedDifference.WitnessedIdentityGroupoid
import WitnessedDifference.UniversalImageDescent
import Aleph.«0.0.0.0.4.FiberObstruction»

/-!
# Witnessed paths act on all carrier and readout values

The source groupoid has bundled presentations as its objects and witnessed
presentation isomorphisms as arrows. The target groupoid has types as its
objects and two-sided bijections as arrows. Sending a presentation to the
disjoint sum of its carrier and readout types gives a faithful functor.
On observed pairs, an automorphism can act trivially. Its action on an
unreached readout value is retained by the functor.

For a predicate on input pairs, universal image descent is right adjoint
to precomposition by the comparison report. Descent commutes with the
transport of predicates along every witnessed presentation isomorphism.
-/

namespace Aleph.PresentationTransport

open WitnessedDifference.FamilyClosureNaturality (Bij NonZeroPair)
open WitnessedDifference.PresentationIdentity (Pres)
open WitnessedDifference.WitnessedIdentityGroupoid
open WitnessedDifference.UniversalImageDescent (allAlong allAlong_adjunction)

def tagged (p : Pres) := Sum p.X p.R

theorem bij_category_laws {A B C D : Type} (e : Bij A B) (f : Bij B C) (g : Bij C D) :
    (Bij.rfl' A).trans e = e ∧ e.trans (Bij.rfl' B) = e ∧
      (e.trans f).trans g = e.trans (f.trans g) :=
  ⟨WitnessedDifference.PresentationIdentity.Bij.ext rfl,
   WitnessedDifference.PresentationIdentity.Bij.ext rfl,
   WitnessedDifference.PresentationIdentity.Bij.ext rfl⟩

theorem bij_inverse_laws {A B : Type} (e : Bij A B) :
    e.trans e.symm = Bij.rfl' A ∧ e.symm.trans e = Bij.rfl' B :=
  ⟨WitnessedDifference.PresentationIdentity.Bij.ext (funext e.bwd_fwd),
   WitnessedDifference.PresentationIdentity.Bij.ext (funext e.fwd_bwd)⟩

def onPath {p q : Pres} (k : WPath p q) : Bij (tagged p) (tagged q) where
  fwd := Sum.map k.car.fwd k.res.fwd
  bwd := Sum.map k.car.bwd k.res.bwd
  fwd_bwd := by
    intro y
    cases y with
    | inl x => exact congrArg Sum.inl (k.car.fwd_bwd x)
    | inr r => exact congrArg Sum.inr (k.res.fwd_bwd r)
  bwd_fwd := by
    intro x
    cases x with
    | inl x => exact congrArg Sum.inl (k.car.bwd_fwd x)
    | inr r => exact congrArg Sum.inr (k.res.bwd_fwd r)

theorem on_identity (p : Pres) : onPath (idPath p) = Bij.rfl' (tagged p) :=
  WitnessedDifference.PresentationIdentity.Bij.ext (funext fun x => by cases x <;> rfl)

theorem on_composition {p q r : Pres} (k : WPath p q) (l : WPath q r) :
    onPath (compPath k l) = (onPath k).trans (onPath l) :=
  WitnessedDifference.PresentationIdentity.Bij.ext (funext fun x => by cases x <;> rfl)

theorem on_inverse {p q : Pres} (k : WPath p q) : onPath (invPath k) = (onPath k).symm :=
  WitnessedDifference.PresentationIdentity.Bij.ext rfl

theorem faithful {p q : Pres} {k l : WPath p q} (same : onPath k = onPath l) : k = l := by
  apply WitnessedDifference.PresentationIdentity.PresIso.ext
  · funext x
    exact Sum.inl.inj (congrArg (fun h => h.fwd (.inl x)) same)
  · funext r
    exact Sum.inr.inj (congrArg (fun h => h.fwd (.inr r)) same)

theorem same_action_iff_two_path {p q : Pres} (k l : WPath p q) :
    onPath k = onPath l ↔ Nonempty (WPath2 k l) :=
  ⟨fun same => ⟨wpath2_of_eq (faithful same)⟩, fun ⟨path⟩ => congrArg onPath (eq_of_wpath2 path)⟩

theorem distinct_xor_paths : onPath xorNegPath ≠ onPath (idPath xorPres) :=
  fun same => xorPres_paths_distinct.1 (faithful same)

/-- A target automorphism can exchange carrier and readout tags. No presentation
isomorphism induces this bijection on the XOR presentation. -/
def exchangeTags : Bij (tagged xorPres) (tagged xorPres) where
  fwd := Sum.swap
  bwd := Sum.swap
  fwd_bwd := fun x => by cases x <;> rfl
  bwd_fwd := fun x => by cases x <;> rfl

theorem exchange_not_in_image : ¬ ∃ k : WPath xorPres xorPres, onPath k = exchangeTags := by
  rintro ⟨k, equal⟩
  have impossible := congrArg (fun f => f.fwd (.inl false)) equal
  cases impossible

/-- The off-image automorphism fixes the action on every admissible pair,
but moves the tagged readout (true,false) to (true,true). -/
theorem off_image_path_visible :
    (∀ u : NonZeroPair offImagePres.obs, offImageSwapPath.mapPair u = (idPath offImagePres).mapPair u) ∧
    (onPath offImageSwapPath).fwd (.inr (true, false)) = .inr (true, true) ∧
    onPath offImageSwapPath ≠ onPath (idPath offImagePres) :=
  ⟨offImagePres_same_pairs_no_wpath2.1, rfl, fun same => offImagePres_same_pairs_no_wpath2.2.1 (faithful same)⟩

/-- The incoming comparison report evaluates both supplied carrier values. -/
def comparison (p : Pres) (pair : p.X × p.X) : p.R := p.obs.delta pair.1 pair.2

def sendPair {p q : Pres} (k : WPath p q) (pair : p.X × p.X) : q.X × q.X :=
  (k.car.fwd pair.1, k.car.fwd pair.2)

def pullPair {p q : Pres} (k : WPath p q) (pair : q.X × q.X) : p.X × p.X :=
  (k.car.bwd pair.1, k.car.bwd pair.2)

theorem pull_send {p q : Pres} (k : WPath p q) (pair : p.X × p.X) :
    pullPair k (sendPair k pair) = pair := Prod.ext (k.car.bwd_fwd _) (k.car.bwd_fwd _)

theorem send_pull {p q : Pres} (k : WPath p q) (pair : q.X × q.X) :
    sendPair k (pullPair k pair) = pair := Prod.ext (k.car.fwd_bwd _) (k.car.fwd_bwd _)

theorem compare_sent {p q : Pres} (k : WPath p q) (pair : p.X × p.X) :
    comparison q (sendPair k pair) = k.res.fwd (comparison p pair) :=
  (k.delta_transport pair.1 pair.2).symm

theorem obstruction_transport {p q : Pres} (k : WPath p q) (need : p.X × p.X → Answer)
    (a b : p.X × p.X) :
    Obstruction.O (comparison q) (fun pair => need (pullPair k pair)) (sendPair k a) (sendPair k b) ↔
      Obstruction.O (comparison p) need a b := by
  simp only [Obstruction.O, pull_send, compare_sent]
  constructor
  · rintro ⟨eq, ne⟩
    exact ⟨(k.res.bwd_fwd _).symm.trans ((congrArg k.res.bwd eq).trans (k.res.bwd_fwd _)), ne⟩
  · exact fun h => ⟨congrArg k.res.fwd h.1, h.2⟩

/-- The two inputs both give XOR true and need different first bits. Negating
both carrier values transports the pair and its demanded reading. -/
theorem xor_obstruction_moves :
    Obstruction.O (comparison xorPres) Prod.fst (true, false) (false, true) ∧
    Obstruction.O (comparison xorPres) (fun pair => (pullPair xorNegPath pair).1)
      (sendPair xorNegPath (true, false)) (sendPair xorNegPath (false, true)) := by
  have before : Obstruction.O (comparison xorPres) Prod.fst (true, false) (false, true) :=
    ⟨rfl, Bool.noConfusion⟩
  exact ⟨before, (obstruction_transport xorNegPath Prod.fst _ _).2 before⟩

theorem descent_adjunction (p : Pres) (a : p.X × p.X → Prop) (b : p.R → Prop) :
    (∀ pair, b (comparison p pair) → a pair) ↔ (∀ r, b r → allAlong (comparison p) a r) :=
  allAlong_adjunction (comparison p) a b

/-- Transport carries the entire comparison fiber bijectively to the new report
fiber, including the case that neither fiber has a point. -/
theorem descent_transport {p q : Pres} (k : WPath p q) (a : p.X × p.X → Prop) (r : p.R) :
    allAlong (comparison q) (fun yz => a (pullPair k yz)) (k.res.fwd r) ↔
      allAlong (comparison p) a r := by
  constructor
  · intro right yz equal
    have transported := right (sendPair k yz) ((compare_sent k yz).trans (congrArg k.res.fwd equal))
    simpa only [pull_send] using transported
  · intro left yz equal
    apply left (pullPair k yz)
    have forward : k.res.fwd (comparison p (pullPair k yz)) = k.res.fwd r := by
      rw [← compare_sent, send_pull]
      exact equal
    exact (k.res.bwd_fwd _).symm.trans ((congrArg k.res.bwd forward).trans (k.res.bwd_fwd _))

theorem off_image_descent (a : offImagePres.X × offImagePres.X → Prop) :
    allAlong (comparison offImagePres) a (true, false) ∧
      allAlong (comparison offImagePres) a (true, true) := by
  constructor <;> intro _ impossible <;> cases impossible

/-- Restricting a two-point report fiber to its true member preserves the
report square, but changes the universal predicate on that fiber. -/
theorem one_sided_descent_fails :
    let embed := WitnessedDifference.UniversalImageDescent.onePoint
    let report := WitnessedDifference.UniversalImageDescent.collapse
    (∀ u, report (embed u) = ()) ∧
      allAlong (fun u => report (embed u)) (fun u => embed u = true) () ∧
      ¬ allAlong report (fun b => b = true) () :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun all => (by decide : false ≠ true) (all false rfl)⟩

#eval (show Sum Bool Bool from (onPath xorNegPath).fwd (.inl true))
#eval (show Sum Unit (Bool × Bool) from (onPath offImageSwapPath).fwd (.inr (true, false)))

#print axioms on_identity
#print axioms on_composition
#print axioms faithful
#print axioms same_action_iff_two_path
#print axioms off_image_path_visible
#print axioms exchange_not_in_image
#print axioms obstruction_transport
#print axioms descent_adjunction
#print axioms descent_transport
#print axioms off_image_descent
#print axioms one_sided_descent_fails

end Aleph.PresentationTransport
