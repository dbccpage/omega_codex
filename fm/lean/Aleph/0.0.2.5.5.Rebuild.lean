import Aleph.«0.0.2.5.2.Presentations»
import Aleph.«0.0.2.5.3.Reflective»
import Aleph.«0.0.2.5.4.Yardstick»

/-!
AuthorityEffect: None.
 General reconstruction from a supplied pair, and a separate replay on
the Boolean presentation that the existing Codex uses. -/
set_option autoImplicit false

namespace Aleph.Unpointed.Rebuild

open Aleph.PointedRelations (PtdRel Initial Irrefl d2)
open WitnessedDifference.Beginning (Forced beginningBill HasSecondEdge HasThird)
open WitnessedDifference.PointingFloor (edge edge_irrefl_iff edge_holds)
open WitnessedDifference.LocatedCellPrices (UniqueChoiceBool)
open Aleph.Yardstick (localBill local_iff_initial)

theorem bool_orientation_is_d2 : orient boolModel false = d2 := rfl

/-- Uses C2's unique-map proof. The existing d2 theorem is not a premise. -/
theorem d2_initial_rebuilt : Initial d2 := by
  rw [← bool_orientation_is_d2]
  exact @orient_initial boolModel (inferInstanceAs (DecidableEq Bool)) false

theorem decidable_eq_of_oriented_local (p : Unpointed) (a : p.H)
    (localModel : localBill (orient p a)) : Nonempty (DecidableEq p.H) := by
  obtain ⟨read, _, _, recover, _⟩ := localModel
  exact ⟨fun x y =>
    if e : read x = read y then isTrue (by
      have h := recover x
      rw [e] at h
      exact h.symm.trans (recover y))
    else isFalse (fun h => e (congrArg read h))⟩

theorem oriented_local_iff_decidable_eq (p : Unpointed) (a : p.H) :
    localBill (orient p a) ↔ Nonempty (DecidableEq p.H) :=
  ⟨decidable_eq_of_oriented_local p a, fun ⟨dec⟩ =>
    (local_iff_initial _).mpr (@orient_initial p dec a)⟩

theorem selection_rebuilds_local (select : UniqueChoiceBool) (p : Unpointed) :
    ∃ a : p.H, localBill (orient p a) := by
  obtain ⟨a, _, initial⟩ := selection_orients select p
  exact ⟨a, (local_iff_initial _).mpr initial⟩

theorem ne_forced_rebuilt : Forced beginningBill (fun p => p.a ≠ p.b) := by
  intro p ir same
  exact ir p.b (same ▸ p.w)

def symmetricComparison (p : Unpointed) (a : p.H) : PtdRel :=
  ⟨p.H, fun x y => y = p.ends.swap x, a, p.ends.swap a, rfl⟩

def extendedComparison (p : Unpointed) (a : p.H) : PtdRel :=
  ⟨Option p.H, edge (some a) (some (p.ends.swap a)), some a, some (p.ends.swap a), edge_holds _ _⟩

/-- The reverse pair comes from the same exchange. The third place is
supplied separately by an Option extension. -/
theorem bill_leaves_open_from_pair (p : Unpointed) :
    (∃ T, beginningBill T ∧ HasSecondEdge T) ∧ (∃ T, beginningBill T ∧ HasThird T) := by
  obtain ⟨a, _⟩ := p.ends.oneOrbit
  constructor
  · refine ⟨symmetricComparison p a, fun x h => p.ends.free x h.symm, ?_⟩
    exact ⟨p.ends.swap a, a, (p.ends.invol a).symm, fun h => p.ends.free a h.1⟩
  · have separate : (some a : Option p.H) ≠ some (p.ends.swap a) :=
      fun h => p.ends.free a (Option.some.inj h).symm
    refine ⟨extendedComparison p a, (edge_irrefl_iff _ _).mpr separate, none, ?_, ?_⟩
    · intro e
      change none = (some a : Option p.H) at e
      nomatch e
    · intro e
      change none = (some (p.ends.swap a) : Option p.H) at e
      nomatch e

/-- A carrier supports an irreflexive related pair iff it receives an
injective copy of a supplied, decidable single orbit. -/
theorem floor_supply_iff_pair_embeds (p : Unpointed) [DecidableEq p.H] (X : Type) :
    (∃ r : X → X → Prop, Irrefl r ∧ ∃ a b, r a b) ↔
    ∃ e : p.H → X, ∀ x y, e x = e y → x = y := by
  constructor
  · rintro ⟨r, ir, a, b, hab⟩
    have different : a ≠ b := fun h => ir b (h ▸ hab)
    obtain ⟨e, _, _, inj⟩ := (WitnessedDifference.TwonessSupply.ne_iff_bool_embeds a b).mp different
    obtain ⟨read, put, back, _, _⟩ := iso_bool p
    exact ⟨e ∘ read, fun x y h =>
      (back x).symm.trans ((congrArg put (inj (read x) (read y) h)).trans (back y))⟩
  · rintro ⟨e, inj⟩
    obtain ⟨a, _⟩ := p.ends.oneOrbit
    let b := p.ends.swap a
    have different : e a ≠ e b := fun h => p.ends.free a (inj a b h).symm
    exact ⟨edge (e a) (e b), (edge_irrefl_iff _ _).mpr different, e a, e b, edge_holds _ _⟩

theorem floor_supply_iff_bool_embeds_rebuilt (X : Type) :
    (∃ r : X → X → Prop, Irrefl r ∧ ∃ a b, r a b) ↔
    ∃ e : Bool → X, ∀ x y, e x = e y → x = y :=
  @floor_supply_iff_pair_embeds boolModel (inferInstanceAs (DecidableEq Bool)) X

end Aleph.Unpointed.Rebuild

set_option autoImplicit false

namespace Aleph.Unpointed.Rebuild

open Aleph.Yardstick (localBill)
open Aleph.Unpointed.Presentations (labelAt)
open Aleph.Unpointed.Reflective (propModel prop_iso_iff_readout prop_readout_iff_unique_choice)
open WitnessedDifference.LocatedCellPrices (UniqueChoiceBool)

/-- The existence of a pointed-initial orientation for each given
object has a smaller scope than uniform selection of output data. -/
theorem per_object_orientation_iff_unique_choice_bool :
    (∀ p : Unpointed, ∃ a : p.H, localBill (orient p a)) ↔ UniqueChoiceBool := by
  constructor
  · intro orientAll
    obtain ⟨a, localModel⟩ := orientAll propModel
    obtain ⟨dec⟩ := decidable_eq_of_oriented_local propModel a localModel
    have iso := @iso_bool propModel dec
    exact prop_readout_iff_unique_choice.mp (prop_iso_iff_readout.mp iso)
  · intro choose p
    obtain ⟨a, _⟩ := p.ends.oneOrbit
    let label (x : p.H) (b : Bool) := x = if b then p.ends.swap a else a
    have total (x : p.H) : ∃ b, label x b :=
      ((labelAt p.ends a).covers x).elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
    have unique (x : p.H) (b c : Bool) (hb : label x b) (hc : label x c) : b = c := by
      cases b <;> cases c
      · rfl
      · exact False.elim (p.ends.free a (hc.symm.trans hb))
      · exact False.elim (p.ends.free a (hb.symm.trans hc))
      · rfl
    obtain ⟨f, hf⟩ := choose p.H label total unique
    refine ⟨a, ⟨f, unique a (f a) false (hf a) rfl,
      unique (p.ends.swap a) (f _) true (hf _) rfl, ?_, fun _ _ => Iff.rfl⟩⟩
    intro x
    have h := hf x
    change x = (if f x then p.ends.swap a else a) at h
    cases whereRead : f x <;> rw [whereRead] at h <;> exact h.symm

end Aleph.Unpointed.Rebuild

/-! ## Public theorem axiom census -/

#print axioms Aleph.Unpointed.Rebuild.bill_leaves_open_from_pair
#print axioms Aleph.Unpointed.Rebuild.bool_orientation_is_d2
#print axioms Aleph.Unpointed.Rebuild.d2_initial_rebuilt
#print axioms Aleph.Unpointed.Rebuild.decidable_eq_of_oriented_local
#print axioms Aleph.Unpointed.Rebuild.floor_supply_iff_bool_embeds_rebuilt
#print axioms Aleph.Unpointed.Rebuild.floor_supply_iff_pair_embeds
#print axioms Aleph.Unpointed.Rebuild.ne_forced_rebuilt
#print axioms Aleph.Unpointed.Rebuild.oriented_local_iff_decidable_eq
#print axioms Aleph.Unpointed.Rebuild.per_object_orientation_iff_unique_choice_bool
#print axioms Aleph.Unpointed.Rebuild.selection_rebuilds_local
