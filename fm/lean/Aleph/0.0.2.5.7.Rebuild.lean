import Aleph.«0.0.2.5.6.Yardstick»

/-! General reconstruction from a supplied pair, and a separate replay on
the Boolean presentation that the existing Codex uses. -/
namespace Unnamed.Rebuild

open Aleph.PointedRelations (PtdRel Initial Irrefl d2)
open WitnessedDifference.Beginning (Forced beginningBill HasSecondEdge HasThird)
open WitnessedDifference.PointingFloor (edge edge_irrefl_iff edge_holds)
open UnnamedStructure.C1 (localBill local_iff_initial)

theorem bool_orientation_is_d2 : orient boolModel false = d2 := rfl

/-- Uses C2's unique-map proof. The existing d2 theorem is not a premise. -/
theorem d2_initial_rebuilt : Initial d2 := by
  rw [← bool_orientation_is_d2]
  exact @orient_initial boolModel (inferInstanceAs (DecidableEq Bool)) false

theorem oriented_local_iff_decidable_eq (p : Unpointed) (a : p.H) :
    localBill (orient p a) ↔ Nonempty (DecidableEq p.H) := by
  constructor
  · rintro ⟨read, _, _, recover, _⟩
    exact ⟨fun x y =>
      if e : read x = read y then
        isTrue (by
          have h := recover x
          rw [e] at h
          exact h.symm.trans (recover y))
      else isFalse (fun h => e (congrArg read h))⟩
  · rintro ⟨dec⟩
    exact (local_iff_initial _).mpr (@orient_initial p dec a)

theorem selection_rebuilds_local (select : BinarySelection) (p : Unpointed) :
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

end Unnamed.Rebuild

#print axioms Unnamed.Rebuild.bool_orientation_is_d2
#print axioms Unnamed.Rebuild.d2_initial_rebuilt
#print axioms Unnamed.Rebuild.oriented_local_iff_decidable_eq
#print axioms Unnamed.Rebuild.selection_rebuilds_local
#print axioms Unnamed.Rebuild.ne_forced_rebuilt
#print axioms Unnamed.Rebuild.bill_leaves_open_from_pair
#print axioms Unnamed.Rebuild.floor_supply_iff_pair_embeds
#print axioms Unnamed.Rebuild.floor_supply_iff_bool_embeds_rebuilt
