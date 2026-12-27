import Aleph.«0.2.5.0.9.LocalContactWarrant»

/-!
# Aleph.«0.2.5.0.2.ContactHandoff»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/ContactHandoff.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

/-!
# Supplying the comparison between the two grips

Each port sends one value computed from its current contact. Each grip receives
the value sent by the opposite port for this sample. The terms therefore include
the source and occasion of delivery. Both sends can be specified simultaneously.
-/

set_option autoImplicit false

namespace OmegaCodex.Genesis.ContactHandoff

open OmegaCodex.Cosmos.EncounterPerformance
open OmegaCodex.Genesis.LocalContactWarrant

universe u v

/-- Which contact feeds the message arriving at this grip. -/
def fromPeer {M : Type u} (p : Port) (send : Bool → M) (c : Contacts) : M :=
  match p with
  | .left => send c.2
  | .right => send c.1

/-- The two senders can use different alphabets. The direction into each
grip needs two realized message values for this live, positive claim. -/
theorem exchange_iff {L : Type u} {R : Type v} (leftSends : Bool → L) (rightSends : Bool → R) :
    (WarrantsAt (grip .left (fromPeer .left rightSends)) bothClosed live ∧
     WarrantsAt (grip .right (fromPeer .right leftSends)) bothClosed live) ↔
      rightSends false ≠ rightSends true ∧ leftSends false ≠ leftSends true := by
  rw [local_warrant_iff, local_warrant_iff]
  rfl

/-- Identity messages attain the bound in each direction. Each party can
compute the shared comparison at its own grip. -/
theorem compare_at_either_grip (p : Port) (c : Contacts) :
    let v := grip p (fromPeer p id) c
    (v.1 == v.2) = agreement c := by
  obtain ⟨left, right⟩ := c
  cases p <;> cases left <;> cases right <;> rfl

/-- Processing only the receiving grip's own bit cannot supply the difference
between live and the history with only that grip closed. -/
theorem own_reencoding_fails {M : Type u} (p : Port) (send : Bool → M) :
    ¬ WarrantsAt (grip p (fun c => send (ownContact p c))) bothClosed live := by
  intro warrant
  have separates := (local_warrant_iff p _).mp warrant
  cases p <;> exact separates rfl

/-- The first component is a supplied earlier sample, the second the current
one. The question is whether both contacts changed from open to closed. -/
def bothBecameClosed (samples : Contacts × Contacts) : Prop :=
  samples.1 = (false, false) ∧ bothClosed samples.2

/-- Even the full current pair permits both a new closure and one held since
the first sample. Every fixed readout of current contacts inherits the collision. -/
theorem held_contacts_defeat_freshness {V : Type u} (read : Contacts → V) :
    ¬ WarrantsAt (fun samples : Contacts × Contacts => read samples.2)
        bothBecameClosed ((false, false), live) := by
  intro warrant
  have held := (warrantsAt_iff _ _ _).mp warrant (live, live) rfl
  exact Bool.noConfusion (congrArg Prod.fst held.1)

end OmegaCodex.Genesis.ContactHandoff
