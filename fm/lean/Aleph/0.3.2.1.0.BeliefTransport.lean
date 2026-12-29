import Aleph.«0.0.0.0.4.FiberObstruction»

/-!
`Mind` is a carrier of feature reports, a memory list, and a belief field,
with no neural container. This file defines readout transport along a carrier
map, invariance of collisions under that transport, and a belief shift that
keeps the carrier structure.

AuthorityEffect: None.
Results hold on the terms given by the carrier map, the feature list, the
need map, and the belief field of `Mind`.
DAG section: aleph:sec_14.
This file restates aleph_001.lean lines 10511-10675.
The finite placebo and nocebo counts in that span are not replayed here.
-/

namespace Aleph.BeliefTransport

/-- Feature report at a point: each predicate contributes one `Bool`. -/
def readout {H : Type} : List (H → Bool) → H → List Bool
  | [], _ => []
  | f :: fs, x => f x :: readout fs x

/-- Pull feature predicates back along a carrier map `e : H₁ → H₂`. -/
def transportFeatures {H₁ H₂ : Type} (e : H₁ → H₂) :
    List (H₂ → Bool) → List (H₁ → Bool)
  | [] => []
  | f :: fs => (fun x => f (e x)) :: transportFeatures e fs

/-- Reports after transport agree with reports of the image point. -/
theorem readout_transport {H₁ H₂ : Type} (e : H₁ → H₂) :
    ∀ (fs : List (H₂ → Bool)) (x : H₁),
      readout (transportFeatures e fs) x = readout fs (e x)
  | [], _ => rfl
  | f :: fs, x => by
    change
      (f (e x) :: readout (transportFeatures e fs) x) =
        (f (e x) :: readout fs (e x))
    exact congrArg (List.cons (f (e x))) (readout_transport e fs x)

/-- `Aleph.Obstruction.O` under the collision name. -/
abbrev Collision {H A : Type} (report : H → List Bool) (need : H → A) (a b : H) : Prop :=
  Aleph.Obstruction.O report need a b

/-- Replacing the carrier along `e` keeps each collision. -/
theorem mind_substrate_invariance {H₁ H₂ A : Type} (e : H₁ → H₂)
    (fs : List (H₂ → Bool)) (need₂ : H₂ → A) (a b : H₁) :
    Collision (readout (transportFeatures e fs)) (fun x => need₂ (e x)) a b ↔
      Collision (readout fs) need₂ (e a) (e b) := by
  unfold Collision Aleph.Obstruction.O
  rw [readout_transport e fs a, readout_transport e fs b]

/-- Carrier held by a mind: feature predicates and a ledger of pairs. -/
structure Carrier (H : Type) where
  features : List (H → Bool)
  ledger : List (H × H)

/-- Relational mind: carrier, memory, and belief. No container type appears. -/
structure Mind (H A B : Type) where
  self : Carrier H
  memory : List (H × A)
  belief : B

/-- Replace the belief field. Carrier and memory stay as they are. -/
def shiftBelief {H A B : Type} (b' : B) (m : Mind H A B) : Mind H A B :=
  { m with belief := b' }

/-- Shifting belief keeps the carrier structure and the memory list. -/
theorem shiftBelief_keeps_structure {H A B : Type} (b' : B) (m : Mind H A B) :
    (shiftBelief b' m).self = m.self ∧ (shiftBelief b' m).memory = m.memory :=
  ⟨rfl, rfl⟩

/-- A world whose need map may read the belief field. -/
structure BeliefWorld (H A B : Type) where
  need : B → H → A

/-- If the need map does not use the new belief, the shift keeps the collision. -/
theorem uncoupled_shift_keeps_collision {H A B : Type}
    (bw : BeliefWorld H A B) (m : Mind H A B) (b' : B) (a b : H)
    (hneed : bw.need b' = bw.need m.belief) :
    Collision (readout (shiftBelief b' m).self.features) (bw.need b') a b ↔
      Collision (readout m.self.features) (bw.need m.belief) a b := by
  unfold Collision Aleph.Obstruction.O
  rw [(shiftBelief_keeps_structure b' m).1, hneed]

end Aleph.BeliefTransport
