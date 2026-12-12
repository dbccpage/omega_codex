import Aleph.«0.0.2.3.0.PrimDiff»

/-!
# Aleph.«0.2.5.0.6.EncounterCollision»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/EncounterCollision.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

/-! Source: frozen derivations/PrimDiff.lean, declarations at lines 174 and 194. -/
namespace Eschaton.Encounter.Collision

def CollapseCollision {α β : Type} (r : α → α → Prop) (c : α → β) :
    Prop :=
  PrimDiff.CollapseCollision r c

theorem collision_of_identifying_witness {α β : Type}
    {r : α → α → Prop} {a b : α} (h : r a b) {c : α → β}
    (hc : c a = c b) : CollapseCollision r c :=
  PrimDiff.collision_of_identifying_witness h hc

end Eschaton.Encounter.Collision
