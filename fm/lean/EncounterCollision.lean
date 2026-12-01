import PrimDiff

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
