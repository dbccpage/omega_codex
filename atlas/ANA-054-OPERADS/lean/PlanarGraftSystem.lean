import Init
import OmegaEngine.Moscow.Operads
import Ana054Operads.Crosswalk

/-!
# ANA-054-OPERADS — the one piece of new Lean glue: a planar graft-system interface

AuthorityEffect: None. authorized_by: None.

Decision (with evidence): the abstract interface the paper needs at the level the
owners actually support — a *planar, coloured, partial-graft* system — CAN be
stated and INSTANTIATED by the Moscow kernel with real proofs, because every law
field below is discharged by an existing owner theorem (via the crosswalk checks
in `Ana054Operads.Crosswalk`). No new mathematics was needed, so no proof is
fabricated.

Scope fence: this is NOT an abstract symmetric operad, NOT a total composition
`γ`, NOT a free operad, and NOT an algebra-over-an-operad. The unit laws are the
owners' laws exactly: left/right unit hold *under `normalize`*, and the direct
leaf laws hold on leaves. The symmetric-operad interface of the government
contract `urn:omega:math:operad:v0.1.0` is staged separately, uninstantiated,
in `Ana054Operads.SymmetricOperadSpec`.
-/

namespace Ana054Operads

open OmegaEngine.Moscow.Operads

/-- A planar coloured graft system: a colour type, a tree type with leaves and
    output, a partial graft, a normalization, and an identity tree, satisfying
    exactly the law shapes the Moscow kernel proves for `graftAt`. -/
structure PlanarGraftSystem where
  ColourT : Type
  Tree : Type
  leaf : ColourT → Tree
  leaves : Tree → List ColourT
  output : Tree → ColourT
  graft : Tree → Nat → Tree → Option Tree
  normalize : Tree → Tree
  identityTree : ColourT → Tree
  /-- Sequential graft associativity (owner shape: `graftAt_seq_assoc`). -/
  seq_assoc : ∀ (t u v tu uv : Tree) (i j : Nat),
    graft t i u = some tu →
    graft u j v = some uv →
    graft tu (i + j) v = graft t i uv
  /-- Parallel graft associativity (owner shape: `graftAt_par_assoc`). -/
  par_assoc : ∀ (t u v : Tree) (i k : Nat) {tu tv : Tree},
    i < k →
    graft t i u = some tu →
    graft t k v = some tv →
    graft tu (k + (leaves u).length - 1) v = graft tv i u
  /-- Grafting into a leaf (owner shape: `graftAt_leaf_left`). -/
  leaf_left : ∀ (c : ColourT) (u : Tree),
    output u = c → graft (leaf c) 0 u = some u
  /-- Grafting a leaf back at its own slot (owner shape: `graftAt_leaf_right`). -/
  leaf_right : ∀ (t : Tree) (i : Nat) (hi : i < (leaves t).length),
    graft t i (leaf ((leaves t)[i]'hi)) = some t
  /-- Grafting preserves the root output (owner shape: `graftAt_output`). -/
  output_graft : ∀ {t : Tree} {i : Nat} {u r : Tree},
    graft t i u = some r → output r = output t
  /-- Left unit, under normalization (owner shape: `normalize_graftAt_left_unit`). -/
  left_unit_normalized : ∀ (t : Tree),
    (graft (identityTree (output t)) 0 t).map normalize = some (normalize t)
  /-- Right unit, under normalization (owner shape: `normalize_graftAt_right_unit`). -/
  right_unit_normalized : ∀ (t : Tree) (i : Nat) (hi : i < (leaves t).length),
    (graft t i (identityTree ((leaves t)[i]'hi))).map normalize = some (normalize t)

/-- The Moscow planar coloured kernel, registered as a `PlanarGraftSystem`.
    Every law field is an owner theorem (through its crosswalk check); the
    identity tree uses the owners' default wing `SwarmWing.techne`, which is
    the default in the owners' own `identityTree`. -/
def moscowPlanarGraftSystem : PlanarGraftSystem where
  ColourT := Colour
  Tree := PlanarTree
  leaf := PlanarTree.leaf
  leaves := leaves
  output := treeOutput
  graft := graftAt
  normalize := normalize
  identityTree := fun c => identityTree c SwarmWing.techne
  seq_assoc := Crosswalk.check_graft_seq_assoc
  par_assoc := Crosswalk.check_graft_par_assoc
  leaf_left := Crosswalk.check_graft_leaf_left
  leaf_right := Crosswalk.check_graft_leaf_right
  output_graft := Crosswalk.check_graft_output
  left_unit_normalized := fun t =>
    Crosswalk.check_normalize_graft_left_unit t SwarmWing.techne
  right_unit_normalized := fun t i hi =>
    Crosswalk.check_normalize_graft_right_unit t i SwarmWing.techne hi

end Ana054Operads
