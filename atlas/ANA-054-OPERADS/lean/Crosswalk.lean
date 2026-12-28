import Init
import OmegaEngine.Moscow.Operads

/-!
# ANA-054-OPERADS — Lean crosswalk to the Moscow Operads owners

AuthorityEffect: None. authorized_by: None.

Statement-level crosswalk ONLY. Every check below is a named example-check whose
proof term is *exactly* the owner declaration that carries the notion — no copied
proofs, no forwarding re-definitions (no shims), no new mathematics.

Owners (live main `9b3d51bf65e3898bcbc21edf6162d2fdccd7a4d6`, 7 files,
332 column-0 declarations — not the stale "366" figure):
`fm/lean/OmegaEngine/Moscow/Operads/{Colours,Planar,Subcolours,Polarized,WolandSwarm,AxiomAudit}.lean`
plus the barrel `fm/lean/OmegaEngine/Moscow/Operads.lean`.

What the owners do NOT contain (held as gaps / spec-only, see
`SymmetricOperadSpec.lean` and `census/d2_lean_crosswalk.md`): no abstract operad
definition, no symmetric operads, no free operad, no algebras-over-an-operad,
no named classical examples.
-/

namespace Ana054Operads.Crosswalk

open OmegaEngine.Moscow.Operads
open OmegaEngine.Moscow.Operads.Subcolours (eraseTree Refines erasePort)
open OmegaEngine.Moscow.Operads.WolandSwarm

/-! ## Colours / typed operations (owner: `Colours.lean`, `Planar.lean` §1) -/

/-- Notion: the colour set is the finite 10-colour type `Colour`.
    Owner: `allColours_length`. -/
theorem check_colour_cardinality : allColours.length = 10 :=
  allColours_length

/-- Notion: typed operation signature — an operation is `OperadOp` with
    `inputs : List Colour`, `output : Colour`; arity is the input length.
    Owner: `arity` (definition referenced, not redefined). -/
theorem check_arity_def (op : OperadOp) : arity op = op.inputs.length :=
  rfl

/-- Notion: well-formedness is decidable and the boolean checker is exact.
    Owner: `opWellFormedBool_iff`. -/
theorem check_wellformed_bool_iff (op : OperadOp) :
    opWellFormedBool op = true ↔ OpWellFormed op :=
  opWellFormedBool_iff op

/-- Notion: the declared `Terms` combination is associative.
    Owner: `terms_combine_assoc`. -/
theorem check_terms_combine_assoc (a b c : Terms) :
    Terms.combine (Terms.combine a b) c = Terms.combine a (Terms.combine b c) :=
  terms_combine_assoc a b c

/-! ## Identity operation (owner: `Planar.lean`) -/

/-- Notion: identity operation has arity 1. Owner: `identityOp_arity`. -/
theorem check_identity_arity (c : Colour) (w : SwarmWing) :
    arity (identityOp c w) = 1 :=
  identityOp_arity c w

/-- Notion: identity operation has output colour `c`. Owner: `identityOp_output`. -/
theorem check_identity_output (c : Colour) (w : SwarmWing) :
    (identityOp c w).output = c :=
  identityOp_output c w

/-- Notion: identity operation is well-formed. Owner: `identityOp_wellFormed`. -/
theorem check_identity_wellformed (c : Colour) (w : SwarmWing) :
    OpWellFormed (identityOp c w) :=
  identityOp_wellFormed c w

/-- Notion: identity status is structural (`isIdentity`), not name-based.
    Owner: `identity_not_spoofed_by_name`. -/
theorem check_identity_not_spoofed (op : OperadOp) (h : op.isIdentity = false) :
    op.isIdentity ≠ true :=
  identity_not_spoofed_by_name op h

/-! ## Composition = partial grafting on planar trees (owner: `Planar.lean`)

There is no total composition `γ` and no standalone partial-composition family
`∘ᵢ` in the owners; composition exists only as the partial tree graft
`graftAt : PlanarTree → Nat → PlanarTree → Option PlanarTree` and the
fail-closed `composeAt`. The checks below record exactly that, no more. -/

/-- Notion: grafting into a leaf (left leaf law).
    Owner: `graftAt_leaf_left`. -/
theorem check_graft_leaf_left (c : Colour) (u : PlanarTree) (h : treeOutput u = c) :
    graftAt (PlanarTree.leaf c) 0 u = some u :=
  graftAt_leaf_left c u h

/-- Notion: grafting a leaf back at its own slot is the identity (right leaf law).
    Owner: `graftAt_leaf_right`. -/
theorem check_graft_leaf_right (t : PlanarTree) (i : Nat)
    (hi : i < (leaves t).length) :
    graftAt t i (PlanarTree.leaf ((leaves t)[i])) = some t :=
  graftAt_leaf_right t i hi

/-- Notion: grafting preserves the root output colour.
    Owner: `graftAt_output`. -/
theorem check_graft_output {t : PlanarTree} {i : Nat} {u r : PlanarTree}
    (h : graftAt t i u = some r) : treeOutput r = treeOutput t :=
  graftAt_output h

/-- Notion: grafting fails closed out of bounds.
    Owner: `graftAt_none_of_oob`. -/
theorem check_graft_none_of_oob (t u : PlanarTree) (i : Nat)
    (hoob : (leaves t).length ≤ i) : graftAt t i u = none :=
  graftAt_none_of_oob t u i hoob

/-- Notion: grafting fails closed on colour mismatch.
    Owner: `graftAt_none_of_mismatch`. -/
theorem check_graft_none_of_mismatch (t u : PlanarTree) (i : Nat)
    (hi : i < (leaves t).length) (hmis : treeOutput u ≠ (leaves t)[i]) :
    graftAt t i u = none :=
  graftAt_none_of_mismatch t u i hi hmis

/-- Notion: checked composition is sound (well-typed in, well-typed out, and it
    is the graft). Owner: `composeAt_ok_sound`. -/
theorem check_composeAt_ok_sound {t u r : PlanarTree} {i : Nat}
    (h : composeAt t i u = Except.ok r) :
    WellTyped t ∧ WellTyped u ∧ graftAt t i u = some r ∧ WellTyped r :=
  composeAt_ok_sound h

/-! ## Associativity of grafting (owner: `Planar.lean`) -/

/-- Notion: sequential graft associativity.
    Owner: `graftAt_seq_assoc`. -/
theorem check_graft_seq_assoc
    (t u v tu uv : PlanarTree) (i j : Nat)
    (htu : graftAt t i u = some tu)
    (huv : graftAt u j v = some uv) :
    graftAt tu (i + j) v = graftAt t i uv :=
  graftAt_seq_assoc t u v tu uv i j htu huv

/-- Notion: parallel graft associativity.
    Owner: `graftAt_par_assoc`. -/
theorem check_graft_par_assoc
    (t u v : PlanarTree) (i k : Nat) {tu tv : PlanarTree}
    (hik : i < k)
    (htu : graftAt t i u = some tu)
    (htv : graftAt t k v = some tv) :
    graftAt tu (k + (leaves u).length - 1) v = graftAt tv i u :=
  graftAt_par_assoc t u v i k hik htu htv

/-! ## Unit laws — on leaves / under `normalize` only (owner: `Planar.lean`)

The owners state NO two-sided unit law for a general composition operation
(there is none to state it for). The unit content that exists is exactly: -/

/-- Notion: left unit for `identityOp` under structural normalization.
    Owner: `normalize_left_unit`. -/
theorem check_normalize_left_unit (c : Colour) (w : SwarmWing) (t : PlanarTree) :
    normalize (PlanarTree.node (identityOp c w) [t]) = normalize t :=
  normalize_left_unit c w t

/-- Notion: left unit via grafting into `identityTree`, under `normalize`.
    Owner: `normalize_graftAt_left_unit`. -/
theorem check_normalize_graft_left_unit (t : PlanarTree) (w : SwarmWing) :
    (graftAt (identityTree (treeOutput t) w) 0 t).map normalize
      = some (normalize t) :=
  normalize_graftAt_left_unit t w

/-- Notion: right unit via grafting `identityTree` at any leaf, under `normalize`.
    Owner: `normalize_graftAt_right_unit`. -/
theorem check_normalize_graft_right_unit (t : PlanarTree) (i : Nat)
    (w : SwarmWing) (hi : i < (leaves t).length) :
    (graftAt t i (identityTree ((leaves t)[i]) w)).map normalize
      = some (normalize t) :=
  normalize_graftAt_right_unit t i w hi

/-! ## Subcolour erasure functor (owner: `Subcolours.lean`) -/

/-- Notion: refinement of a port colour over a base colour is exactly erasure
    equality. Owner: `refines_iff_erase`. -/
theorem check_refines_iff_erase (p : Subcolours.PortColour) (b : Colour) :
    Refines p b ↔ erasePort p = b :=
  Subcolours.refines_iff_erase p b

/-- Notion: erasure commutes with grafting (functoriality on trees).
    Owner: `eraseTree_preserves_graftAt`. -/
theorem check_erase_preserves_graft {t u r : Subcolours.SubPlanarTree} {i : Nat}
    (h : Subcolours.graftAt t i u = some r) :
    Subcolours.graftAt (eraseTree t) i (eraseTree u) = some (eraseTree r) :=
  Subcolours.eraseTree_preserves_graftAt h

/-- Notion: erasure preserves sequential graft associativity.
    Owner: `eraseTree_preserves_seq_assoc`. -/
theorem check_erase_preserves_seq_assoc
    (t u v tu uv : Subcolours.SubPlanarTree) (i j : Nat)
    (htu : Subcolours.graftAt t i u = some tu)
    (huv : Subcolours.graftAt u j v = some uv) :
    Subcolours.graftAt (eraseTree tu) (i + j) (eraseTree v)
      = Subcolours.graftAt (eraseTree t) i (eraseTree uv) :=
  Subcolours.eraseTree_preserves_seq_assoc t u v tu uv i j htu huv

/-- Notion: erasure preserves parallel graft associativity.
    Owner: `eraseTree_preserves_par_assoc`. -/
theorem check_erase_preserves_par_assoc
    (t u v tu tv : Subcolours.SubPlanarTree) (i k : Nat)
    (hik : i < k)
    (htu : Subcolours.graftAt t i u = some tu)
    (htv : Subcolours.graftAt t k v = some tv) :
    Subcolours.graftAt (eraseTree tu)
        (k + (Subcolours.leaves (eraseTree u)).length - 1) (eraseTree v)
      = Subcolours.graftAt (eraseTree tv) i (eraseTree u) :=
  Subcolours.eraseTree_preserves_par_assoc t u v tu tv i k hik htu htv

/-! ## Input permutations and planar reindexing (owner: `WolandSwarm.lean`)

Planar reindexing only. There is NO symmetric-group action on operation sets
and NO symmetric-operad equivariance axiom in the owners; the word "symmetric"
occurs 0 times in the six owner modules. -/

/-- Notion: `InputPerm n` is a permutation group — left identity.
    Owner: `InputPerm.id_comp`. -/
theorem check_inputperm_id_comp {n : Nat} (p : InputPerm n) :
    (InputPerm.id n).comp p = p :=
  InputPerm.id_comp p

/-- Notion: `InputPerm n` — right identity. Owner: `InputPerm.comp_id`. -/
theorem check_inputperm_comp_id {n : Nat} (p : InputPerm n) :
    p.comp (InputPerm.id n) = p :=
  InputPerm.comp_id p

/-- Notion: `InputPerm n` — associativity. Owner: `InputPerm.comp_assoc`. -/
theorem check_inputperm_comp_assoc {n : Nat} (p q r : InputPerm n) :
    (p.comp q).comp r = p.comp (q.comp r) :=
  InputPerm.comp_assoc p q r

/-- Notion: `InputPerm n` — left inverse. Owner: `InputPerm.inv_comp`. -/
theorem check_inputperm_inv_comp {n : Nat} (p : InputPerm n) :
    p.inv.comp p = InputPerm.id n :=
  InputPerm.inv_comp p

/-- Notion: `InputPerm n` — right inverse. Owner: `InputPerm.comp_inv`. -/
theorem check_inputperm_comp_inv {n : Nat} (p : InputPerm n) :
    p.comp p.inv = InputPerm.id n :=
  InputPerm.comp_inv p

/-- Notion: routing inputs along a permutation is a homomorphism (identity).
    Owner: `routeInputs_id`. -/
theorem check_routeInputs_id {n : Nat} {α : Type} (ext : Fin n → α) :
    routeInputs (InputPerm.id n) ext = ext :=
  routeInputs_id ext

/-- Notion: routing inputs along a permutation is a homomorphism (composition).
    Owner: `routeInputs_comp`. -/
theorem check_routeInputs_comp {n : Nat} {α : Type}
    (p q : InputPerm n) (ext : Fin n → α) :
    routeInputs (p.comp q) ext = routeInputs p (routeInputs q ext) :=
  routeInputs_comp p q ext

/-- Notion: reindexed grafting is planar grafting at the permuted slot, and
    preserves well-typedness, output, and the exact leaf-count boundary.
    Owner: `graftReindexed_equivariant_and_wellTyped`. -/
theorem check_graftReindexed_equivariant
    (t u r : ReindexedTree) (extSlot : Fin (leaves t.planar).length)
    (ht : WellTyped t.planar) (hu : WellTyped u.planar)
    (hg : graftReindexed t extSlot u = some r) :
    graftAt t.planar (t.perm.toFun extSlot).val u.planar = some r.planar ∧
    WellTyped r.planar ∧
    treeOutput r.planar = treeOutput t.planar ∧
    (leaves r.planar).length
      = (leaves t.planar).length - 1 + (leaves u.planar).length :=
  graftReindexed_equivariant_and_wellTyped t u r extSlot ht hu hg

/-- Notion: reindexed sequential associativity, at the planar level.
    Owner: `graftReindexed_seq_assoc_planar`. -/
theorem check_graftReindexed_seq_assoc
    (t u v tu uv : ReindexedTree)
    (i : Fin (leaves t.planar).length) (j : Fin (leaves u.planar).length)
    (ht : WellTyped t.planar) (hu : WellTyped u.planar) (hv : WellTyped v.planar)
    (htu : graftReindexed t i u = some tu)
    (huv : graftReindexed u j v = some uv) :
    graftAt tu.planar ((t.perm.toFun i).val + (u.perm.toFun j).val) v.planar
      = graftAt t.planar (t.perm.toFun i).val uv.planar :=
  graftReindexed_seq_assoc_planar t u v tu uv i j ht hu hv htu huv

/-- Notion: reindexed parallel associativity, at the planar level.
    Owner: `graftReindexed_par_assoc_planar`. -/
theorem check_graftReindexed_par_assoc
    (t u v tu tv : ReindexedTree)
    (i k : Fin (leaves t.planar).length)
    (hik : (t.perm.toFun i).val < (t.perm.toFun k).val)
    (ht : WellTyped t.planar) (hu : WellTyped u.planar) (hv : WellTyped v.planar)
    (htu : graftReindexed t i u = some tu)
    (htv : graftReindexed t k v = some tv) :
    graftAt tu.planar ((t.perm.toFun k).val + (leaves u.planar).length - 1) v.planar
      = graftAt tv.planar (t.perm.toFun i).val u.planar :=
  graftReindexed_par_assoc_planar t u v tu tv i k hik ht hu hv htu htv

end Ana054Operads.Crosswalk
