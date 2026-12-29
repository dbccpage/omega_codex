import Lean

open Lean Elab Command

namespace AlephIR.Reconstruct

/-- Exchange the two outer arguments of a right-associated binary operation. -/
theorem exchangeLeft {α : Sort u} (op : α → α → α)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (comm : ∀ a b, op a b = op b a) (a b c : α) :
    op a (op b c) = op b (op a c) :=
  (assoc a b c).symm.trans <| (congrArg (fun x => op x c) (comm a b)).trans (assoc b a c)

/-- Exchange the two inner arguments of a left-associated binary operation. -/
theorem exchangeRight {α : Sort u} (op : α → α → α)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (comm : ∀ a b, op a b = op b a) (a b c : α) :
    op (op a b) c = op (op a c) b :=
  (assoc a b c).trans <| (congrArg (op a) (comm b c)).trans (assoc a c b).symm

/-- Audit the actual elaborated term and its support. Missing support fails closed. -/
def support (env : Environment) (original : Name) (roots : Array Name) :
    Except String Nat := do
  let mut pending := roots
  let mut visited : NameHashSet := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if visited.contains name then
      continue
    if name == original then
      throw s!"circular reconstruction through {name}"
    if visited.size >= 100000 then
      throw "proof support exceeded audit budget"
    let some info := env.find? name
      | throw s!"unavailable proof support {name}"
    if info.isUnsafe then
      throw s!"unsafe proof support {name}"
    if let .axiomInfo _ := info then
      unless [``propext, ``Quot.sound, ``Classical.choice].contains name do
        throw s!"unavailable proof body or unapproved axiom {name}"
    visited := visited.insert name
    pending := pending ++ info.getUsedConstantsAsSet.toArray
  return visited.size

/-- Binder annotations agree at every binder of two expressions already known
to be alpha-equivalent.  `Expr.eqv` (Lean's `==`) ignores binder names and
binder annotations; `Expr.equal` also compares binder names, which are not
part of the statement.

Expr fields under `statementCorrespondence` (Lean 4.35, checked by
`tests/test_reconstruct_audit_phase01.py`):
* compared exactly by `==`: node kinds, constants and their universe levels
  (after positional renaming of the declaration's own parameters), literals,
  `bvar` indices, `letE` `nonDep` (`let` vs `have`), `mdata` key/value maps,
  `proj` structure name and field index;
* compared exactly here: `binderInfo` of `forallE`/`lam`, and `letE`
  `nonDep` again, so this function does not depend on what `==` happens to
  include;
* preserved up to renaming: universe parameter names (positional), binder
  names (alpha);
* deliberately excluded: binder names, and the `mdata`/`letE` declaration
  names, which carry no statement content.  Proof terms are not compared at
  all: this is statement correspondence, not exact expression
  reconstruction.  A later faithful reconstruction (Phase 10) needs binder
  names and proof bodies too. -/
partial def sameBinderInfo : Expr → Expr → Bool
  | .forallE _ d b bi, .forallE _ d' b' bi' =>
    bi == bi' && sameBinderInfo d d' && sameBinderInfo b b'
  | .lam _ d b bi, .lam _ d' b' bi' =>
    bi == bi' && sameBinderInfo d d' && sameBinderInfo b b'
  | .letE _ t v b nd, .letE _ t' v' b' nd' =>
    nd == nd' && sameBinderInfo t t' && sameBinderInfo v v' && sameBinderInfo b b'
  | .app f a, .app f' a' => sameBinderInfo f f' && sameBinderInfo a a'
  | .mdata _ e, .mdata _ e' => sameBinderInfo e e'
  | .proj _ _ e, .proj _ _ e' => sameBinderInfo e e'
  | .forallE .., _ | .lam .., _ | .letE .., _ | .app .., _ | .mdata .., _ | .proj .., _ => false
  | _, .forallE .. | _, .lam .. | _, .letE .. | _, .app .. | _, .mdata .. | _, .proj .. => false
  | _, _ => true

/-- Exact statement correspondence between a generated theorem and its target.
Universe parameters correspond positionally (renaming is allowed, arity and
distinctness are required, so a concrete instance `foo.{0}` or a collapse
`foo.{u,u}` of a polymorphic target cannot pass); the instantiated target type
must be alpha-equivalent to the generated type with identical binder
annotations.  Applied whatever the reconstruction mode. -/
def statementCorrespondence (genLevels targetLevels : List Name) (genType targetType : Expr) :
    Except String Unit := do
  unless genLevels.length == targetLevels.length do
    throw s!"universe count changed ({targetLevels.length} -> {genLevels.length})"
  unless genLevels.eraseDups.length == genLevels.length do
    throw "generated universe parameters are not distinct"
  let expected := targetType.instantiateLevelParams targetLevels (genLevels.map Level.param)
  unless genType == expected do
    throw "generated statement differs from indexed target"
  unless sameBinderInfo genType expected do
    throw "generated statement changes binder annotations"

/-- The caller generates a theorem at the exact original type and then audits it.
`regenerated = false` means the statement was elaborated from the original
declaration (`type_of%`): a dependent reconstruction.  No mode of this audit
issues an independent reconstruction certificate (Phase 10). -/
def audit (generated original owner : Name) (artifact : String) (regenerated : Bool := false) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let some (.thmInfo info) := env.find? generated
    | throwError "no generated theorem"
  let some moduleIdx := env.getModuleIdxFor? original
    | throwError "original declaration is not imported"
  unless env.header.moduleNames[moduleIdx.toNat]? == some owner do
    throwError "original declaration belongs to a different module"
  let loaded ← liftIO <| findOLean owner
  let canonical ← liftIO <| IO.FS.realPath loaded
  unless canonical.toString == artifact do
    throwError "imported artifact disagrees with the corpus build receipt"
  let some target := env.find? original
    | throwError "missing target type"
  unless target matches .thmInfo _ do
    throwError "original declaration is not a theorem"
  match statementCorrespondence info.levelParams target.levelParams info.type target.type with
  | .ok () => pure ()
  | .error msg => throwError "{msg}"
  let ax ← collectAxioms generated
  let originalAx ← collectAxioms original
  for name in ax do
    unless [``propext, ``Quot.sound, ``Classical.choice].contains name do
      throwError "unapproved axiom {name}"
    unless originalAx.contains name do
      throwError "reconstruction introduces an axiom absent from the original: {name}"
  let count ← match support env original (info.value.getUsedConstants ++ info.type.getUsedConstants) with
    | .ok count => pure count
    | .error msg => throwError "{msg}"
  let receipt := Json.mkObj [
    ("theorem", toJson generated.toString),
    ("original", toJson original.toString),
    ("reconstruction_mode", toJson (if regenerated then "regenerated-statement" else "dependent-type-of")),
    ("independent_reconstruction", toJson false),
    ("universe_params", toJson (info.levelParams.map Name.toString)),
    ("original_universe_params", toJson (target.levelParams.map Name.toString)),
    ("axioms", toJson (ax.map Name.toString)),
    ("original_axioms", toJson (originalAx.map Name.toString)),
    ("support_count", toJson count),
    ("proof_terms", toJson (info.value.getUsedConstants.map Name.toString))]
  liftIO <| IO.println ("ALEPH_IR_RECONSTRUCTION " ++ receipt.compress)

end AlephIR.Reconstruct
