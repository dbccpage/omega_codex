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

/-- The caller generates a theorem at the exact original type and then audits it. -/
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
  if regenerated || (info.levelParams.isEmpty && target.levelParams.isEmpty) then
    unless info.levelParams.length == target.levelParams.length do
      throwError "universe count changed"
    let expected := target.type.instantiateLevelParams target.levelParams (info.levelParams.map Level.param)
    unless info.type == expected do
      throwError "regenerated statement differs from indexed target"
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
    ("axioms", toJson (ax.map Name.toString)),
    ("original_axioms", toJson (originalAx.map Name.toString)),
    ("support_count", toJson count),
    ("proof_terms", toJson (info.value.getUsedConstants.map Name.toString))]
  liftIO <| IO.println ("ALEPH_IR_RECONSTRUCTION " ++ receipt.compress)

end AlephIR.Reconstruct
