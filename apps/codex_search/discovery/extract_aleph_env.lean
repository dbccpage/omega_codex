import Lean

open Lean

def declKind (c : ConstantInfo) : String :=
  match c with
  | .axiomInfo _  => "axiom"
  | .defnInfo _   => "def"
  | .thmInfo _    => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _   => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _   => "constructor"
  | .recInfo _    => "recursor"

def reducibilityTag (c : ConstantInfo) : String :=
  match c with
  | .defnInfo d =>
    match d.hints with
    | .opaque => "irreducible"
    | .abbrev => "reducible"
    | .regular n => s!"semireducible({n})"
  | _ => "none"

def isInternalAux (n : Name) : Bool :=
  let s := n.toString
  (s.splitOn "._").length > 1 || (s.splitOn ".match_").length > 1 ||
  s.endsWith ".noConfusion" || s.endsWith ".noConfusionType" ||
  s.endsWith ".casesOn" || s.endsWith ".recOn" || s.endsWith ".ctorIdx" ||
  s.endsWith ".ctorElim" || s.endsWith ".ctorElimType" || s.endsWith ".toCtorIdx" ||
  s.endsWith ".below" || s.endsWith ".ibelow" || s.endsWith ".brecOn" || s.endsWith ".binductionOn"

def ppTypeStr (e : Expr) : MetaM String := do
  try
    let fmt ← PrettyPrinter.ppExpr e
    return fmt.pretty
  catch _ =>
    return toString e

def collectConstantJson (modName : Name) (c : ConstantInfo) : CoreM Json := do
  let axiomsArr ← Lean.collectAxioms c.name
  let axioms := axiomsArr.toList.map Name.toString
  let stmtDeps := c.type.getUsedConstants.toList.map Name.toString
  let proofDeps :=
    match c.value? with
    | some v => v.getUsedConstants.toList.map Name.toString
    | none => []
  let ctors :=
    match c with
    | .inductInfo ind => ind.ctors.map Name.toString
    | _ => []
  let typeStr ← (ppTypeStr c.type).run'
  let typeclassParams ← (Meta.forallTelescopeReducing c.type fun (xs : Array Expr) _ => do
    let mut tcs : List String := []
    for x in xs do
      let ldecl : LocalDecl ← (Expr.fvarId! x).getDecl
      if ldecl.binderInfo == BinderInfo.instImplicit then
        let t ← ppTypeStr ldecl.type
        tcs := t :: tcs
    return tcs.reverse).run'
  return Json.mkObj [
    ("fqn", toJson c.name.toString),
    ("module", toJson modName.toString),
    ("kind", toJson (declKind c)),
    ("elaborated_type", toJson typeStr),
    ("has_value", toJson c.hasValue),
    ("universe_params", toJson (c.levelParams.map Name.toString)),
    ("typeclass_params", toJson typeclassParams),
    ("recursors_constructors", toJson ctors),
    ("statement_deps", toJson stmtDeps),
    ("proof_deps", toJson proofDeps),
    ("transitive_axioms", toJson axioms),
    ("reducibility", toJson (reducibilityTag c)),
    ("extraction_mode", toJson "elaborated")
  ]

def extractModule (modStr : String) : IO Unit := do
  let modName := modStr.toName
  let env ← importModules #[{ module := modName }] {}
  let some modIdx := env.getModuleIdx? modName
    | throw <| IO.userError s!"module not found in environment: {modStr}"
  let mut records : List (Name × ConstantInfo) := []
  for (name, cinfo) in env.constants.map₁.toList do
    if env.getModuleIdxFor? name == some modIdx then
      if !isInternalAux name then
        records := (name, cinfo) :: records
  let coreCtx : Core.Context := { fileName := modStr, fileMap := FileMap.ofString "" }
  let coreState : Core.State := { env := env }
  let _ ← (do
    for (_, cinfo) in records do
      let j ← collectConstantJson modName cinfo
      IO.println j.compress
  ).toIO coreCtx coreState

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  for modStr in args do
    try
      extractModule modStr
    catch e =>
      IO.eprintln s!"WARN module {modStr}: {e}"

