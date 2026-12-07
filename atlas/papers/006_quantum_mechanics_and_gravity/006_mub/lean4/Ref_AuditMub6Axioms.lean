import Ref_Mub6
import Lean.Util.CollectAxioms

-- Unified kernel-level #print axioms gate across MUB(6) top-level roots
#print axioms MUB6.GrandUnifiedMasterSynthesis.grand_unified_master_synthesis_assembly
#print axioms MUB6.RouteC.no_complete_mub6_via_route_c
#print axioms MUB6.Gluing.fourth_basis_unitary_invariance

open Lean Elab Command

run_elab do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let progress ← IO.getStderr
  progress.putStrLn "MUB6_AUDIT_PHASE environment_loaded"
  progress.flush
  let sources ← (System.FilePath.mk ".").readDir
  let modules := sources.filterMap fun entry =>
    if entry.fileName.endsWith ".lean" then
      let modName := Name.mkSimple (entry.fileName.dropEnd 5).toString
      if moduleNames.contains modName then some modName else none
    else none
  let moduleSet := modules.foldl (fun (s : NameHashSet) name => s.insert name) {}

  for reqMod in #[`Ref_Mub6] do
    unless moduleSet.contains reqMod do
      throwError "Missing required root module in MUB6 axiom audit: {reqMod}"

  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let localDeclarations := env.constants.toList.filter fun (name, _) =>
    match env.getModuleIdxFor? name with
    | some idx => moduleSet.contains moduleNames[idx.toNat]!
    | none => false
  progress.putStrLn s!"MUB6_AUDIT_PHASE local_declarations={localDeclarations.length}"
  progress.flush
  let declarations := localDeclarations.toArray.qsort fun a b => Name.quickLt a.1 b.1
  let mut count : Nat := 0
  let mut violations : Nat := 0
  for (name, _) in declarations do
    if let some idx := env.getModuleIdxFor? name then
      let modName := moduleNames[idx.toNat]!
      if moduleSet.contains modName then
        count := count + 1
        if count % 1000 == 0 then
          progress.putStrLn s!"MUB6_AUDIT_PROGRESS declarations={count}"
          progress.flush
        let axioms ← Lean.collectAxioms name
        logInfo m!"MUB6_AXIOM_DEPENDENCIES {name}: {axioms}"
        for axiomName in axioms do
          unless allowed.contains axiomName do
            violations := violations + 1
            logError m!"Disallowed dependency: {name} -> {axiomName}"
  if count == 0 then
    throwError "Empty declaration audit"
  if violations != 0 then
    throwError "Axiom audit failed: {violations} disallowed dependencies"
  logInfo m!"MUB6_AXIOM_AUDIT_PASS modules={modules.size} declarations={count} violations={violations}"
