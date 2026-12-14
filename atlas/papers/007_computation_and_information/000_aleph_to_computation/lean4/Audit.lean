import Lean

open Lean

/-- Read the module compiled by Lake and ask the same kernel dependency collector as #print axioms. -/
unsafe def main (modules : List String) : IO Unit := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let imports := modules.toArray.map fun module => ({ module := module.toName } : Import)
  let env ← importModules (loadExts := true) imports {}
  -- Loaded extensions can retain references to imported constants for this process's lifetime.
  for module in modules do
    let name := module.toName
    let parts ← readModuleDataParts #[← findOLean name]
    let mut entries := #[]
    for (data, _) in parts do
      for ci in data.constants do
        if let .thmInfo info := ci then
          if !isPrivateName info.name && !info.name.isInternal then
            let axioms ← (collectAxioms (m := CoreM) info.name).toIO'
              { fileName := module, fileMap := default } { env := env }
            entries := entries.push (info.name.toString, toJson ((axioms.map Name.toString).qsort (· < ·)))
    IO.println <| Json.compress <| Json.mkObj [("module", toJson module), ("axioms", Json.mkObj entries.toList)]
