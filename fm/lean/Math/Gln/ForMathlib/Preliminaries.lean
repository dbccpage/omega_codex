module

public meta import Lean.Elab.Command

public meta section

namespace Science.Backport
open Lean Elab Command

scoped elab "newer_import " name:ident : command => do
  let env ← getEnv
  let rest := (← getFileMap).source.utf8ByteSize - (← getRef).getTrailingTailPos?.get!.byteIdx
  unless env.constants.map₂.isEmpty && rest == 0 do
    throwError "Put newer_import last, in a file that declares nothing."
  if version.minor < 34 then return
  let newer : Import := { module := name.getId }
  let bodies := { newer with importAll := true, isExported := false }
  let imports := env.header.imports ++ #[newer, bodies]
  setEnv ((← importModules imports {} (level := .exported)).setMainModule env.mainModule)

end Science.Backport
