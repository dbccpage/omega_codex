import Lean
open Lean

/-!
Structured axiom census for `verify_replay` (ALEPHIR_REFACTOR_001, review F01).

AuthorityEffect: None.

Usage:  lean --run AxiomCensus.lean --module Checked --decl NAME [--decl NAME ...]

Imports the named module (found via LEAN_PATH; LEAN_SYSROOT or a `lean` on
PATH locates the toolchain) with `importModules`, which runs no command
elaborator, macro or `initialize` of the imported files, and prints one JSON
object per requested declaration:

  {"requested_name": ..., "found": bool, "axioms": [...]}

`axioms` is `Lean.collectAxioms` over the imported environment: the same
transitive walk `#print axioms` performs, read from the environment instead
of from printed text.  For constants of modules imported by `Checked`, it
uses the axiom summaries recorded in their `.olean` files.  Those files are
trusted inputs (the toolchain and the configured imports); a forged `.olean`
is out of scope here.  A missing or undecodable name yields `found = false`
and no axiom list, never a guess.
-/

namespace AlephIR.AxiomCensus

instance : MonadEnv (StateM Environment) where
  getEnv := get
  modifyEnv := modify

def parse : List String → Option String → Array String → Except String (String × Array String)
  | [], some m, ds => .ok (m, ds)
  | [], none, _ => .error "--module NAME is required"
  | "--module" :: m :: rest, _, ds => parse rest (some m) ds
  | "--decl" :: d :: rest, m, ds => parse rest m (ds.push d)
  | a :: _, _, _ => .error s!"unexpected argument {a}"

def run (args : List String) : IO UInt32 := do
  let (modName, decls) ← match parse args none #[] with
    | .ok v => pure v
    | .error msg => IO.eprintln msg; return 2
  if decls.isEmpty then
    IO.eprintln "usage: AxiomCensus --module M --decl NAME [--decl NAME ...]"
    return 2
  let some mod := Syntax.decodeNameLit ("`" ++ modName)
    | IO.eprintln s!"undecodable module name {modName}"; return 2
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := mod }] {}
  for d in decls do
    let row := match Syntax.decodeNameLit ("`" ++ d) with
      | none => Json.mkObj [("requested_name", toJson d), ("found", toJson false),
          ("error", toJson "undecodable declaration name")]
      | some n =>
        if env.contains n then
          let axs := (collectAxioms (m := StateM Environment) n).run' env
          Json.mkObj [("requested_name", toJson d), ("found", toJson true),
            ("axioms", toJson (axs.toList.map toString))]
        else
          Json.mkObj [("requested_name", toJson d), ("found", toJson false),
            ("error", toJson "declaration not found in imported environment")]
    IO.println row.compress
  return 0

end AlephIR.AxiomCensus

def main (args : List String) : IO UInt32 := AlephIR.AxiomCensus.run args
