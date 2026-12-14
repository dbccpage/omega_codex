import Lean
open Lean
-- Trusted, same-version .olean files only. Each process handles a bounded shard.
namespace Scan
def nm : Name → Json
  | .anonymous => .null
  | .str p s => .arr #[nm p, toJson s]
  | .num p i => .arr #[nm p, toJson i]

def tag (s : String) (a : Array Json := #[]) := Json.arr (#[toJson s] ++ a)
def level (us : List Name) : Level → Json
  | .zero => tag "0"
  | .succ l => tag "s" #[level us l]
  | .max l r => tag "max" #[level us l, level us r]
  | .imax l r => tag "imax" #[level us l, level us r]
  | .param n => if us.contains n then tag "u" #[toJson (us.idxOf n)] else tag "param" #[nm n]
  | .mvar _ => tag "invalid"

def bi : BinderInfo → Json
  | .default => toJson 0
  | .implicit => toJson 1
  | .strictImplicit => toJson 2
  | .instImplicit => toJson 3

def tree (us : List Name) : Expr → Json
  | .bvar i => tag "v" #[toJson i]
  | .sort l => tag "sort" #[level us l]
  | .const n ls => tag "c" #[nm n,.arr (ls.map (level us)).toArray]
  | .app f x => tag "@" #[tree us f, tree us x]
  | .lam _ d b k => tag "lam" #[bi k,tree us d,tree us b]
  | .forallE _ d b k => tag "pi" #[bi k,tree us d,tree us b]
  | .letE _ d v b nd => tag "let" #[toJson nd,tree us d,tree us v,tree us b]
  | .lit (.natVal i) => tag "nat" #[toJson i]
  | .lit (.strVal s) => tag "str" #[toJson s]
  | .proj n i v => tag "proj" #[nm n,toJson i,tree us v]
  | .mdata _ e => tree us e
  | _ => tag "invalid"

def scan (file : String) : IO Unit := do
  let (md, _) ← readModuleData file
  for ci in md.constants do
    if ci.name.isInternal || isPrivateName ci.name then continue
    let (k,b) ← match ci with
      | .thmInfo _ => pure ("theorem",Json.null)
      | .defnInfo d => pure ("def",tree d.levelParams d.value)
      | _ => continue
    let row := Json.arr #[toJson file,toJson ci.name.toString,toJson k,
      toJson ci.levelParams.length,tree ci.levelParams ci.type,b]
    IO.println row.compress
end Scan

def main (args : List String) : IO Unit := do
  for path in args do Scan.scan path
