import Lean
import AlephIR.FaithfulExpr
import AlephIR.Sha256

/-!
# `aleph-blind-replay`: rebuild Lean declarations from AlephIR and check them blind

AuthorityEffect: None.

ALEPHIR_REFACTOR_010 (TARGET 010, part 3).

Two subcommands.

`oracle --module M --olean F --records R.jsonl --out O.json`
  Imports `M` (the original `.olean`), decodes every `export-ir-v2` record of
  `M` in `R.jsonl` into a `FaithfulExpr` and a `Lean.Expr`, and checks it
  against the constant stored in the environment (`FaithfulExpr` equality and
  `Expr.equal`, which compares binder names and binder annotations).  Writes
  `O.json`, the held-out oracle: for each constant, its level parameters and
  the faithful encoding of its type (and value for definitions), taken from
  the environment, never from the records.

`replay --records R.jsonl --target N [--import M]... [--search-path D]...
        [--proof archive|statement|term-file:P] [--replay N]... [--oracle O.json]`
  Blind replay.  The environment is built by importing only the `--import`
  modules from the toolchain plus the `--search-path` directories.  Refused
  before any check when: the target's module is imported, the target's
  `.olean` is reachable on the search path, the target constant is already in
  the environment.  The statement (and in-module dependencies the closure
  needs) is decoded from the records, every in-module dependency is added in
  dependency order with `Lean.addDecl` (kernel check), and the target is added
  with the chosen proof:
  * `archive`: the proof term carried by the record (`--include-proofs`);
  * `statement`: no proof; the statement is checked by the kernel as the value
    of an auxiliary definition `N._aleph_statement : Sort _` and nothing is
    asserted under the target's name;
  * `term-file:P`: a replacement proof written as Lean source, elaborated in
    the blind environment against the decoded statement.
  Then: the stored type is `Expr.equal` to the decoded one, the axioms of the
  target are within `{propext, Quot.sound, Classical.choice}`, and, with
  `--oracle`, every replayed constant's faithful encoding equals the oracle's.

The receipt (`aleph_ir.blind-replay-receipt/v1`, one JSON line on stdout) says
`verdict = "blind-replay-verified"` only when every check passed, an oracle
was given and matched, *and* a proof of the target was kernel-checked (proof
mode `archive` or `term-file:P`, or a constant the kernel generated from a
replayed inductive block).  Proof mode `statement` checks no proof: its
verdict is `blind-statement-verified`.  `target_proof` names which it was.
Exit 0 on either verdict, 3 on `blind-replay-kernel-checked-no-oracle`, 2 on
any refusal.

Refused decodings (never approximated): `fvar`/`mvar` nodes, erased `mdata`
(`tree_stats.*.mdata_erased > 0`), universe index out of range, undeclared
universe parameter, binder list length mismatch, binder names that do not
read back to the same string, unknown tags.  Inductive types, constructors
and recursors are replayed as their whole inductive block (`inductDecl`);
in-module axioms, opaque constants, `quot` and unsafe or partial definitions
are refused (`kind-not-replayable`, `unsafe-definition`).
-/

open Lean Elab Meta
open AlephIR.Faithful

namespace AlephIR.Faithful

/-! ## Errors -/

abbrev DecodeM := Except String

def fail {α} (code : String) (detail : String := "") : DecodeM α :=
  throw (if detail.isEmpty then code else code ++ ": " ++ detail)

/-! ## FaithfulExpr ↔ Lean.Expr -/

def FName.toName : FName → Name
  | .anonymous => .anonymous
  | .str p s => .str (FName.toName p) s
  | .num p n => .num (FName.toName p) n

def FName.ofName : Name → FName
  | .anonymous => .anonymous
  | .str p s => .str (FName.ofName p) s
  | .num p n => .num (FName.ofName p) n

def FLevel.toLevel : FLevel → Level
  | .zero => .zero
  | .succ l => .succ (FLevel.toLevel l)
  | .max a b => .max (FLevel.toLevel a) (FLevel.toLevel b)
  | .imax a b => .imax (FLevel.toLevel a) (FLevel.toLevel b)
  | .param n => .param (FName.toName n)

def FLevel.ofLevel : Level → DecodeM FLevel
  | .zero => pure .zero
  | .succ l => return .succ (← FLevel.ofLevel l)
  | .max a b => return .max (← FLevel.ofLevel a) (← FLevel.ofLevel b)
  | .imax a b => return .imax (← FLevel.ofLevel a) (← FLevel.ofLevel b)
  | .param n => pure (.param (FName.ofName n))
  | .mvar _ => fail "level-mvar"

def FBinderInfo.toBI : FBinderInfo → BinderInfo
  | .default => .default
  | .implicit => .implicit
  | .strictImplicit => .strictImplicit
  | .instImplicit => .instImplicit

def FBinderInfo.ofBI : BinderInfo → FBinderInfo
  | .default => .default
  | .implicit => .implicit
  | .strictImplicit => .strictImplicit
  | .instImplicit => .instImplicit

partial def FaithfulExpr.toExpr : FaithfulExpr → Expr
  | .bvar i => .bvar i
  | .sort l => .sort l.toLevel
  | .const n ls => .const (FName.toName n) (ls.map FLevel.toLevel)
  | .app f a => .app f.toExpr a.toExpr
  | .lam n t b bi => .lam (FName.toName n) t.toExpr b.toExpr bi.toBI
  | .forallE n t b bi => .forallE (FName.toName n) t.toExpr b.toExpr bi.toBI
  | .letE n t v b nd => .letE (FName.toName n) t.toExpr v.toExpr b.toExpr nd
  | .lit (.natVal k) => .lit (.natVal k)
  | .lit (.strVal s) => .lit (.strVal s)
  | .proj s i e => .proj (FName.toName s) i e.toExpr

partial def FaithfulExpr.ofExpr : Expr → DecodeM FaithfulExpr
  | .bvar i => pure (.bvar i)
  | .sort l => return .sort (← FLevel.ofLevel l)
  | .const n ls => return .const (FName.ofName n) (← ls.mapM FLevel.ofLevel)
  | .app f a => return .app (← FaithfulExpr.ofExpr f) (← FaithfulExpr.ofExpr a)
  | .lam n t b bi => return .lam (FName.ofName n) (← FaithfulExpr.ofExpr t) (← FaithfulExpr.ofExpr b) (FBinderInfo.ofBI bi)
  | .forallE n t b bi => return .forallE (FName.ofName n) (← FaithfulExpr.ofExpr t) (← FaithfulExpr.ofExpr b) (FBinderInfo.ofBI bi)
  | .letE n t v b nd => return .letE (FName.ofName n) (← FaithfulExpr.ofExpr t) (← FaithfulExpr.ofExpr v) (← FaithfulExpr.ofExpr b) nd
  | .lit (.natVal k) => pure (.lit (.natVal k))
  | .lit (.strVal s) => pure (.lit (.strVal s))
  | .proj s i e => return .proj (FName.ofName s) i (← FaithfulExpr.ofExpr e)
  | .mdata _ _ => fail "mdata-present"
  | .fvar _ => fail "fvar-present"
  | .mvar _ => fail "mvar-present"

/-! ## Canonical JSON of a faithful term (oracle encoding; binder names structured) -/

def FName.json : FName → Json
  | .anonymous => .null
  | .str p s => .arr #[FName.json p, .str s]
  | .num p n => .arr #[FName.json p, toJson n]

def FLevel.json : FLevel → Json
  | .zero => .arr #["0"]
  | .succ l => .arr #["s", FLevel.json l]
  | .max a b => .arr #["max", FLevel.json a, FLevel.json b]
  | .imax a b => .arr #["imax", FLevel.json a, FLevel.json b]
  | .param n => .arr #["param", FName.json n]

def biNat : FBinderInfo → Nat
  | .default => 0 | .implicit => 1 | .strictImplicit => 2 | .instImplicit => 3

partial def FaithfulExpr.json : FaithfulExpr → Json
  | .bvar i => .arr #["v", toJson i]
  | .sort l => .arr #["sort", l.json]
  | .const n ls => .arr #["c", n.json, .arr (ls.map FLevel.json).toArray]
  | .app f a => .arr #["@", f.json, a.json]
  | .lam n t b bi => .arr #["lam", n.json, toJson (biNat bi), t.json, b.json]
  | .forallE n t b bi => .arr #["pi", n.json, toJson (biNat bi), t.json, b.json]
  | .letE n t v b nd => .arr #["let", n.json, toJson nd, t.json, v.json, b.json]
  | .lit (.natVal k) => .arr #["nat", toJson k]
  | .lit (.strVal s) => .arr #["str", .str s]
  | .proj s i e => .arr #["proj", s.json, toJson i, e.json]

end AlephIR.Faithful

namespace AlephIR.BlindReplay

/-! ## export-ir-v2 tree → FaithfulExpr -/

def decodeFName : Json → DecodeM FName
  | .null => pure .anonymous
  | .arr #[p, .str s] => return .str (← decodeFName p) s
  | .arr #[p, n] => do
    let some k := n.getNat?.toOption | fail "malformed-name" n.compress
    return .num (← decodeFName p) k
  | j => fail "malformed-name" j.compress

/-- Binder names are stored as `Name.toString` strings outside the trees.
Read them back component by component (all-digit components are numeric,
as `Name.toString` prints them) and refuse any string that does not print
back to itself: an ambiguous binder name is refused, never guessed. -/
def decodeBinderName (s : String) : DecodeM FName := do
  if s == "[anonymous]" then return .anonymous
  if s.contains '«' || s.contains '»' then fail "binder-name-undecodable" s
  let parts := s.splitOn "."
  let mut n : Name := .anonymous
  for p in parts do
    if p.isEmpty then fail "binder-name-undecodable" s
    if p.all Char.isDigit then n := .num n p.toNat! else n := .str n p
  unless n.toString == s do fail "binder-name-undecodable" s
  -- `Name.toString` does not escape the components of a macro-scoped name
  -- (`x._@.Aleph.0.0.0.0.1.Mark._hyg.3`): the module component `0.0.0.0.1.Mark`
  -- and the numeric components `0`,`0`,... print the same.  Refuse; the
  -- exporter's `--structured-names` field carries the exact name.
  if n.hasMacroScopes then fail "binder-name-ambiguous" s
  return FName.ofName n

def decodeLevel (us : Array Name) : Json → DecodeM FLevel
  | .arr #[.str "0"] => pure .zero
  | .arr #[.str "s", a] => return .succ (← decodeLevel us a)
  | .arr #[.str "max", a, b] => return .max (← decodeLevel us a) (← decodeLevel us b)
  | .arr #[.str "imax", a, b] => return .imax (← decodeLevel us a) (← decodeLevel us b)
  | .arr #[.str "u", i] => do
    let some k := i.getNat?.toOption | fail "malformed-level" i.compress
    let some u := us[k]? | fail "universe-out-of-range" s!"u{k} with {us.size} declared"
    return .param (FName.ofName u)
  | .arr #[.str "param", n] => do
    let nm := FName.toName (← decodeFName n)
    fail "undeclared-universe-param" nm.toString
  | j => fail "malformed-level" j.compress

def decodeBI (j : Json) : DecodeM FBinderInfo :=
  match j.getNat?.toOption with
  | some 0 => pure .default
  | some 1 => pure .implicit
  | some 2 => pure .strictImplicit
  | some 3 => pure .instImplicit
  | _ => fail "malformed-binder-info" j.compress

structure DState where
  binders : Array FName
  next : Nat := 0

abbrev TreeM := StateT DState DecodeM

def nextBinder : TreeM FName := do
  let s ← get
  let some b := s.binders[s.next]? | throw "binder-count-mismatch: tree has more binders than the binder list"
  set { s with next := s.next + 1 }
  return b

def maxTreeDepth : Nat := 20000

partial def decodeTree (us : Array Name) (depth : Nat) (j : Json) : TreeM FaithfulExpr := do
  if depth > maxTreeDepth then throw "tree-too-deep"
  let d := depth + 1
  match j with
  | .arr #[.str "v", i] =>
    let some k := i.getNat?.toOption | throw s!"malformed-tree: {j.compress}"
    pure (.bvar k)
  | .arr #[.str "sort", l] => return .sort (← decodeLevel us l)
  | .arr #[.str "c", n, .arr ls] =>
    let ls' ← StateT.lift (ls.toList.mapM (decodeLevel us))
    return .const (← decodeFName n) ls'
  | .arr #[.str "@", f, a] => return .app (← decodeTree us d f) (← decodeTree us d a)
  | .arr #[.str "lam", bi, t, b] =>
    let n ← nextBinder
    let bi ← decodeBI bi
    let t ← decodeTree us d t
    return .lam n t (← decodeTree us d b) bi
  | .arr #[.str "pi", bi, t, b] =>
    let n ← nextBinder
    let bi ← decodeBI bi
    let t ← decodeTree us d t
    return .forallE n t (← decodeTree us d b) bi
  | .arr #[.str "let", nd, t, v, b] =>
    let n ← nextBinder
    let some nd := nd.getBool?.toOption | throw s!"malformed-tree: {j.compress}"
    let t ← decodeTree us d t
    let v ← decodeTree us d v
    return .letE n t v (← decodeTree us d b) nd
  | .arr #[.str "nat", k] =>
    let some k := k.getNat?.toOption | throw s!"malformed-tree: {j.compress}"
    pure (.lit (.natVal k))
  | .arr #[.str "str", .str s] => pure (.lit (.strVal s))
  | .arr #[.str "proj", n, i, e] =>
    let some k := i.getNat?.toOption | throw s!"malformed-tree: {j.compress}"
    return .proj (← decodeFName n) k (← decodeTree us d e)
  | .arr #[.str "fvar", _] => throw "fvar-present"
  | .arr #[.str "mvar"] => throw "mvar-present"
  | _ => throw s!"malformed-tree: {j.compress.take 200}"

/-- Binder names: the structured list when the record has one (it must agree
with the string list in length and in `toString`), else the strings. -/
def binderList (binders : Json) (structured : Option Json) (lenient := false) : DecodeM (Array FName) := do
  let .arr bs := binders | fail "malformed-binders"
  -- lenient: names do not matter to the caller (it compares with `Expr.eqv`)
  if lenient then return bs.map fun _ => FName.anonymous
  match structured with
  | some (.arr ns) =>
    unless ns.size == bs.size do fail "binder-count-mismatch" "structured and string binder lists differ"
    let mut out := #[]
    for (n, b) in ns.zip bs do
      let f ← decodeFName n
      match b with
      | .arr #[.str str, _] =>
        unless (FName.toName f).toString == str do fail "binder-name-disagrees" str
      | j => fail "malformed-binder" j.compress
      out := out.push f
    return out
  | some j => fail "malformed-structured-names" j.compress
  | none =>
    bs.mapM fun b => match b with
      | .arr #[.str n, _] => decodeBinderName n
      | j => fail "malformed-binder" j.compress

/-- Decode one tree with its binder list; the whole list must be used. -/
def decodeWithBinders (us : Array Name) (tree : Json) (binders : Json)
    (structured : Option Json := none) (lenient := false) : DecodeM FaithfulExpr := do
  let bs ← binderList binders structured lenient
  let (e, s) ← (decodeTree us 0 tree).run { binders := bs }
  unless s.next == bs.size do
    fail "binder-count-mismatch" s!"binder list has {bs.size}, tree used {s.next}"
  return e

/-! ## Records -/

structure Rec where
  name : Name
  module : Name
  kind : String
  levelParams : Array Name
  json : Json
  deriving Inhabited

def jstr (j : Json) (k : String) : Option String := (j.getObjValAs? String k).toOption

def decodeModuleName (s : String) : Name :=
  -- module names in records are `Name.toString` with guillemets, e.g. `Aleph.«0.0.0.0.1.Mark»`
  Id.run do
    let mut out : Name := .anonymous
    let mut cur := ""
    let mut inG := false
    for c in s.toList do
      if c == '«' then inG := true
      else if c == '»' then inG := false
      else if c == '.' && !inG then
        out := .str out cur
        cur := ""
      else cur := cur.push c
    return .str out cur

def Rec.ofJson (j : Json) : DecodeM Rec := do
  let some nameS := jstr j "name" | fail "record-without-name"
  let some modS := jstr j "module" | fail "record-without-module"
  let some kind := jstr j "kind" | fail "record-without-kind"
  let lps := match j.getObjValAs? (Array String) "level_params" with
    | .ok a => a
    | .error _ => #[]
  -- exact names from `structured_names` when present (checked against the
  -- strings), else the strings read back (refused when ambiguous)
  let sn := (j.getObjVal? "structured_names").toOption
  let n ← match sn.bind (fun x => (x.getObjVal? "name").toOption) with
    | some nj =>
      let f ← decodeFName nj
      unless (FName.toName f).toString == nameS do fail "record-name-disagrees" nameS
      pure (FName.toName f)
    | none => match decodeBinderName nameS with
      | .ok f => pure (FName.toName f)
      | .error _ => fail "record-name-undecodable" nameS
  let mut us : Array Name := #[]
  match sn.bind (fun x => (x.getObjVal? "level_params").toOption) with
  | some (.arr ls) =>
    unless ls.size == lps.size do fail "level-param-count-disagrees" nameS
    for (l, u) in ls.zip lps do
      let f ← decodeFName l
      unless (FName.toName f).toString == u do fail "level-param-disagrees" u
      us := us.push (FName.toName f)
  | _ =>
    for u in lps do
      match decodeBinderName u with
      | .ok f => us := us.push (FName.toName f)
      | .error _ => fail "level-param-undecodable" u
  return { name := n, module := decodeModuleName modS, kind, levelParams := us, json := j }

def mdataErased (j : Json) (which : String) : Nat :=
  match (j.getObjVal? "tree_stats").toOption.bind (fun s => (s.getObjVal? which).toOption) with
  | some s => ((s.getObjValAs? Nat "mdata_erased").toOption).getD 0
  | none => 0

def Rec.structured (r : Rec) (field : String) : Option Json :=
  (r.json.getObjVal? "structured_names").toOption.bind (fun x => (x.getObjVal? field).toOption)

def Rec.typeF (r : Rec) : DecodeM FaithfulExpr := do
  if mdataErased r.json "type" > 0 then fail "mdata-erased" "type tree"
  let some t := (r.json.getObjVal? "type_tree").toOption | fail "record-without-type"
  let some b := (r.json.getObjVal? "type_binders").toOption | fail "record-without-binders"
  decodeWithBinders r.levelParams t b (r.structured "type_binders")

def Rec.bodyF (r : Rec) : DecodeM FaithfulExpr := do
  unless jstr r.json "body_status" == some "extracted" do
    fail "body-unavailable" ((jstr r.json "body_status").getD "?")
  if mdataErased r.json "body" > 0 then fail "mdata-erased" "body tree"
  let some t := (r.json.getObjVal? "body_tree").toOption | fail "record-without-body"
  let some b := (r.json.getObjVal? "body_binders").toOption | fail "record-without-binders"
  decodeWithBinders r.levelParams t b (r.structured "body_binders")

def readRecords (path : System.FilePath) : IO (Array Rec × Array String) := do
  let mut out := #[]
  let mut errs := #[]
  for line in (← IO.FS.lines path) do
    if line.all Char.isWhitespace then continue
    match Json.parse line with
    | .error e => errs := errs.push s!"json: {e}"
    | .ok j =>
      if jstr j "schema" != some "export-ir-v2" then continue
      match Rec.ofJson j with
      | .ok r => out := out.push r
      | .error e => errs := errs.push e
  return (out, errs)

/-! ## Running Core/Meta/Term from IO -/

def coreCtx : Core.Context :=
  { fileName := "<aleph-blind-replay>", fileMap := default, maxHeartbeats := 0 }

def runCore {α} (env : Environment) (x : CoreM α) : IO (Except String (α × Environment)) := do
  try
    let (a, s) ← x.toIO coreCtx { env }
    return .ok (a, s.env)
  catch e => return .error (toString e)

def constsOf (e : Expr) : NameSet :=
  e.foldConsts ({} : NameSet) (fun n (s : NameSet) => s.insert n) |>.union <|
    -- projections name their structure; the structure must exist too
    (Id.run do
      let mut acc : NameSet := {}
      let mut work := #[e]
      while true do
        let some x := work.back? | break
        work := work.pop
        match x with
        | .proj s _ v => acc := acc.insert s; work := work.push v
        | .app f a => work := work.push a |>.push f
        | .lam _ t b _ | .forallE _ t b _ => work := work.push b |>.push t
        | .letE _ t v b _ => work := work.push b |>.push v |>.push t
        | .mdata _ v => work := work.push v
        | _ => pure ()
      return acc)

def approvedAxioms : List Name := [``propext, ``Quot.sound, ``Classical.choice]

/-! ## oracle -/

/-- First place where two terms differ (for mismatch reports). -/
partial def firstDiff : Expr → Expr → String
  | .app f a, .app f' a' => if f.equal f' then firstDiff a a' else firstDiff f f'
  | .lam n t b bi, .lam n' t' b' bi' | .forallE n t b bi, .forallE n' t' b' bi' =>
    if n != n' then s!"binder name {n} vs {n'}" else if bi != bi' then "binder info"
    else if t.equal t' then firstDiff b b' else firstDiff t t'
  | .letE n t v b _, .letE n' t' v' b' _ =>
    if n != n' then s!"let name {n} vs {n'}" else if !t.equal t' then firstDiff t t'
    else if !v.equal v' then firstDiff v v' else firstDiff b b'
  | .proj _ _ e, .proj _ _ e' => firstDiff e e'
  | a, b => s!"{a.ctorName}:{(toString a).take 80} vs {b.ctorName}:{(toString b).take 80}"


/-! ## Import-closure artifact manifest (review 1872 F2)

The oracle records, for every module its environment loads except the
target module, either `toolchain` (its `.olean` resolves under the
toolchain's `lib/lean`, bound by the compiler githash) or the SHA-256 of
each of its `.olean`, `.olean.server`, `.olean.private` files.  Replay
recomputes the manifest of its own environment and refuses before any kernel
work when a module it loads is outside the oracle's closure
(`import-outside-oracle-closure`), when a shard digest differs
(`upstream-artifact-mismatch`), or when the githash differs
(`toolchain-mismatch`).  Without this, a changed upstream definition replays
under the same `oracle: matched` verdict. -/

def toolchainLib : IO System.FilePath := do
  IO.FS.realPath ((← findSysroot) / "lib" / "lean")

def underDir (dir path : System.FilePath) : Bool :=
  let d := dir.toString
  let p := path.toString
  p == d || p.startsWith (d ++ toString System.FilePath.pathSeparator)

/-- Manifest of every loaded module except `skip`, as JSON. -/
def artifactManifest (env : Environment) (skip : Name) : IO Json := do
  let lib ← toolchainLib
  let mut tool : Array String := #[]
  let mut arts : Array Json := #[]
  for m in env.header.moduleNames do
    if m == skip then continue
    let f ← findOLean m
    let real ← IO.FS.realPath f
    if underDir lib real then
      tool := tool.push m.toString
    else
      for (role, path) in [("olean", real.toString), ("olean.server", real.toString ++ ".server"),
          ("olean.private", real.toString ++ ".private")] do
        if ← System.FilePath.pathExists path then
          let b ← IO.FS.readBinFile path
          arts := arts.push (Json.mkObj [("module", toJson m.toString), ("role", toJson role),
            ("sha256", toJson (ExportIR.Sha256.hex b))])
  return Json.mkObj [
    ("schema", toJson "aleph_ir.artifact-manifest/v1"),
    ("lean_githash", toJson Lean.githash),
    ("toolchain_modules", toJson (tool.qsort (· < ·))),
    ("artifacts", .arr arts)]

/-- Check the replay environment's manifest against the oracle's.  `none`
when it agrees, else `(code, detail)`. -/
def checkManifest (oracle replay : Json) : Option (String × String) := Id.run do
  let gh := fun (j : Json) => (j.getObjValAs? String "lean_githash").toOption
  if gh oracle != gh replay then
    return some ("toolchain-mismatch", s!"oracle {gh oracle}, replay {gh replay}")
  let tools := fun (j : Json) => ((j.getObjValAs? (Array String) "toolchain_modules").toOption).getD #[]
  let ot := tools oracle
  for m in tools replay do
    unless ot.contains m do
      return some ("import-outside-oracle-closure", s!"toolchain module {m}")
  let field := fun (a : Json) (k : String) => (a.getObjValAs? String k).toOption
  let arts : Json → List (String × String × String) := fun j => match j.getObjValD "artifacts" with
    | .arr xs => xs.toList.filterMap fun (a : Json) =>
        match field a "module", field a "role", field a "sha256" with
        | some m, some r, some h => some (m, r, h)
        | _, _, _ => none
    | _ => []
  let oa := arts oracle
  for (m, r, h) in arts replay do
    unless oa.any (fun (m', _, _) => m' == m) do
      return some ("import-outside-oracle-closure", s!"{m}")
    match oa.find? (fun (m', r', _) => m' == m && r' == r) with
    | none => return some ("upstream-artifact-mismatch", s!"{m} {r}: not in the oracle manifest")
    | some (_, _, h') =>
      unless h == h' do return some ("upstream-artifact-mismatch", s!"{m} {r}: {h} vs oracle {h'}")
  return none

def manifestDigest (j : Json) : String :=
  ExportIR.Sha256.hex j.compress.toUTF8

def oracleMain (module : Name) (olean : String) (records : String) (out : String) : IO UInt32 := do
  let sysroot ← findSysroot
  let some root := (System.FilePath.mk olean).parent.bind (fun p => Id.run do
      -- the library root is the directory that `module`'s path is relative to
      let mut cur := some p
      for _ in [1:module.getNumParts] do cur := cur.bind (·.parent)
      return cur)
    | IO.eprintln "cannot locate library root"; return 2
  initSearchPath sysroot [root]
  let found ← findOLean module
  unless (← IO.FS.realPath found) == (← IO.FS.realPath olean) do
    IO.eprintln s!"search path resolves {module} to {found}, not {olean}"; return 2
  let env0 ← importModules #[{ module }] {} (loadExts := false) (level := .private)
  let env := env0.setExporting false
  let (recs, errs) ← readRecords records
  let mut entries : Array (String × Json) := #[]
  let mut typeExact := 0
  let mut bodyExact := 0
  let mut bodyChecked := 0
  let mut mismatches : Array String := #[]
  let mut refusals : Std.HashMap String Nat := {}
  let mut absorbed := 0
  let mut considered := 0
  for r in recs do
    unless r.module == module do continue
    let some ci := env.find? r.name
      | mismatches := mismatches.push s!"{r.name}: not in environment"; continue
    considered := considered + 1
    -- oracle entry from the environment (never from the record)
    match FaithfulExpr.ofExpr ci.type with
    | .error e => refusals := refusals.insert ("oracle-" ++ e) (refusals.getD ("oracle-" ++ e) 0 + 1)
    | .ok fty =>
      if (toAbsorbed FName.dotted FName.ofDotted fty).isSome then absorbed := absorbed + 1
      let mut fields : List (String × Json) := [
        ("level_params", toJson (ci.levelParams.map Name.toString)),
        -- `Name.toString` is ambiguous on hygienic universe names
        ("level_params_structured", toJson (ci.levelParams.toArray.map fun u => (FName.ofName u).json)),
        ("type", fty.json)]
      if let some v := ci.value? (allowOpaque := true) then
        if let .ok fv := FaithfulExpr.ofExpr v then fields := fields ++ [("value", fv.json)]
      entries := entries.push (r.name.toString, Json.mkObj fields)
    -- decode the record and compare
    match r.typeF with
    | .error e =>
      let code := (e.splitOn ":").head!
      refusals := refusals.insert code (refusals.getD code 0 + 1)
    | .ok f =>
      let e := f.toExpr
      unless ci.levelParams == r.levelParams.toList do
        mismatches := mismatches.push s!"{r.name}: level params"
      let sameF := match FaithfulExpr.ofExpr ci.type with
        | .ok g => g == f
        | .error _ => false
      if e.equal ci.type && sameF then typeExact := typeExact + 1
      else mismatches := mismatches.push s!"{r.name}: type ({firstDiff e ci.type})"
    if jstr r.json "body_status" == some "extracted" then
      match r.bodyF, ci.value? (allowOpaque := true) with
      | .ok f, some v =>
        bodyChecked := bodyChecked + 1
        if f.toExpr.equal v then bodyExact := bodyExact + 1
        else mismatches := mismatches.push s!"{r.name}: body ({firstDiff f.toExpr v})"
      | .error e, _ =>
        let code := "body-" ++ (e.splitOn ":").head!
        refusals := refusals.insert code (refusals.getD code 0 + 1)
      | .ok _, none => mismatches := mismatches.push s!"{r.name}: body without value"
  let imports := match env.getModuleIdx? module with
    | some idx => (env.header.moduleData[idx.toNat]!).imports.map (fun (i : Import) => i.module.toString)
    | none => #[]
  let manifest ← artifactManifest env module
  let oracle := Json.mkObj [
    ("schema", "aleph_ir.blind-replay-oracle/v2"),
    ("module", toJson module.toString),
    ("module_imports", toJson imports),
    ("artifact_manifest", manifest),
    ("constants", Json.mkObj entries.toList)]
  IO.FS.writeFile out (oracle.compress ++ "\n")
  let summary := Json.mkObj [
    ("schema", "aleph_ir.blind-replay-oracle-summary/v1"),
    ("module", toJson module.toString),
    ("records", toJson considered),
    ("type_exact", toJson typeExact),
    ("body_checked", toJson bodyChecked),
    ("body_exact", toJson bodyExact),
    ("types_in_absorbed_fragment", toJson absorbed),
    ("refusals", Json.mkObj (refusals.toList.map fun (k, v) => (k, toJson v))),
    ("mismatches", toJson mismatches),
    ("record_errors", toJson errs)]
  IO.println summary.compress
  return if mismatches.isEmpty && errs.isEmpty then 0 else 1

/-! ## replay -/

structure Opts where
  records : String := ""
  target : String := ""
  targetsFile : Option String := none
  imports : Array Name := #[]
  searchPaths : Array String := #[]
  proof : String := "archive"
  extra : Array String := #[]
  oracle : Option String := none
  statementFrom : Option String := none
  deriving Inhabited

structure Replayed where
  name : Name
  kind : String
  source : String

def receipt (o : Opts) (fields : List (String × Json)) : Json :=
  Json.mkObj ([("schema", Json.str "aleph_ir.blind-replay-receipt/v1"),
    ("target", toJson o.target), ("proof_mode", toJson o.proof),
    ("imports", toJson (o.imports.map Name.toString)),
    ("search_paths", toJson o.searchPaths)] ++ fields)

def refuse (o : Opts) (code : String) (detail : String) (more : List (String × Json) := []) : IO UInt32 := do
  IO.println (receipt o ([("verdict", Json.str "refused"), ("refusal", toJson code), ("detail", toJson detail)] ++ more)).compress
  return 2

def codeOf (e : String) : String := (e.splitOn ":").head!

/-- An inductive block from the records: the inductives of `all`, their
constructors (in `ctors` order), and the recursors present in the records. -/
structure Block where
  inds : Array Rec
  ctors : Array (Array Rec)
  recs : Array Rec
  deriving Inhabited

def Block.members (b : Block) : Array Name :=
  b.inds.map (·.name) ++ (b.ctors.foldl (· ++ ·) #[]).map (·.name) ++ b.recs.map (·.name)

def strList (j : Json) (k : String) : Array String :=
  ((j.getObjValAs? (Array String) k).toOption).getD #[]

def blockOf (byStr : Std.HashMap String Rec) (r : Rec) : Except String Block := do
  let extra := (r.json.getObjVal? "extra").toOption.getD (Json.mkObj [])
  let all := strList extra "all"
  if all.isEmpty then throw s!"malformed-inductive: {r.name} has no `all`"
  let mut inds := #[]
  let mut ctors := #[]
  let mut recs := #[]
  for i in all do
    let some ir := byStr[i]? | throw s!"missing-upstream-constant: {i}"
    unless ir.kind == "inductive" do throw s!"malformed-inductive: {i} is {ir.kind}"
    let iextra := (ir.json.getObjVal? "extra").toOption.getD (Json.mkObj [])
    if (iextra.getObjValAs? Bool "is_unsafe").toOption != some false then
      throw s!"unsafe-inductive: {i}"
    let mut cs := #[]
    for c in strList iextra "ctors" do
      let some cr := byStr[c]? | throw s!"missing-upstream-constant: {c}"
      unless cr.kind == "ctor" do throw s!"malformed-inductive: {c} is {cr.kind}"
      cs := cs.push cr
    inds := inds.push ir
    ctors := ctors.push cs
    if let some rr := byStr[i ++ ".rec"]? then
      if rr.kind == "recursor" then recs := recs.push rr
  return { inds, ctors, recs }

/-- The record that is replayed for `r`: constructors and recursors are added
by the kernel together with their inductive, so they stand for its block. -/
def unitOf (byStr : Std.HashMap String Rec) (r : Rec) : Except String Rec := do
  match r.kind with
  | "def" | "theorem" | "inductive" => pure r
  | "ctor" =>
    let extra := (r.json.getObjVal? "extra").toOption.getD (Json.mkObj [])
    let some i := jstr extra "induct" | throw s!"malformed-ctor: {r.name}"
    let some ir := byStr[i]? | throw s!"missing-upstream-constant: {i}"
    pure ir
  | "recursor" =>
    let extra := (r.json.getObjVal? "extra").toOption.getD (Json.mkObj [])
    let some i := (strList extra "all")[0]? | throw s!"malformed-recursor: {r.name}"
    let some ir := byStr[i]? | throw s!"missing-upstream-constant: {i}"
    pure ir
  | k => throw s!"kind-not-replayable: {r.name} is {k}"

/-- Constants a replay unit needs, and the names it adds. -/
def unitDeps (byStr : Std.HashMap String Rec) (r : Rec) : Except String (Array Name × Array Name) := do
  match r.kind with
  | "inductive" =>
    let b ← blockOf byStr r
    let members := b.members
    let mut deps : NameSet := {}
    for i in b.inds do deps := deps.union (constsOf (← i.typeF).toExpr)
    for cs in b.ctors do
      for c in cs do deps := deps.union (constsOf (← c.typeF).toExpr)
    return (deps.toArray.filter (fun d => !members.contains d), members)
  | _ =>
    let ty ← r.typeF
    let body ← r.bodyF
    return ((constsOf ty.toExpr).toArray ++ (constsOf body.toExpr).toArray, #[r.name])

/-- In-module closure in dependency order (post-order DFS); upstream names
must already be in the environment. -/
partial def closure (env : Environment) (byName : Std.HashMap Name Rec)
    (byStr : Std.HashMap String Rec) (target : Name)
    (rootDeps : Array Name) (extra : Array Name) :
    Except String (Array Name × NameSet) := do
  let mut order : Array Name := #[]
  let mut done : NameSet := {}
  let mut upstream : NameSet := {}
  -- explicit stack: (name, expanded?)
  let mut stack : Array (Name × Bool) := (extra.reverse ++ rootDeps.reverse).map (·, false)
  let mut onPath : NameSet := {}
  let mut members : Std.HashMap Name (Array Name) := {}
  while true do
    let some (n, expanded) := stack.back? | break
    stack := stack.pop
    if expanded then
      onPath := onPath.erase n
      unless done.contains n do
        for m in members.getD n #[n] do done := done.insert m
        order := order.push n
      continue
    if done.contains n then continue
    if n == target then throw s!"circular-replay: {n}"
    if env.contains n then
      upstream := upstream.insert n
      continue
    let some r0 := byName[n]? | throw s!"missing-upstream-constant: {n}"
    let r ← unitOf byStr r0
    if done.contains r.name then continue
    if onPath.contains r.name then throw s!"circular-replay: {r.name}"
    let (deps, ms) ← unitDeps byStr r
    if ms.contains target then throw s!"circular-replay: {target}"
    members := members.insert r.name ms
    onPath := onPath.insert r.name
    stack := stack.push (r.name, true)
    for d in deps do
      unless done.contains d do stack := stack.push (d, false)
  return (order, upstream)

def hintsOf (r : Rec) : ReducibilityHints :=
  match (r.json.getObjVal? "reducibility_hints").toOption with
  | some h =>
    match jstr h "kind", (h.getObjValAs? Nat "height").toOption with
    | some "abbrev", _ => .abbrev
    | some "opaque", _ => ReducibilityHints.opaque
    | some "regular", some k => .regular k.toUInt32
    | _, _ => ReducibilityHints.opaque
  | none => ReducibilityHints.opaque

def declOf (r : Rec) (byStr : Std.HashMap String Rec := {}) : Except String Declaration := do
  if r.kind == "inductive" then
    let b ← blockOf byStr r
    let extra := (r.json.getObjVal? "extra").toOption.getD (Json.mkObj [])
    let some np := (extra.getObjValAs? Nat "num_params").toOption | throw s!"malformed-inductive: {r.name}"
    let mut types : List InductiveType := []
    for (i, cs) in b.inds.zip b.ctors do
      unless i.levelParams == r.levelParams do throw s!"malformed-inductive: level params of {i.name}"
      let ctors ← cs.toList.mapM fun c => do
        unless c.levelParams == r.levelParams do throw s!"malformed-inductive: level params of {c.name}"
        pure ({ name := c.name, type := (← c.typeF).toExpr } : Constructor)
      types := types ++ [{ name := i.name, type := (← i.typeF).toExpr, ctors }]
    return .inductDecl r.levelParams.toList np types false
  let ty := (← r.typeF).toExpr
  let v := (← r.bodyF).toExpr
  match r.kind with
  | "def" =>
    unless jstr r.json "safety" == some "safe" do throw s!"unsafe-definition: {r.name}"
    pure <| .defnDecl { name := r.name, levelParams := r.levelParams.toList, type := ty, value := v,
                        hints := hintsOf r, safety := .safe, all := [r.name] }
  | "theorem" =>
    pure <| .thmDecl { name := r.name, levelParams := r.levelParams.toList, type := ty, value := v,
                       all := [r.name] }
  | k => throw s!"kind-not-replayable: {r.name} is {k}"

def elabProof (src : String) (us : List Name) (ty : Expr) : TermElabM Expr := do
  let stx ← match Parser.runParserCategory (← getEnv) `term src "<replacement-proof>" with
    | .ok s => pure s
    | .error e => throwError "replacement-proof-parse: {e}"
  Term.setLevelNames us
  let e ← Term.elabTermEnsuringType stx ty
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  -- An elaboration error is logged, not thrown, and the term gets `sorryAx`:
  -- refuse it here so the refusal names the cause.
  let log ← Core.getMessageLog
  if log.hasErrors then
    let first ← match log.toList.find? (·.severity == .error) with
      | some m => m.data.toString
      | none => pure ""
    throwError "replacement-proof-elab-error: {first.take 200}"
  if e.hasSorry then throwError "replacement-proof-elab-error: sorry"
  if e.hasMVar || e.hasFVar then throwError "replacement-proof-incomplete"
  return e

/-- Rename universe parameters without touching the level algebra.
`Expr.instantiateLevelParams` rebuilds every `max`/`imax` it passes through
with the simplifying constructors, so `Sort (max 1 (u_2+1))` comes back as
`Sort (v+1)`: equal levels, different expressions. A structural comparison
after renaming must not see that (phase 10.1F, `Aleph.ImageFactor.SubtypeImage`). -/
partial def renameLevelExact (m : List (Name × Level)) : Level → Level
  | .zero => .zero
  | .succ l => .succ (renameLevelExact m l)
  | .max a b => .max (renameLevelExact m a) (renameLevelExact m b)
  | .imax a b => .imax (renameLevelExact m a) (renameLevelExact m b)
  | .param n => (m.lookup n).getD (.param n)
  | l => l

def renameLevelsExact (e : Expr) (us : List Name) (vs : List Level) : Expr :=
  let m := us.zip vs
  e.replace fun
    | .sort l => some (.sort (renameLevelExact m l))
    | .const n ls => some (.const n (ls.map (renameLevelExact m)))
    | _ => none

/-- Erase binder names in the oracle's canonical encoding (same as `eraseNames`). -/
partial def eraseJsonNames : Json → Json
  | .arr #[.str "lam", _, bi, t, b] => .arr #["lam", .null, bi, eraseJsonNames t, eraseJsonNames b]
  | .arr #[.str "pi", _, bi, t, b] => .arr #["pi", .null, bi, eraseJsonNames t, eraseJsonNames b]
  | .arr #[.str "let", _, nd, t, v, b] => .arr #["let", .null, nd, eraseJsonNames t, eraseJsonNames v, eraseJsonNames b]
  | .arr #[.str "@", f, a] => .arr #["@", eraseJsonNames f, eraseJsonNames a]
  | .arr #[.str "proj", s, i, e] => .arr #["proj", s, i, eraseJsonNames e]
  | j => j

partial def countBinders : Json → Nat
  | .arr #[.str "lam", _, t, b] | .arr #[.str "pi", _, t, b] => 1 + countBinders t + countBinders b
  | .arr #[.str "let", _, t, v, b] => 1 + countBinders t + countBinders v + countBinders b
  | .arr #[.str "@", f, a] => countBinders f + countBinders a
  | .arr #[.str "proj", _, _, e] => countBinders e
  | _ => 0

/-- A statement rebuilt from an archive entry (`aleph-ir archive-statements`):
`{"name": nm, "level_count": k, "type_tree": tree}`.  Universe parameters are
named `u_1 .. u_k`, binders are anonymous. -/
def archiveStatement (path : String) (target : Name) : IO (Except String (FaithfulExpr × List Name)) := do
  let want := FName.ofName target
  let mut found : Option Json := none
  for line in (← IO.FS.lines path) do
    if line.all Char.isWhitespace then continue
    let .ok j := Json.parse line | return .error s!"archive-statement-unreadable: {line.take 80}"
    let some nj := (j.getObjVal? "name").toOption | return .error "archive-statement-unreadable: no name"
    -- archives name entries by `Name.toString` (Phase 09) or structurally
    let hit := match nj with
      | .str str => str == target.toString
      | _ => match decodeFName nj with | .ok f => f == want | .error _ => false
    if hit then
      if found.isSome then return .error s!"archive-statement-duplicate: {target}"
      found := some j
  let some j := found | return .error s!"archive-statement-missing: {target}"
  let some k := (j.getObjValAs? Nat "level_count").toOption | return .error "archive-statement-unreadable: level_count"
  let some t := (j.getObjVal? "type_tree").toOption | return .error "archive-statement-unreadable: type_tree"
  let us := (List.range k).map fun i => Name.mkSimple s!"u_{i+1}"
  let anon := Json.arr ((List.replicate (countBinders t) (Json.arr #["[anonymous]", toJson 0])).toArray)
  return (decodeWithBinders us.toArray t anon (lenient := true)).map (·, us)

/-- Batch mode (`--targets-file`) reads the records and imports the modules
once; every target then starts from that same imported environment (an
`Environment` is a value: one target's additions never reach the next). -/
structure Cache where
  recs : Option (Array Rec × Array String) := none
  env : Option Environment := none
  /-- manifest of the imported environment (computed once per process) -/
  manifest : Option Json := none

def replayMain (o : Opts) (cache : IO.Ref Cache) : IO UInt32 := do
  let (recs, errs) ← match (← cache.get).recs with
    | some x => pure x
    | none => do
      let x ← readRecords o.records
      cache.modify ({ · with recs := some x })
      pure x
  unless errs.isEmpty do return ← refuse o "record-errors" (", ".intercalate errs.toList)
  let mut byName : Std.HashMap Name Rec := {}
  let mut byStr : Std.HashMap String Rec := {}
  let mut strCount : Std.HashMap String Nat := {}
  for r in recs do
    if byName.contains r.name then return ← refuse o "duplicate-record" r.name.toString
    byName := byName.insert r.name r
    let str := (jstr r.json "name").get!
    byStr := byStr.insert str r
    strCount := strCount.insert str (strCount.getD str 0 + 1)
  -- the target is named by its record's `name` string: an exact match picks
  -- the record (and so its structured name); a string two records share is
  -- refused; otherwise the string must decode unambiguously
  let targetName ← match strCount.getD o.target 0 with
    | 1 => pure byStr[o.target]!.name
    | 0 =>
      match decodeBinderName o.target with
      | .ok f => pure (FName.toName f)
      | .error e => return ← refuse o "target-name-undecodable" e
    | _ => return ← refuse o "target-name-ambiguous" o.target
  let some tr := byName[targetName]? | return ← refuse o "target-not-in-records" o.target
  -- inductives, constructors and recursors are added by the kernel from their
  -- inductive block: the block is replayed and the stored type is compared
  let isBlock := tr.kind == "inductive" || tr.kind == "ctor" || tr.kind == "recursor"
  unless tr.kind == "def" || tr.kind == "theorem" || isBlock do
    return ← refuse o "kind-not-replayable" s!"{targetName} is {tr.kind}"
  if isBlock && o.proof.startsWith "term-file:" then
    return ← refuse o "replacement-proof-for-non-theorem" tr.kind
  let targetModule := tr.module
  if o.imports.contains targetModule then
    return ← refuse o "target-module-imported" targetModule.toString
  let sysroot ← findSysroot
  initSearchPath sysroot (o.searchPaths.toList.map System.FilePath.mk)
  -- the original artifact must be unreachable
  let reachable ← try pure (some (← findOLean targetModule)) catch _ => pure none
  if let some p := reachable then
    if ← p.pathExists then
      return ← refuse o "target-olean-reachable" p.toString
  let needExts := o.proof.startsWith "term-file:"
  let imps := o.imports.map fun m => ({ module := m } : Import)
  let env0 ← match (← cache.get).env with
    | some e => pure e
    | none =>
      let e ← try importModules imps {} (loadExts := needExts) (level := .private)
        catch e => return ← refuse o "import-failed" (toString e)
      cache.modify ({ · with env := some e })
      pure e
  let env := env0.setExporting false
  let loaded := env.header.moduleNames
  if loaded.contains targetModule then
    return ← refuse o "target-module-loaded" targetModule.toString
  -- review 1872 F2: the replay environment must be the oracle's import closure
  let replayManifest ← match (← cache.get).manifest with
    | some m => pure m
    | none => do
      let m ← artifactManifest env targetModule
      cache.modify ({ · with manifest := some m })
      pure m
  let manifestSha := manifestDigest replayManifest
  let mut oracleJson : Option Json := none
  if let some op := o.oracle then
    let oj ← match Json.parse (← IO.FS.readFile op) with
      | .ok j => pure j
      | .error e => return ← refuse o "oracle-unreadable" e
    unless (oj.getObjValAs? String "schema").toOption == some "aleph_ir.blind-replay-oracle/v2" do
      return ← refuse o "oracle-without-artifact-manifest" "oracle schema is not aleph_ir.blind-replay-oracle/v2"
    unless (oj.getObjValAs? String "module").toOption == some targetModule.toString do
      return ← refuse o "oracle-module-mismatch"
        s!"oracle for {(oj.getObjValAs? String "module").toOption.getD "?"}, target module {targetModule}"
    let some om := (oj.getObjVal? "artifact_manifest").toOption
      | return ← refuse o "oracle-without-artifact-manifest" "no artifact_manifest"
    if let some (code, detail) := checkManifest om replayManifest then
      return ← refuse o code detail [("artifact_manifest_sha256", toJson manifestSha)]
    oracleJson := some oj
  if env.contains targetName then
    return ← refuse o "target-already-present" targetName.toString
  -- decode the statement: from the record, or from an archive entry
  -- (`--statement-from`: name, level count and type tree only; no binder or
  -- universe names, which the archive does not carry)
  let fromArchive := o.statementFrom.isSome
  if tr.kind == "def" && jstr tr.json "safety" != some "safe" then
    return ← refuse o "unsafe-definition" s!"{targetName} is {(jstr tr.json "safety").getD "?"}"
  let (tyF, us) ← match o.statementFrom with
    | none =>
      match tr.typeF with
      | .ok f => pure (f, tr.levelParams.toList)
      | .error e => return ← refuse o (codeOf e) e
    | some sp =>
      match ← archiveStatement sp targetName with
      | .ok x => pure x
      | .error e => return ← refuse o (codeOf e) e
  let ty := tyF.toExpr
  -- proof deps
  let (proofDeps, archiveProof) ← match (if isBlock then "statement" else o.proof) with
    | "archive" =>
      match tr.bodyF with
      | .ok b => pure ((constsOf b.toExpr).toArray, some b.toExpr)
      | .error e => return ← refuse o (codeOf e) e
    | _ => pure (#[], none)
  let mut extra : Array Name := #[]
  for x in o.extra do
    match decodeBinderName x with
    | .ok f => extra := extra.push (FName.toName f)
    | .error e => return ← refuse o "replay-name-undecodable" e
  let (order, upstream) ← match closure env byName byStr (if isBlock then .anonymous else targetName)
      (if isBlock then #[targetName] else (constsOf ty).toArray ++ proofDeps) extra with
    | .ok x => pure x
    | .error e => return ← refuse o (codeOf e) e
  -- add the in-module closure
  let mut env := env
  let mut replayed : Array Json := #[]
  for n in order do
    let r := byName[n]!
    let d ← match declOf r byStr with
      | .ok d => pure d
      | .error e => return ← refuse o (codeOf e) e
    match ← runCore env (addDecl d) with
    | .ok ((), env') =>
      env := env'
      let ms := if r.kind == "inductive" then
          (match blockOf byStr r with | .ok b => b.members | .error _ => #[n]) else #[n]
      replayed := replayed.push (Json.mkObj [("name", toJson n.toString), ("kind", toJson r.kind),
        ("source", "archive"), ("adds", toJson (ms.map Name.toString))])
    | .error e => return ← refuse o "kernel-rejected-dependency" s!"{n}: {e}"
  -- the target
  let addTarget : CoreM Name := do
    if isBlock then return targetName
    match o.proof, archiveProof with
    | "archive", some body =>
      if fromArchive then
        -- the archive's statement, proved by the record's proof term: the
        -- proof's universe parameters are renamed positionally to the
        -- archive's `u_1 .. u_k`, and the kernel checks it against the
        -- archive statement, not against the record's
        unless tr.levelParams.size == us.length do
          throwError "archive-universe-count-differs: record {tr.levelParams.size}, archive {us.length}"
        let v := body.instantiateLevelParams tr.levelParams.toList (us.map Level.param)
        match tr.kind with
        | "theorem" =>
          addDecl (.thmDecl { name := targetName, levelParams := us, type := ty, value := v, all := [targetName] })
        | "def" =>
          addDecl (.defnDecl { name := targetName, levelParams := us, type := ty, value := v,
                               hints := hintsOf tr, safety := .safe, all := [targetName] })
        | k => throwError "kind-not-replayable: {targetName} is {k}"
        return targetName
      else
      -- the target's own kind decides the declaration (definition or theorem)
      match declOf tr with
      | .ok d => addDecl d
      | .error e => throwError "{e}"
      return targetName
    | "statement", _ =>
      let lvl ← MetaM.run' do
        let s ← inferType ty
        let s ← whnf s
        match s with
        | .sort l =>
          -- a theorem's statement must be a proposition
          if tr.kind == "theorem" && !(← isLevelDefEq l levelZero) then
            throwError "theorem-statement-not-a-proposition"
          pure l
        | _ => throwError "statement-not-a-type"
      let aux := targetName ++ `_aleph_statement
      addDecl (.defnDecl { name := aux, levelParams := us, type := .sort lvl, value := ty,
                           hints := ReducibilityHints.opaque, safety := .safe, all := [aux] })
      return aux
    | p, _ =>
      if p.startsWith "term-file:" then
        unless tr.kind == "theorem" do throwError "replacement-proof-for-non-theorem: {tr.kind}"
        let path : String := (p.drop "term-file:".length).toString
        let src ← IO.FS.readFile path
        let v ← (elabProof src us ty).run' |>.run'
        addDecl (.thmDecl { name := targetName, levelParams := us, type := ty, value := v, all := [targetName] })
        return targetName
      else throwError "unknown-proof-mode {p}"
  let (addedName, envT) ← match ← runCore env addTarget with
    | .ok x => pure x
    | .error e => return ← refuse o "target-rejected" e [("replayed", toJson replayed)]
  -- stored statement is exactly the decoded one
  let added := addedName.toString
  env := envT
  let storedOk : Bool := match env.find? addedName with
    | some ci =>
      if isBlock && fromArchive then
        -- the kernel generated this constant from the replayed block; the
        -- archive statement must be it, modulo binder and universe names
        ci.levelParams.length == us.length &&
          (match FaithfulExpr.ofExpr (renameLevelsExact ci.type ci.levelParams (us.map Level.param)) with
           | .ok f => eraseNames f == eraseNames tyF
           | .error _ => false)
      else if o.proof == "statement" && !isBlock then ci.value?.any (·.equal ty) else ci.type.equal ty
    | none => false
  unless storedOk do return ← refuse o "stored-statement-differs" added
  -- axioms
  let axE ← runCore env (collectAxioms addedName)
  let axs ← match axE with
    | .ok (a, _) => pure a
    | .error e => return ← refuse o "axiom-census-failed" e
  for a in axs do
    unless approvedAxioms.contains a do
      return ← refuse o "unapproved-axiom" a.toString [("axioms", toJson (axs.map Name.toString))]
  -- oracle
  let mut oracleStatus := "not-checked"
  let mut oracleMismatch : Array String := #[]
  if let some oj := oracleJson then
    let consts := (oj.getObjVal? "constants").toOption.getD (Json.mkObj [])
    let check (n : Name) (withValue : Bool) : Except String Unit := do
      let some ci := env.find? n | throw s!"{n}: not added"
      let some ent := (consts.getObjVal? n.toString).toOption | throw s!"{n}: not in oracle"
      let f ← FaithfulExpr.ofExpr ci.type
      unless (ent.getObjVal? "type").toOption == some f.json do throw s!"{n}: type"
      unless (ent.getObjValAs? (Array String) "level_params").toOption ==
          some (ci.levelParams.map Name.toString).toArray do throw s!"{n}: level params"
      if withValue then
        let some v := ci.value? (allowOpaque := true) | throw s!"{n}: no value"
        let fv ← FaithfulExpr.ofExpr v
        unless (ent.getObjVal? "value").toOption == some fv.json do throw s!"{n}: value"
    -- the target statement (statement mode: the statement is the aux value)
    if fromArchive then
      -- statement correspondence: equal after renaming universe parameters
      -- positionally and erasing binder names (`FaithfulExpr.eraseNames`)
      match (consts.getObjVal? targetName.toString).toOption with
      | none => oracleMismatch := oracleMismatch.push s!"{targetName}: not in oracle"
      | some ent =>
        let ols := ((ent.getObjValAs? (Array String) "level_params").toOption).getD #[]
        if ols.size != us.length then
          oracleMismatch := oracleMismatch.push s!"{targetName}: universe count {us.length} vs {ols.size}"
        else
          let mut olsN : Array Name := #[]
          match (ent.getObjVal? "level_params_structured").toOption with
          | some (.arr js) =>
            for u in js do
              match decodeFName u with
              | .ok f => olsN := olsN.push (FName.toName f)
              | .error e => oracleMismatch := oracleMismatch.push e
          | _ =>
            for u in ols do
              match decodeBinderName u with
              | .ok f => olsN := olsN.push (FName.toName f)
              | .error e => oracleMismatch := oracleMismatch.push e
          let renamed := renameLevelsExact ty us (olsN.toList.map Level.param)
          match FaithfulExpr.ofExpr renamed, (ent.getObjVal? "type").toOption with
          | .ok f, some oj =>
            unless eraseJsonNames oj == (eraseNames f).json do
              oracleMismatch := oracleMismatch.push s!"{targetName}: statement (modulo binder and universe names)"
          | .error e, _ => oracleMismatch := oracleMismatch.push e
          | _, none => oracleMismatch := oracleMismatch.push s!"{targetName}: oracle without type"
          -- archive proof: the proof term itself, with universes renamed back
          if o.proof == "archive" && !isBlock then
            match env.find? targetName |>.bind (·.value? (allowOpaque := true)) with
            | none => oracleMismatch := oracleMismatch.push s!"{targetName}: no value"
            | some v =>
              match FaithfulExpr.ofExpr (renameLevelsExact v us (olsN.toList.map Level.param)),
                    (ent.getObjVal? "value").toOption with
              | .ok fv, some ov =>
                unless fv.json == ov do oracleMismatch := oracleMismatch.push s!"{targetName}: value"
              | .error e, _ => oracleMismatch := oracleMismatch.push e
              | _, none => oracleMismatch := oracleMismatch.push s!"{targetName}: oracle without value"
    else if o.proof == "statement" && !isBlock then
      match FaithfulExpr.ofExpr ty, (consts.getObjVal? targetName.toString).toOption with
      | .ok f, some ent =>
        unless (ent.getObjVal? "type").toOption == some f.json do oracleMismatch := oracleMismatch.push s!"{targetName}: type"
        unless (ent.getObjValAs? (Array String) "level_params").toOption == some (us.map Name.toString).toArray do
          oracleMismatch := oracleMismatch.push s!"{targetName}: level params"
      | .error e, _ => oracleMismatch := oracleMismatch.push e
      | _, none => oracleMismatch := oracleMismatch.push s!"{targetName}: not in oracle"
    else if !isBlock then
      -- archive and replacement proofs: the statement; archive proofs also the proof term itself
      if let .error e := check targetName (o.proof == "archive") then oracleMismatch := oracleMismatch.push e
    for n in order do
      let r := byName[n]!
      if r.kind == "inductive" then
        -- every name the kernel added for the block, including the generated recursor
        let ms := match blockOf byStr r with | .ok b => b.members | .error _ => #[n]
        for m in ms do
          if let .error e := check m false then oracleMismatch := oracleMismatch.push e
        for m in ms do
          if let some (.recInfo ri) := env.find? m then
            -- recursor rules are compared through the record (the oracle keeps types only)
            if let some rr := byName[m]? then
              let rules := ((rr.json.getObjVal? "extra").toOption.bind (fun x => (x.getObjVal? "rules").toOption))
              match rules with
              | some (.arr rs) =>
                if rs.size != ri.rules.length then oracleMismatch := oracleMismatch.push s!"{m}: rule count"
                for (rj, rule) in rs.zip ri.rules.toArray do
                  match (rj.getObjVal? "rhs").toOption, (rj.getObjVal? "rhs_binders").toOption with
                  | some t, some bs =>
                    match decodeWithBinders rr.levelParams t bs (lenient := true) with
                    | .ok f =>
                      unless f.toExpr.eqv rule.rhs do oracleMismatch := oracleMismatch.push s!"{m}: rule {rule.ctor}"
                    | .error e => oracleMismatch := oracleMismatch.push s!"{m}: rule {e}"
                  | _, _ => oracleMismatch := oracleMismatch.push s!"{m}: rule shape"
              | _ => oracleMismatch := oracleMismatch.push s!"{m}: no rules in record"
      -- every replayed definition and theorem came from an archive body: compare it too
      else if let .error e := check n true then oracleMismatch := oracleMismatch.push e
    oracleStatus := if oracleMismatch.isEmpty then "matched" else "mismatch"
  let targetProof : String :=
    if isBlock then "kernel-generated-from-block"
    else if o.proof == "archive" then "archive-term"
    else if o.proof == "statement" then "none"
    else "replacement-term"
  let verdict :=
    if oracleStatus == "matched" then
      (if targetProof == "none" then "blind-statement-verified" else "blind-replay-verified")
    else if oracleStatus == "not-checked" then "blind-replay-kernel-checked-no-oracle"
    else "refused"
  let fields : List (String × Json) := [
    ("verdict", toJson verdict),
    ("target_proof", toJson targetProof),
    ("target_module", toJson targetModule.toString),
    ("target_olean_reachable", toJson false),
    ("target_module_loaded", toJson false),
    ("loaded_module_count", toJson loaded.size),
    ("added", toJson added),
    ("statement_level_params", toJson (us.map Name.toString)),
    ("replayed", toJson replayed),
    ("upstream_constants", toJson upstream.size),
    ("axioms", toJson (axs.map Name.toString)),
    ("oracle", toJson oracleStatus),
    ("oracle_mismatches", toJson oracleMismatch),
    ("artifact_manifest", toJson (if oracleJson.isSome then "matched" else "not-checked")),
    ("artifact_manifest_sha256", toJson manifestSha),
    ("absorbed_fragment", toJson (toAbsorbed FName.dotted FName.ofDotted tyF).isSome),
    ("statement_source", toJson (if fromArchive then "archive-entry" else "record")),
    ("statement_correspondence", toJson (if fromArchive then "modulo binder and universe names" else "exact"))] ++
    (if verdict == "refused" then [("refusal", toJson "oracle-mismatch")] else [])
  IO.println (receipt o fields).compress
  return if verdict == "blind-replay-verified" || verdict == "blind-statement-verified" then 0 else if verdict == "refused" then 2 else 3

partial def parseReplay (o : Opts) : List String → Except String Opts
  | [] => pure o
  | "--records" :: v :: r => parseReplay { o with records := v } r
  | "--target" :: v :: r => parseReplay { o with target := v } r
  | "--import" :: v :: r => parseReplay { o with imports := o.imports.push (decodeModuleName v) } r
  | "--search-path" :: v :: r => parseReplay { o with searchPaths := o.searchPaths.push v } r
  | "--proof" :: v :: r => parseReplay { o with proof := v } r
  | "--replay" :: v :: r => parseReplay { o with extra := o.extra.push v } r
  | "--oracle" :: v :: r => parseReplay { o with oracle := some v } r
  | "--statement-from" :: v :: r => parseReplay { o with statementFrom := some v } r
  | "--targets-file" :: v :: r => parseReplay { o with targetsFile := some v } r
  | a :: _ => throw s!"unknown argument {a}"

end AlephIR.BlindReplay

open AlephIR.BlindReplay in
unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | "oracle" :: "--module" :: m :: "--olean" :: f :: "--records" :: r :: "--out" :: out :: [] =>
    oracleMain (decodeModuleName m) f r out
  | "replay" :: rest =>
    match parseReplay {} rest with
    | .error e => IO.eprintln e; return 64
    | .ok o =>
      if o.records.isEmpty || (o.target.isEmpty == o.targetsFile.isNone) then
        IO.eprintln "replay needs --records and exactly one of --target, --targets-file"; return 64
      unless o.proof == "archive" || o.proof == "statement" || o.proof.startsWith "term-file:" do
        IO.eprintln s!"unknown --proof {o.proof}"; return 64
      -- elaborating a replacement proof needs the imported modules' extensions
      -- (parsers, notations, instances): their initializers run
      if o.proof.startsWith "term-file:" then enableInitializersExecution
      let cache ← IO.mkRef ({} : AlephIR.BlindReplay.Cache)
      match o.targetsFile with
      | none => replayMain o cache
      | some f =>
        -- one receipt line per target, in file order; exit code is the worst
        let mut worst : UInt32 := 0
        for t in (← IO.FS.lines f) do
          if t.all Char.isWhitespace then continue
          let rc ← replayMain { o with target := t } cache
          let rank : UInt32 → Nat := fun c => if c == 0 then 0 else if c == 3 then 1 else 2
          if rank rc > rank worst then worst := rc
        return worst
  | _ =>
    IO.eprintln "usage: aleph-blind-replay oracle --module M --olean F --records R --out O\n       aleph-blind-replay replay --records R --target N [--import M]... [--search-path D]... [--proof archive|statement|term-file:P] [--replay N]... [--oracle O]"
    return 64
