import Lean
import AlephIR.FaithfulExpr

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
`verdict = "blind-replay-verified"` only when every check passed *and* an
oracle was given and matched.  Exit 0 on that verdict, 3 on
`blind-replay-kernel-checked-no-oracle`, 2 on any refusal.

Refused decodings (never approximated): `fvar`/`mvar` nodes, erased `mdata`
(`tree_stats.*.mdata_erased > 0`), universe index out of range, undeclared
universe parameter, binder list length mismatch, binder names that do not
read back to the same string, unknown tags.  In-module kinds other than
`def`/`theorem` (inductives, constructors, recursors, axioms, opaque, quot)
are refused in the replay closure.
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
def binderList (binders : Json) (structured : Option Json) : DecodeM (Array FName) := do
  let .arr bs := binders | fail "malformed-binders"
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
    (structured : Option Json := none) : DecodeM FaithfulExpr := do
  let bs ← binderList binders structured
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
  let oracle := Json.mkObj [
    ("schema", "aleph_ir.blind-replay-oracle/v1"),
    ("module", toJson module.toString),
    ("module_imports", toJson imports),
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
  imports : Array Name := #[]
  searchPaths : Array String := #[]
  proof : String := "archive"
  extra : Array String := #[]
  oracle : Option String := none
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

/-- In-module closure in dependency order (post-order DFS); upstream names
must already be in the environment. -/
partial def closure (env : Environment) (byName : Std.HashMap Name Rec) (target : Name)
    (rootDeps : Array Name) (extra : Array Name) :
    Except String (Array Name × NameSet) := do
  let mut order : Array Name := #[]
  let mut done : NameSet := {}
  let mut upstream : NameSet := {}
  -- explicit stack: (name, expanded?)
  let mut stack : Array (Name × Bool) := (extra.reverse ++ rootDeps.reverse).map (·, false)
  let mut onPath : NameSet := {}
  while true do
    let some (n, expanded) := stack.back? | break
    stack := stack.pop
    if expanded then
      onPath := onPath.erase n
      unless done.contains n do
        done := done.insert n
        order := order.push n
      continue
    if done.contains n then continue
    if n == target then throw s!"circular-replay: {n}"
    if env.contains n then
      upstream := upstream.insert n
      continue
    if onPath.contains n then throw s!"circular-replay: {n}"
    let some r := byName[n]? | throw s!"missing-upstream-constant: {n}"
    unless r.kind == "def" || r.kind == "theorem" do
      throw s!"kind-not-replayable: {n} is {r.kind}"
    let ty ← r.typeF
    let body ← r.bodyF
    onPath := onPath.insert n
    stack := stack.push (n, true)
    for d in (constsOf ty.toExpr).toArray ++ (constsOf body.toExpr).toArray do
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

def declOf (r : Rec) : Except String Declaration := do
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
  if e.hasMVar || e.hasFVar then throwError "replacement-proof-incomplete"
  return e

def replayMain (o : Opts) : IO UInt32 := do
  let (recs, errs) ← readRecords o.records
  unless errs.isEmpty do return ← refuse o "record-errors" (", ".intercalate errs.toList)
  let mut byName : Std.HashMap Name Rec := {}
  for r in recs do byName := byName.insert r.name r
  let targetName ← match decodeBinderName o.target with
    | .ok f => pure (FName.toName f)
    | .error e => return ← refuse o "target-name-undecodable" e
  let some tr := byName[targetName]? | return ← refuse o "target-not-in-records" o.target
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
  let env0 ← try importModules imps {} (loadExts := needExts) (level := .private)
    catch e => return ← refuse o "import-failed" (toString e)
  let env := env0.setExporting false
  let loaded := env.header.moduleNames
  if loaded.contains targetModule then
    return ← refuse o "target-module-loaded" targetModule.toString
  if env.contains targetName then
    return ← refuse o "target-already-present" targetName.toString
  -- decode the statement
  let tyF ← match tr.typeF with
    | .ok f => pure f
    | .error e => return ← refuse o (codeOf e) e
  let ty := tyF.toExpr
  let us := tr.levelParams.toList
  -- proof deps
  let (proofDeps, archiveProof) ← match o.proof with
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
  let (order, upstream) ← match closure env byName targetName ((constsOf ty).toArray ++ proofDeps) extra with
    | .ok x => pure x
    | .error e => return ← refuse o (codeOf e) e
  -- add the in-module closure
  let mut env := env
  let mut replayed : Array Json := #[]
  for n in order do
    let r := byName[n]!
    let d ← match declOf r with
      | .ok d => pure d
      | .error e => return ← refuse o (codeOf e) e
    match ← runCore env (addDecl d) with
    | .ok ((), env') =>
      env := env'
      replayed := replayed.push (Json.mkObj [("name", toJson n.toString), ("kind", toJson r.kind),
        ("source", "archive")])
    | .error e => return ← refuse o "kernel-rejected-dependency" s!"{n}: {e}"
  -- the target
  let addTarget : CoreM String := do
    match o.proof, archiveProof with
    | "archive", some v =>
      addDecl (.thmDecl { name := targetName, levelParams := us, type := ty, value := v, all := [targetName] })
      return targetName.toString
    | "statement", _ =>
      let lvl ← MetaM.run' do
        let s ← inferType ty
        let s ← whnf s
        match s with
        | .sort l => pure l
        | _ => throwError "statement-not-a-type"
      let aux := targetName ++ `_aleph_statement
      addDecl (.defnDecl { name := aux, levelParams := us, type := .sort lvl, value := ty,
                           hints := ReducibilityHints.opaque, safety := .safe, all := [aux] })
      return aux.toString
    | p, _ =>
      if p.startsWith "term-file:" then
        let path : String := (p.drop "term-file:".length).toString
        let src ← IO.FS.readFile path
        let v ← (elabProof src us ty).run' |>.run'
        addDecl (.thmDecl { name := targetName, levelParams := us, type := ty, value := v, all := [targetName] })
        return targetName.toString
      else throwError "unknown-proof-mode {p}"
  let (added, envT) ← match ← runCore env addTarget with
    | .ok x => pure x
    | .error e => return ← refuse o "target-rejected" e [("replayed", toJson replayed)]
  -- stored statement is exactly the decoded one
  let addedName := (decodeBinderName added).toOption.map FName.toName |>.getD targetName
  env := envT
  let storedOk : Bool := match env.find? addedName with
    | some ci => if o.proof == "statement" then ci.value?.any (·.equal ty) else ci.type.equal ty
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
  if let some op := o.oracle then
    let oj ← match Json.parse (← IO.FS.readFile op) with
      | .ok j => pure j
      | .error e => return ← refuse o "oracle-unreadable" e
    let consts := (oj.getObjVal? "constants").toOption.getD (Json.mkObj [])
    let check (n : Name) (withValue : Bool) : Except String Unit := do
      let some ci := env.find? n | throw s!"{n}: not added"
      let some ent := (consts.getObjVal? n.toString).toOption | throw s!"{n}: not in oracle"
      let f ← FaithfulExpr.ofExpr ci.type
      unless (ent.getObjVal? "type").toOption == some f.json do throw s!"{n}: type"
      unless (ent.getObjValAs? (Array String) "level_params").toOption ==
          some (ci.levelParams.map Name.toString).toArray do throw s!"{n}: level params"
      if withValue then
        let some v := ci.value? | throw s!"{n}: no value"
        let fv ← FaithfulExpr.ofExpr v
        unless (ent.getObjVal? "value").toOption == some fv.json do throw s!"{n}: value"
    -- the target statement (statement mode: the statement is the aux value)
    if o.proof == "statement" then
      match FaithfulExpr.ofExpr ty, (consts.getObjVal? targetName.toString).toOption with
      | .ok f, some ent =>
        unless (ent.getObjVal? "type").toOption == some f.json do oracleMismatch := oracleMismatch.push s!"{targetName}: type"
        unless (ent.getObjValAs? (Array String) "level_params").toOption == some (us.map Name.toString).toArray do
          oracleMismatch := oracleMismatch.push s!"{targetName}: level params"
      | .error e, _ => oracleMismatch := oracleMismatch.push e
      | _, none => oracleMismatch := oracleMismatch.push s!"{targetName}: not in oracle"
    else
      if let .error e := check targetName false then oracleMismatch := oracleMismatch.push e
    for n in order do
      let r := byName[n]!
      if let .error e := check n (r.kind == "def") then oracleMismatch := oracleMismatch.push e
    oracleStatus := if oracleMismatch.isEmpty then "matched" else "mismatch"
  let verdict :=
    if oracleStatus == "matched" then "blind-replay-verified"
    else if oracleStatus == "not-checked" then "blind-replay-kernel-checked-no-oracle"
    else "refused"
  let fields : List (String × Json) := [
    ("verdict", toJson verdict),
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
    ("absorbed_fragment", toJson (toAbsorbed FName.dotted FName.ofDotted tyF).isSome)] ++
    (if verdict == "refused" then [("refusal", toJson "oracle-mismatch")] else [])
  IO.println (receipt o fields).compress
  return if verdict == "blind-replay-verified" then 0 else if verdict == "refused" then 2 else 3

partial def parseReplay (o : Opts) : List String → Except String Opts
  | [] => pure o
  | "--records" :: v :: r => parseReplay { o with records := v } r
  | "--target" :: v :: r => parseReplay { o with target := v } r
  | "--import" :: v :: r => parseReplay { o with imports := o.imports.push (decodeModuleName v) } r
  | "--search-path" :: v :: r => parseReplay { o with searchPaths := o.searchPaths.push v } r
  | "--proof" :: v :: r => parseReplay { o with proof := v } r
  | "--replay" :: v :: r => parseReplay { o with extra := o.extra.push v } r
  | "--oracle" :: v :: r => parseReplay { o with oracle := some v } r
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
      if o.records.isEmpty || o.target.isEmpty then
        IO.eprintln "replay needs --records and --target"; return 64
      unless o.proof == "archive" || o.proof == "statement" || o.proof.startsWith "term-file:" do
        IO.eprintln s!"unknown --proof {o.proof}"; return 64
      -- elaborating a replacement proof needs the imported modules' extensions
      -- (parsers, notations, instances): their initializers run
      if o.proof.startsWith "term-file:" then enableInitializersExecution
      replayMain o
  | _ =>
    IO.eprintln "usage: aleph-blind-replay oracle --module M --olean F --records R --out O\n       aleph-blind-replay replay --records R --target N [--import M]... [--search-path D]... [--proof archive|statement|term-file:P] [--replay N]... [--oracle O]"
    return 64
