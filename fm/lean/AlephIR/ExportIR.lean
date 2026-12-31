import Lean
open Lean

/-!
# ExportIR — typed-IR declaration exporter, `export-ir-v2` (ALEPHIR_REFACTOR_002)

AuthorityEffect: None.

One source, two ways to run it:

* production: the compiled Lake executable `aleph-export-ir`
  (`lake build aleph-export-ir`, root `AlephIR.ExportIR`);
* compatibility / parity: `lean --run fm/lean/AlephIR/ExportIR.lean` (same file,
  interpreted).  There is no second extraction implementation.

The file is self-contained (it imports only `Lean`), so the interpreted run needs
no extra `LEAN_PATH` entry.

## Modes

    aleph-export-ir --pairs [flags] MODULE FILE [MODULE FILE ...]
    aleph-export-ir [flags] [--module M] FILE.olean ...
    aleph-export-ir --env-query --module M --decl NAME [--decl NAME ...] [flags]

`--pairs` and the file mode extract the constants of each requested module.

* **environment mode** (default for `--pairs` and `--env-query`): the requested
  modules are imported together with `importModules` at `OLeanLevel.private`
  (`loadExts := false`, so no environment-extension initializer runs), with
  `setExporting false`.  The search path is the toolchain sysroot, `LEAN_PATH`,
  and the library root derived from each `MODULE FILE` pair.  The loaded `.olean`
  of each module must be the given FILE (same real path), else the pair is refused.
  This mode carries the transitive axiom census (`Lean.collectAxioms`) and the
  declaration attributes.
* **scan mode** (`--scan-only`, and the file mode without `--pairs`): reads the
  given `.olean` (+ `.olean.server` + `.olean.private`) with
  `readModuleDataParts` and no environment.  Census and attributes are then
  marked `not-collected` / `not-queried`; nothing is guessed.

Flags: `--include-proofs`, `--env-or-scan` (environment mode; a module whose import fails is scanned instead and its receipt says so in `environment_error`), `--include-internal` (auxiliary `_` names and private
names), `--include-private` (private names only), `--max N`,
`--max-body-nodes N`, `--shared-exprs` (shared node table instead of trees, `shared-dag/v1`), `--hash-all-loaded` (SHA-256 every loaded declaration
shard, not only the requested modules'), `--timings`, `--sysroot DIR`.

## Output

One JSON record per declaration on stdout (JSONL); one receipt
(`aleph_ir.export_receipt/v2`) per requested artifact on stderr.  The record and
receipt contracts are specified in `omega_engine/alephir/docs/EXPORT_IR_V2.md`.

## Tree encoding (unchanged from v1)

`type_tree`/`body_tree` use de Bruijn indices, positional universe parameters
(`["u", i]`), binder kind and `let` non-dependency flag inline.  Binder names are
erased from trees and kept in `type_binders`/`body_binders`.  `Expr.mdata` is
erased (each record counts the erased nodes in `tree_stats`).  `fvar`/`mvar`
never occur in a kernel constant; if they did they are counted, not hidden.
Shared subterms are expanded (tree, not DAG).

Every traversal of `Expr`, `Level` and `Name` here uses an explicit work stack:
no recursion depth follows expression depth.

Toolchain: written for Lean 4.35.0.  Do not mix `.olean` versions.
-/

namespace ExportIR

/-! ## SHA-256 (FIPS 180-4), core Lean.  Checked against Python `hashlib` in tests. -/

namespace Sha256

private def k : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

@[inline] private def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- Message padded to a multiple of 64 bytes (FIPS 180-4 §5.1.1). -/
private def pad (msg : ByteArray) : ByteArray := Id.run do
  let len := msg.size
  let mut out := msg.push 0x80
  while out.size % 64 != 56 do
    out := out.push 0
  let bits : UInt64 := len.toUInt64 * 8
  for i in [0:8] do
    out := out.push ((bits >>> (8 * (7 - i)).toUInt64).toUInt8)
  return out

private def compress (h : Array UInt32) (m : ByteArray) (off : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.replicate 64 0
  for t in [0:16] do
    let b0 := (m.get! (off + 4*t)).toUInt32
    let b1 := (m.get! (off + 4*t + 1)).toUInt32
    let b2 := (m.get! (off + 4*t + 2)).toUInt32
    let b3 := (m.get! (off + 4*t + 3)).toUInt32
    w := w.set! t ((b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3)
  for t in [16:64] do
    let x := w[t-15]!
    let y := w[t-2]!
    let s0 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
    let s1 := rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10)
    w := w.set! t (w[t-16]! + s0 + w[t-7]! + s1)
  let mut a := h[0]!
  let mut b := h[1]!
  let mut c := h[2]!
  let mut d := h[3]!
  let mut e := h[4]!
  let mut f := h[5]!
  let mut g := h[6]!
  let mut hh := h[7]!
  for t in [0:64] do
    let s1 := rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25
    let ch := (e &&& f) ^^^ ((~~~ e) &&& g)
    let t1 := hh + s1 + ch + k[t]! + w[t]!
    let s0 := rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let t2 := s0 + maj
    hh := g
    g := f
    f := e
    e := d + t1
    d := c
    c := b
    b := a
    a := t1 + t2
  return #[h[0]! + a, h[1]! + b, h[2]! + c, h[3]! + d,
           h[4]! + e, h[5]! + f, h[6]! + g, h[7]! + hh]

def digest (msg : ByteArray) : Array UInt32 := Id.run do
  let p := pad msg
  let mut h : Array UInt32 := #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
                                0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
  let mut off := 0
  while off < p.size do
    h := compress h p off
    off := off + 64
  return h

private def hexWord (x : UInt32) : String :=
  let raw := String.ofList (Nat.toDigits 16 x.toNat)
  String.ofList (List.replicate (8 - raw.length) '0') ++ raw

/-- Lower-case hexadecimal SHA-256. -/
def hex (msg : ByteArray) : String :=
  (digest msg).foldl (fun acc w => acc ++ hexWord w) ""

#guard hex "".toUTF8 == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard hex "abc".toUTF8 == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard hex "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8 ==
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"

end Sha256


/-! ## Tree encoding (iterative) -/

/-- Name as left-nested `[prefix, component]` arrays (`null` = anonymous). -/
def nm (n : Name) : Json := Id.run do
  let mut comps : Array Json := #[]
  let mut cur := n
  while true do
    match cur with
    | .anonymous => break
    | .str p s => comps := comps.push (toJson s); cur := p
    | .num p i => comps := comps.push (toJson i); cur := p
  let mut acc := Json.null
  for c in comps.reverse do
    acc := .arr #[acc, c]
  return acc

def tag (s : String) (a : Array Json := #[]) := Json.arr (#[toJson s] ++ a)

/-- Pop the last `n` results, oldest first. -/
@[inline] def popN (out : Array Json) (n : Nat) : Array Json × Array Json :=
  (out.shrink (out.size - n), out.extract (out.size - n) out.size)

inductive LWork where
  | visit (l : Level)
  | mk (t : String) (n : Nat)

def level (us : List Name) (l0 : Level) : Json := Id.run do
  let mut work : Array LWork := #[.visit l0]
  let mut out : Array Json := #[]
  while true do
    let some w := work.back? | break
    work := work.pop
    match w with
    | .mk t n =>
      let (rest, args) := popN out n
      out := rest.push (tag t args)
    | .visit l =>
      match l with
      | .zero => out := out.push (tag "0")
      | .succ a => work := work.push (.mk "s" 1) |>.push (.visit a)
      | .max a b => work := work.push (.mk "max" 2) |>.push (.visit b) |>.push (.visit a)
      | .imax a b => work := work.push (.mk "imax" 2) |>.push (.visit b) |>.push (.visit a)
      | .param n =>
        out := out.push (if us.contains n then tag "u" #[toJson (us.idxOf n)] else tag "param" #[nm n])
      | .mvar _ => out := out.push (tag "invalid")
  return out.back?.getD Json.null

def bi : BinderInfo → Json
  | .default => toJson 0
  | .implicit => toJson 1
  | .strictImplicit => toJson 2
  | .instImplicit => toJson 3

structure TreeStats where
  nodes : Nat := 0
  maxDepth : Nat := 0
  mdataErased : Nat := 0
  fvars : Nat := 0
  mvars : Nat := 0

def TreeStats.json (s : TreeStats) : Json := Json.mkObj [
  ("nodes", toJson s.nodes), ("max_depth", toJson s.maxDepth),
  ("mdata_erased", toJson s.mdataErased), ("fvar_nodes", toJson s.fvars),
  ("mvar_nodes", toJson s.mvars)]

inductive EWork where
  | visit (e : Expr) (depth : Nat)
  | mk (t : String) (pre : Array Json) (n : Nat)

/-- Typed-IR tree of `e` plus traversal statistics.  Explicit stack. -/
def treeWithStats (us : List Name) (e0 : Expr) : Json × TreeStats := Id.run do
  let mut work : Array EWork := #[.visit e0 1]
  let mut out : Array Json := #[]
  let mut st : TreeStats := {}
  while true do
    let some w := work.back? | break
    work := work.pop
    match w with
    | .mk t pre n =>
      let (rest, args) := popN out n
      out := rest.push (tag t (pre ++ args))
    | .visit e d =>
      if let .mdata _ inner := e then
        st := { st with mdataErased := st.mdataErased + 1 }
        work := work.push (.visit inner d)
        continue
      st := { st with nodes := st.nodes + 1, maxDepth := max st.maxDepth d }
      match e with
      | .bvar i => out := out.push (tag "v" #[toJson i])
      | .fvar id =>
        st := { st with fvars := st.fvars + 1 }
        out := out.push (tag "fvar" #[toJson id.name.toString])
      | .mvar _ =>
        st := { st with mvars := st.mvars + 1 }
        out := out.push (tag "mvar")
      | .sort l => out := out.push (tag "sort" #[level us l])
      | .const n ls => out := out.push (tag "c" #[nm n, .arr (ls.map (level us)).toArray])
      | .app f x => work := work.push (.mk "@" #[] 2) |>.push (.visit x (d+1)) |>.push (.visit f (d+1))
      | .lam _ t b k => work := work.push (.mk "lam" #[bi k] 2) |>.push (.visit b (d+1)) |>.push (.visit t (d+1))
      | .forallE _ t b k => work := work.push (.mk "pi" #[bi k] 2) |>.push (.visit b (d+1)) |>.push (.visit t (d+1))
      | .letE _ t v b nd =>
        work := work.push (.mk "let" #[toJson nd] 3) |>.push (.visit b (d+1)) |>.push (.visit v (d+1))
          |>.push (.visit t (d+1))
      | .lit (.natVal i) => out := out.push (tag "nat" #[toJson i])
      | .lit (.strVal s) => out := out.push (tag "str" #[toJson s])
      | .proj n i v => work := work.push (.mk "proj" #[nm n, toJson i] 1) |>.push (.visit v (d+1))
      | .mdata _ _ => pure ()
  return (out.back?.getD Json.null, st)

def tree (us : List Name) (e : Expr) : Json := (treeWithStats us e).1

/-! ## Shared encoding (`shared-dag/v1`, ALEPHIR phase 10.1B)

The same node vocabulary as the tree, but each distinct subterm is written once
and referenced by its index in one node table (`expr_nodes`) shared by the type
and the body of a record.  Children are written as node indices; a child always
precedes its parent.  Identity of two subterms is `Expr.equal` (binder names and
binder info included), never a hash: the hash only chooses the bucket.  Binder
nodes carry their binder name as a last element (`Name.toString`, or the
structured `nm` name under `--structured-names`), so the separate binder lists
are not needed.  `Expr.mdata` is erased exactly as in the tree; expanding the
table from a root gives the tree encoding back node for node (consumers check
this; `decode(encode e) = tree e`).  `tree_stats` are the counts of that
expanded tree, computed on the table. -/

structure ExprKey where
  e : Expr

instance : BEq ExprKey := ⟨fun a b => a.e.equal b.e⟩
instance : Hashable ExprKey := ⟨fun a => a.e.hash⟩

/-- Counts of the expanded tree rooted at one node (as `TreeStats`). -/
structure Agg where
  size : Nat := 0
  height : Nat := 0
  mdata : Nat := 0
  fvars : Nat := 0
  mvars : Nat := 0

structure SharedTable where
  nodes : Array Json := #[]
  memo : Std.HashMap ExprKey (Nat × Agg) := {}

/-- Strip `mdata` wrappers, counting them. -/
def stripMdata (e0 : Expr) : Expr × Nat := Id.run do
  let mut e := e0
  let mut n := 0
  while true do
    match e with
    | .mdata _ i => e := i; n := n + 1
    | _ => break
  return (e, n)

inductive SWork where
  | visit (e : Expr)
  | build (e : Expr)

def binderNameJson (structured : Bool) (n : Name) : Json :=
  if structured then nm n else toJson n.toString

/-- Add `e0` (and its subterms) to the table; returns the root index and the
expanded-tree counts of `e0`, its own `mdata` wrappers included. -/
def SharedTable.add (tb0 : SharedTable) (us : List Name) (structured : Bool) (e0 : Expr) :
    SharedTable × Nat × TreeStats := Id.run do
  let mut tb := tb0
  let (root, rootWrap) := stripMdata e0
  let mut work : Array SWork := #[.visit root]
  while true do
    let some w := work.back? | break
    work := work.pop
    match w with
    | .visit e =>
      if tb.memo.contains ⟨e⟩ then continue
      work := work.push (.build e)
      match e with
      | .app f x => work := work.push (.visit (stripMdata x).1) |>.push (.visit (stripMdata f).1)
      | .lam _ t b _ | .forallE _ t b _ =>
        work := work.push (.visit (stripMdata b).1) |>.push (.visit (stripMdata t).1)
      | .letE _ t v b _ =>
        work := work.push (.visit (stripMdata b).1) |>.push (.visit (stripMdata v).1)
          |>.push (.visit (stripMdata t).1)
      | .proj _ _ v => work := work.push (.visit (stripMdata v).1)
      | _ => pure ()
    | .build e =>
      if tb.memo.contains ⟨e⟩ then continue
      -- children are built: look them up (with the mdata wrappers on each edge)
      let child := fun (c : Expr) => Id.run do
        let (s, w) := stripMdata c
        let (i, a) := tb.memo.getD ⟨s⟩ (0, {})
        return (i, { a with mdata := a.mdata + w })
      let leaf := fun (j : Json) (fv mv : Nat) => (j, ({ size := 1, height := 1, fvars := fv, mvars := mv } : Agg))
      let comb := fun (j : Json) (cs : List Agg) =>
        (j, ({ size := 1 + (cs.map (·.size)).sum, height := 1 + (cs.map (·.height)).foldl max 0,
               mdata := (cs.map (·.mdata)).sum, fvars := (cs.map (·.fvars)).sum,
               mvars := (cs.map (·.mvars)).sum } : Agg))
      let (j, a) : Json × Agg := match e with
        | .bvar i => leaf (tag "v" #[toJson i]) 0 0
        | .fvar id => leaf (tag "fvar" #[toJson id.name.toString]) 1 0
        | .mvar _ => leaf (tag "mvar") 0 1
        | .sort l => leaf (tag "sort" #[level us l]) 0 0
        | .const n ls => leaf (tag "c" #[nm n, .arr (ls.map (level us)).toArray]) 0 0
        | .lit (.natVal i) => leaf (tag "nat" #[toJson i]) 0 0
        | .lit (.strVal s) => leaf (tag "str" #[toJson s]) 0 0
        | .app f x =>
          let (fi, fa) := child f; let (xi, xa) := child x
          comb (tag "@" #[toJson fi, toJson xi]) [fa, xa]
        | .lam n t b k =>
          let (ti, ta) := child t; let (bi', ba) := child b
          comb (tag "lam" #[bi k, toJson ti, toJson bi', binderNameJson structured n]) [ta, ba]
        | .forallE n t b k =>
          let (ti, ta) := child t; let (bi', ba) := child b
          comb (tag "pi" #[bi k, toJson ti, toJson bi', binderNameJson structured n]) [ta, ba]
        | .letE n t v b nd =>
          let (ti, ta) := child t; let (vi, va) := child v; let (bi', ba) := child b
          comb (tag "let" #[toJson nd, toJson ti, toJson vi, toJson bi', binderNameJson structured n]) [ta, va, ba]
        | .proj n i v =>
          let (vi, va) := child v
          comb (tag "proj" #[nm n, toJson i, toJson vi]) [va]
        | .mdata _ _ => leaf .null 0 0  -- unreachable: stripped above
      tb := { nodes := tb.nodes.push j, memo := tb.memo.insert ⟨e⟩ (tb.nodes.size, a) }
  let (ri, ra) := tb.memo.getD ⟨root⟩ (0, {})
  let st : TreeStats := { nodes := ra.size, maxDepth := ra.height, mdataErased := ra.mdata + rootWrap,
                          fvars := ra.fvars, mvars := ra.mvars }
  return (tb, ri, st)

/-- Binder `[name, kind]` pairs in pre-order (v1 order: binder, domain, body). -/
def binders (e0 : Expr) : Array Json := Id.run do
  let mut work : Array Expr := #[e0]
  let mut out : Array Json := #[]
  while true do
    let some e := work.back? | break
    work := work.pop
    match e with
    | .lam n d b k => out := out.push (Json.arr #[toJson n.toString, bi k]); work := work.push b |>.push d
    | .forallE n d b k => out := out.push (Json.arr #[toJson n.toString, bi k]); work := work.push b |>.push d
    | .letE n d v b _ => out := out.push (Json.arr #[toJson n.toString, toJson 0]); work := work.push b |>.push v |>.push d
    | .app f x => work := work.push x |>.push f
    | .proj _ _ v => work := work.push v
    | .mdata _ i => work := work.push i
    | _ => pure ()
  return out

/-- Binder names in the same pre-order as `binders`, as structured `nm` names
(ALEPHIR_REFACTOR_010, `--structured-names`): `Name.toString` is not injective
on macro-scoped names, so a faithful rebuild needs these. -/
def binderNames (e0 : Expr) : Array Json := Id.run do
  let mut work : Array Expr := #[e0]
  let mut out : Array Json := #[]
  while true do
    let some e := work.back? | break
    work := work.pop
    match e with
    | .lam n d b _ => out := out.push (nm n); work := work.push b |>.push d
    | .forallE n d b _ => out := out.push (nm n); work := work.push b |>.push d
    | .letE n d v b _ => out := out.push (nm n); work := work.push b |>.push v |>.push d
    | .app f x => work := work.push x |>.push f
    | .proj _ _ v => work := work.push v
    | .mdata _ i => work := work.push i
    | _ => pure ()
  return out

/-- Direct constant dependencies (constants and projection structures). -/
def depsInto (acc0 : NameSet) (e0 : Expr) : NameSet := Id.run do
  let mut acc := acc0
  let mut work : Array Expr := #[e0]
  while true do
    let some e := work.back? | break
    work := work.pop
    match e with
    | .const n _ => acc := acc.insert n
    | .app f x => work := work.push x |>.push f
    | .lam _ d b _ => work := work.push b |>.push d
    | .forallE _ d b _ => work := work.push b |>.push d
    | .letE _ d v b _ => work := work.push b |>.push v |>.push d
    | .proj n _ v => acc := acc.insert n; work := work.push v
    | .mdata _ i => work := work.push i
    | _ => pure ()
  return acc

def sortedNames (s : NameSet) : Array Name :=
  s.toArray.qsort (fun a b => a.toString < b.toString)

def namesJson (ns : Array Name) : Json := .arr (ns.map fun n => toJson n.toString)

def depsJson (e : Expr) : Json := namesJson (sortedNames (depsInto {} e))

def quotKind : QuotKind → String
  | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"

/-- Expression node count up to `limit + 1` (explicit stack). -/
def exprNodeCountBounded (e0 : Expr) (limit : Nat) : Nat := Id.run do
  let mut work : Array Expr := #[e0]
  let mut n := 0
  while n ≤ limit do
    let some e := work.back? | break
    work := work.pop
    match e with
    | .mdata _ i => work := work.push i
    | .app f x => n := n + 1; work := work.push x |>.push f
    | .lam _ d b _ | .forallE _ d b _ => n := n + 1; work := work.push b |>.push d
    | .letE _ d v b _ => n := n + 1; work := work.push b |>.push v |>.push d
    | .proj _ _ v => n := n + 1; work := work.push v
    | _ => n := n + 1
  return n

/-! ## Options -/

structure Opts where
  includeProofs : Bool := false
  includeInternal : Bool := false
  includePrivate : Bool := false
  maxDecls : Nat := 100000
  maxBodyNodes : Nat := 0
  moduleOverride : Option String := none
  envQuery : Bool := false
  scanOnly : Bool := false
  envOrScan : Bool := false
  hashAllLoaded : Bool := false
  timings : Bool := false
  structuredNames : Bool := false
  sharedExprs : Bool := false
  sysroot : Option String := none
  decls : List String := []

partial def parse : List String → Opts → List String → Except String (Opts × List String)
  | [], o, files => .ok (o, files.reverse)
  | "--include-proofs" :: rest, o, files => parse rest { o with includeProofs := true } files
  | "--include-internal" :: rest, o, files => parse rest { o with includeInternal := true } files
  | "--include-private" :: rest, o, files => parse rest { o with includePrivate := true } files
  | "--scan-only" :: rest, o, files => parse rest { o with scanOnly := true } files
  | "--env-or-scan" :: rest, o, files => parse rest { o with envOrScan := true } files
  | "--hash-all-loaded" :: rest, o, files => parse rest { o with hashAllLoaded := true } files
  | "--timings" :: rest, o, files => parse rest { o with timings := true } files
  | "--structured-names" :: rest, o, files => parse rest { o with structuredNames := true } files
  | "--shared-exprs" :: rest, o, files => parse rest { o with sharedExprs := true } files
  | "--max" :: n :: rest, o, files =>
    match n.toNat? with
    | some v => parse rest { o with maxDecls := v } files
    | none => .error s!"--max expects a natural number, got {n}"
  | "--max-body-nodes" :: n :: rest, o, files =>
    match n.toNat? with
    | some v => parse rest { o with maxBodyNodes := v } files
    | none => .error s!"--max-body-nodes expects a natural number, got {n}"
  | "--module" :: m :: rest, o, files => parse rest { o with moduleOverride := some m } files
  | "--sysroot" :: d :: rest, o, files => parse rest { o with sysroot := some d } files
  | "--env-query" :: rest, o, files => parse rest { o with envQuery := true } files
  | "--decl" :: d :: rest, o, files => parse rest { o with decls := o.decls ++ [d] } files
  | f :: rest, o, files =>
    if f.startsWith "--" then .error s!"unknown flag {f}" else parse rest o (f :: files)

def filteringPolicy (o : Opts) : String :=
  if o.includeInternal then "all-constants"
  else if o.includePrivate then "skip-internal"
  else "skip-internal-and-private"

/-- Whether the filter policy skips `n`.  Private names are internal names in
    Lean, so they are tested first. -/
def skipped (o : Opts) (n : Name) : Bool :=
  if o.includeInternal then false
  else if isPrivateName n then !o.includePrivate
  else n.isInternal

/-! ## Paths (Windows and POSIX separators) -/

def normSep (s : String) : String := s.replace "\\" "/"

def baseName (s : String) : String := ((normSep s).splitOn "/").getLast?.getD s

def moduleOf (file : String) (o : Opts) : String :=
  match o.moduleOverride with
  | some m => m
  | none =>
    let b := baseName file
    if b.endsWith ".olean" then String.ofList (b.toList.take (b.length - 6)) else b

def decodeName (s : String) : Option Name :=
  Syntax.decodeNameLit ("`" ++ s)

/-- `A.B.«c.d»` ↦ `A/B/c.d.olean` (Lean's module-to-file mapping). -/
def modRelPath (mod : Name) : String :=
  let comps := mod.components.map fun c => match c with
    | .str _ s => s
    | .num _ i => toString i
    | .anonymous => ""
  "/".intercalate comps ++ ".olean"

/-- Library root of `file` for module `mod`, if `file` ends with the module's
    relative path (after separator normalization). -/
def libRootOf (file : String) (mod : Name) : Option String :=
  let f := normSep file
  let rel := modRelPath mod
  if f == rel then some "."
  else if f.endsWith ("/" ++ rel) then
    some (String.ofList (f.toList.take (f.length - rel.length - 1)))
  else none

def realPathStr (p : String) : IO (Option String) := do
  try return some (normSep (← IO.FS.realPath (System.FilePath.mk p)).toString)
  catch _ => return none

/-! ## Attributes (environment mode) -/

structure AttrIndex where
  simp : Std.HashMap Name (Array Json) := {}
  inst : Std.HashMap Name (Array Json) := {}
  coe : Std.HashMap Name (Array Json) := {}
  ext : Std.HashMap Name (Array Json) := {}
  red : Std.HashMap Name (Array Json) := {}
  simpSets : Array String := #[]
  coeQueried : Bool := false

def AttrIndex.add (m : Std.HashMap Name (Array Json)) (n : Name) (j : Json) :
    Std.HashMap Name (Array Json) :=
  m.insert n ((m.getD n #[]).push j)

def scopeJson {α} : ScopedEnvExtension.Entry α → Json × α
  | .global a => (toJson "global", a)
  | .scoped ns a => (toJson s!"scoped:{ns}", a)

def attrKindStr : AttributeKind → String
  | .global => "global" | .local => "local" | .scoped => "scoped"

def redStr : ReducibilityStatus → String
  | .reducible => "reducible" | .semireducible => "semireducible"
  | .irreducible => "irreducible" | .implicitReducible => "implicit_reducible"
  | .instanceReducible => "instance_reducible"

def coeTypeStr : Meta.CoeFnType → String
  | .coe => "coe" | .coeFun => "coeFun" | .coeSort => "coeSort"

/-- Index every attribute entry recorded in any loaded module, by target name.
    Covers: every simp set registered in this executable (`@[simp]` and the
    builtin simp sets), `@[instance]`, `@[coe]`, `@[ext]`, reducibility entries.
    `loadExts := false` does not affect this: imported entries are set by
    `finalizeImport` regardless. -/
def buildAttrIndex (env : Environment) : IO AttrIndex := do
  let mods := env.header.moduleNames
  let mut ix : AttrIndex := {}
  let simpMap ← Meta.simpExtensionMapRef.get
  let simpSets := (simpMap.toArray.map (·.1)).qsort (fun a b => a.toString < b.toString)
  ix := { ix with simpSets := simpSets.map toString }
  for attr in simpSets do
    let some ext := simpMap[attr]? | continue
    for i in [0:mods.size] do
      let recIn := toJson (mods[i]!).toString
      for e in ext.ext.getModuleEntries env (i : ModuleIdx) do
        let (scope, se) := scopeJson e
        match se with
        | .thm t =>
          if let .decl n post inv := t.origin then
            ix := { ix with simp := AttrIndex.add ix.simp n (Json.mkObj [
              ("simp_set", toJson attr.toString), ("entry", toJson "theorem"),
              ("priority", toJson t.priority), ("post", toJson post), ("inv", toJson inv),
              ("perm", toJson t.perm), ("rfl", toJson t.rfl), ("scope", scope),
              ("recorded_in", recIn)]) }
        | .toUnfold n =>
          ix := { ix with simp := AttrIndex.add ix.simp n (Json.mkObj [
            ("simp_set", toJson attr.toString), ("entry", toJson "unfold"),
            ("scope", scope), ("recorded_in", recIn)]) }
        | .toUnfoldThms n thms =>
          ix := { ix with simp := AttrIndex.add ix.simp n (Json.mkObj [
            ("simp_set", toJson attr.toString), ("entry", toJson "unfold-equations"),
            ("equations", namesJson thms), ("scope", scope), ("recorded_in", recIn)]) }
  for i in [0:mods.size] do
    let recIn := toJson (mods[i]!).toString
    for e in Meta.instanceExtension.ext.getModuleEntries env (i : ModuleIdx) do
      let (scope, ie) := scopeJson e
      if let some n := ie.globalName? then
        ix := { ix with inst := AttrIndex.add ix.inst n (Json.mkObj [
          ("priority", toJson ie.priority), ("attr_kind", toJson (attrKindStr ie.attrKind)),
          ("synth_order", toJson ie.synthOrder), ("scope", scope), ("recorded_in", recIn)]) }
    for e in Meta.coeExt.ext.getModuleEntries env (i : ModuleIdx) do
      let (scope, (n, info)) := scopeJson e
      ix := { ix with coe := AttrIndex.add ix.coe n (Json.mkObj [
        ("num_args", toJson info.numArgs), ("coercee", toJson info.coercee),
        ("type", toJson (coeTypeStr info.type)), ("scope", scope), ("recorded_in", recIn)]) }
    for e in Meta.Ext.extExtension.ext.getModuleEntries env (i : ModuleIdx) do
      let (scope, et) := scopeJson e
      ix := { ix with ext := AttrIndex.add ix.ext et.declName (Json.mkObj [
        ("priority", toJson et.priority), ("scope", scope), ("recorded_in", recIn)]) }
    for (n, st) in reducibilityCoreExt.getModuleEntries env (i : ModuleIdx) do
      ix := { ix with red := AttrIndex.add ix.red n (Json.mkObj [
        ("status", toJson (redStr st)), ("source", toJson "core"), ("recorded_in", recIn)]) }
    for e in reducibilityExtraExt.ext.getModuleEntries env (i : ModuleIdx) do
      let (scope, (n, st)) := scopeJson e
      ix := { ix with red := AttrIndex.add ix.red n (Json.mkObj [
        ("status", toJson (redStr st)), ("source", toJson "extra"), ("scope", scope),
        ("recorded_in", recIn)]) }
  ix := { ix with coeQueried := true }
  return ix

def attributesJson (env? : Option Environment) (ix? : Option AttrIndex) (n : Name) : Json :=
  match env?, ix? with
  | some env, some ix =>
    let red := redStr (getReducibilityStatusCore env n)
    Json.mkObj [
      ("status", toJson "queried"),
      ("scope", toJson "all-loaded-modules"),
      ("simp_sets_queried", toJson ix.simpSets),
      ("simp", .arr (ix.simp.getD n #[])),
      ("instance", .arr (ix.inst.getD n #[])),
      ("coe", .arr (ix.coe.getD n #[])),
      ("coe_decl", toJson (Meta.coeDeclAttr.hasTag env n)),
      ("ext", .arr (ix.ext.getD n #[])),
      ("reducibility", toJson red),
      ("reducible", toJson (red == "reducible")),
      ("irreducible", toJson (red == "irreducible")),
      ("reducibility_entries", .arr (ix.red.getD n #[])),
      ("not_queried", toJson #["user-defined attributes not registered in this executable",
        "simp sets not registered in this executable", "local attributes (never stored)"])]
  | _, _ => Json.mkObj [
      ("status", toJson "not-queried"),
      ("reason", toJson "scan mode: no imported environment"),
      ("simp", .null), ("instance", .null), ("coe", .null), ("coe_decl", .null),
      ("ext", .null), ("reducibility", .null), ("reducible", .null), ("irreducible", .null)]

/-! ## Axiom census -/

instance : MonadEnv (StateM Environment) where
  getEnv := get
  modifyEnv := modify

/-- Constants reachable from `roots` (types, values, inductive constructors)
    that are absent from `env`.  Explicit worklist; `visited` is shared. -/
def missingReachable (env : Environment) (roots : Array Name) (visited0 : NameSet) :
    NameSet × NameSet := Id.run do
  let mut visited := visited0
  let mut missing : NameSet := {}
  let mut work := roots
  while true do
    let some c := work.back? | break
    work := work.pop
    if visited.contains c then continue
    visited := visited.insert c
    match env.find? c with
    | none => missing := missing.insert c
    | some ci =>
      let mut s := depsInto {} ci.type
      if let some v := ci.value? (allowOpaque := true) then s := depsInto s v
      if let .inductInfo d := ci then
        for ctor in d.ctors do s := s.insert ctor
      for n in s do work := work.push n
  return (visited, missing)

/-! ### Transitive axioms, memoized across declarations (phase 10.1)

`Lean.collectAxioms` starts from an empty cache on every call, and with
`loadExts := false` the imported-axioms extension is empty, so each call walks
the whole import closure again: on T100 this was 26 s of a 34 s export. The
answer of a fresh `collectAxioms c` is exactly the set of `axiomInfo`
constants reachable from `c` over its edges (type and value constants;
inductive to constructors), which is what is computed here once for the run:
Tarjan strongly connected components, each component's set being the union of
its members' own axioms and its successors' sets. Edges follow
`Lean.CollectAxioms.collect` (kernel view of the private environment). -/
namespace AxiomMemo

structure St where
  index : Std.HashMap Name Nat := {}
  low : Std.HashMap Name Nat := {}
  onStack : NameSet := {}
  stack : Array Name := #[]
  next : Nat := 0
  acc : Std.HashMap Name NameSet := {}
  done : Std.HashMap Name (Array Name) := {}

def edges (env : Environment) (c : Name) : Array Name × Bool :=
  let used (e : Expr) := e.getUsedConstants
  match env.checked.get.find? c with
  | some (.axiomInfo v)  => (used v.type, true)
  | some (.defnInfo v)   => (used v.type ++ used v.value, false)
  | some (.thmInfo v)    => (used v.type ++ used v.value, false)
  | some (.opaqueInfo v) => (used v.type ++ used v.value, false)
  | some (.quotInfo _)   => (#[], false)
  | some (.ctorInfo v)   => (used v.type, false)
  | some (.recInfo v)    => (used v.type, false)
  | some (.inductInfo v) => (used v.type ++ v.ctors.toArray, false)
  | none                 => (#[], false)

partial def visit (env : Environment) (v : Name) : StateM St Unit := do
  let s ← get
  let i := s.next
  set { s with index := s.index.insert v i, low := s.low.insert v i, next := i + 1,
               onStack := s.onStack.insert v, stack := s.stack.push v,
               acc := s.acc.insert v (if (edges env v).2 then ({} : NameSet).insert v else {}) }
  for w in (edges env v).1 do
    let s ← get
    if let some r := s.done[w]? then
      modify fun s => { s with acc := s.acc.insert v (r.foldl (·.insert ·) (s.acc.getD v {})) }
    else if s.index.contains w then
      -- on the stack: same component, its axioms join at the component's root
      modify fun s => { s with low := s.low.insert v (min (s.low.getD v i) (s.index.getD w i)) }
    else
      visit env w
      let s ← get
      if let some r := s.done[w]? then
        modify fun s => { s with acc := s.acc.insert v (r.foldl (·.insert ·) (s.acc.getD v {})) }
      else
        modify fun s => { s with low := s.low.insert v (min (s.low.getD v i) (s.low.getD w i)) }
  let s ← get
  if s.low.getD v i == i then
    -- pop the component rooted at v
    let mut st := s.stack
    let mut members : Array Name := #[]
    let mut union : NameSet := {}
    repeat
      let some m := st.back? | break
      st := st.pop
      members := members.push m
      union := (s.acc.getD m {}).foldl (·.insert ·) union
      if m == v then break
    let res := union.toArray.qsort Name.lt
    set { s with stack := st,
                 onStack := members.foldl (·.erase ·) s.onStack,
                 done := members.foldl (fun d m => d.insert m res) s.done }

/-- Transitive axioms of every name in `roots`, extending `s0`. -/
def run (env : Environment) (roots : Array Name) (s0 : St) : St :=
  let go : StateM St Unit := roots.forM fun c => do
    let s : St ← get
    if !s.done.contains c then visit env c
  (go.run s0).2

end AxiomMemo

structure Census where
  env? : Option Environment
  /-- constants of the module being scanned (scan mode only) -/
  local? : Option (Std.HashMap Name ConstantInfo)
  /-- whether every constant reachable from this module is present -/
  closureComplete : Option Bool
  /-- scan mode: public `axiomInfo` stubs whose real kind is unknown -/
  localStubs : NameSet := {}
  /-- environment mode: transitive axioms per constant, computed once per run
  (`AxiomMemo`); a constant missing here falls back to `collectAxioms` -/
  axioms? : Option (Std.HashMap Name (Array Name)) := none

def censusJson (cx : Census) (ci : ConstantInfo) (direct : Array Name) (directComplete : Bool) : Json :=
  match cx.env? with
  | some env => Id.run do
    let mut ax : Array Name := #[]
    let mut miss : Array Name := #[]
    for d in direct do
      match env.find? d with
      | some (.axiomInfo _) => ax := ax.push d
      | some _ => pure ()
      | none => miss := miss.push d
    let directStatus :=
      if !miss.isEmpty then "incomplete-missing-constants"
      else if directComplete then "complete" else "incomplete-value-unavailable"
    let closureOk := cx.closureComplete.getD false
    let (missingT, transStatus) : Array Name × String :=
      if closureOk then (#[], "collected")
      else
        let (_, m) := missingReachable env #[ci.name] {}
        if m.isEmpty then (#[], "collected")
        else (sortedNames m, "incomplete-missing-constants")
    let axs := match cx.axioms? >>= (·[ci.name]?) with
      | some a => a
      | none => (collectAxioms (m := StateM Environment) ci.name).run' env
    let axs := axs.qsort (fun a b => a.toString < b.toString)
    Json.mkObj [
      ("direct_syntactic_deps", namesJson direct),
      ("direct_syntactic_deps_status", toJson (if directComplete then "complete" else "incomplete-value-unavailable")),
      ("direct_axiom_deps", namesJson ax),
      ("direct_axiom_deps_status", toJson directStatus),
      ("missing_direct_deps", namesJson miss),
      ("transitive_axioms", namesJson axs),
      ("transitive_status", toJson transStatus),
      ("missing_transitive_constants", namesJson (missingT.extract 0 50)),
      ("transitive_method", toJson "Lean.collectAxioms over importModules(level := private, loadExts := false), setExporting false")]
  | none => Id.run do
    let loc := cx.local?.getD {}
    let mut ax : Array Name := #[]
    let mut unres : Array Name := #[]
    let mut unknown : Nat := 0
    for d in direct do
      match loc[d]? with
      | some (.axiomInfo _) => if cx.localStubs.contains d then unres := unres.push d else ax := ax.push d
      | some _ => pure ()
      | none => unknown := unknown + 1
    let status :=
      if !unres.isEmpty then "module-local-stubs-unresolved"
      else if unknown == 0 then "module-local-complete" else "module-local-only"
    Json.mkObj [
      ("direct_syntactic_deps", namesJson direct),
      ("direct_syntactic_deps_status", toJson (if directComplete then "complete" else "incomplete-value-unavailable")),
      ("direct_axiom_deps", namesJson ax),
      ("direct_axiom_deps_status", toJson status),
      ("unresolved_direct_deps", namesJson unres),
      ("direct_deps_outside_module", toJson unknown),
      ("transitive_axioms", .null),
      ("transitive_status", toJson "not-collected-scan-mode"),
      ("transitive_method", .null)]

/-! ## Records -/

/-- How the declaration kind was established. -/
inductive KindStatus where
  /-- from an environment or a complete set of shards -/
  | extracted
  /-- `axiomInfo` read from the public shard of a module-system file with no
      private shard: it may be a theorem or definition whose body was not exported -/
  | publicStubPossible

def KindStatus.str : KindStatus → String
  | .extracted => "extracted"
  | .publicStubPossible => "public-stub-unresolved"

structure Ctx where
  opts : Opts
  module : String
  sourceFile : String
  census : Census
  attrs? : Option AttrIndex

/-- Source range of a declaration from the environment's `declRangeExt`
(line 1-based, column in codepoints); `null` without an environment or range. -/
def rangeJson (env? : Option Environment) (n : Name) : Json :=
  match env? with
  | none => .null
  | some env => match declRangeExt.find? (level := .server) env n with
    | none => .null
    | some r => Json.mkObj [
        ("start_line", toJson r.range.pos.line), ("start_col", toJson r.range.pos.column),
        ("end_line", toJson r.range.endPos.line), ("end_col", toJson r.range.endPos.column)]

def namesOf (l : List Name) : Json := .arr (l.map fun n => toJson n.toString).toArray

def safetyStr : DefinitionSafety → String
  | .safe => "safe" | .unsafe => "unsafe" | .partial => "partial"

def hintsJson : ReducibilityHints → Json
  | .opaque => Json.mkObj [("kind", toJson "opaque")]
  | .abbrev => Json.mkObj [("kind", toJson "abbrev")]
  | .regular h => Json.mkObj [("kind", toJson "regular"), ("height", toJson h.toNat)]

def record (cx : Ctx) (ci : ConstantInfo) (ks : KindStatus := .extracted)
    (modulePrivateChecked : Bool := false) : Json := Id.run do
  let o := cx.opts
  let us := ci.levelParams
  let kind : String := match ci with
    | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .axiomInfo _ => "axiom"
    | .opaqueInfo _ => "opaque" | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor"
    | .recInfo _ => "recursor" | .quotInfo _ => "quot"
  let value? : Option Expr := match ci with
    | .defnInfo d => some d.value | .thmInfo d => some d.value | .opaqueInfo d => some d.value
    | _ => none
  -- body emission policy
  let (body, bodyStatus) : Option Expr × String := match ci, value? with
    | .thmInfo _, some v => if o.includeProofs then (some v, "extracted") else (none, "omitted-policy")
    | _, some v => (some v, "extracted")
    | .axiomInfo _, none =>
      match ks with
      | .publicStubPossible => (none, "unavailable")
      | .extracted => (none, "not-applicable")
    | _, none => (none, "not-applicable")
  let (body, bodyStatus) :=
    if o.maxBodyNodes > 0 then
      match body with
      | some b => if exprNodeCountBounded b o.maxBodyNodes > o.maxBodyNodes
                  then (none, "omitted-budget") else (some b, bodyStatus)
      | none => (none, bodyStatus)
    else (body, bodyStatus)
  -- mutual groups and kind-specific metadata
  let (mutualGroup, extra) : Json × Json := match ci with
    | .defnInfo d => (namesOf d.all, Json.mkObj [
        ("safety", toJson (safetyStr d.safety)), ("all", namesOf d.all)])
    | .thmInfo d => (namesOf d.all, Json.mkObj [("all", namesOf d.all)])
    | .axiomInfo d => (.null, Json.mkObj [("is_unsafe", toJson d.isUnsafe)])
    | .opaqueInfo d => (namesOf d.all, Json.mkObj [("is_unsafe", toJson d.isUnsafe), ("all", namesOf d.all)])
    | .inductInfo d => (namesOf d.all, Json.mkObj [
        ("num_params", toJson d.numParams), ("num_indices", toJson d.numIndices),
        ("all", namesOf d.all), ("ctors", namesOf d.ctors),
        ("num_nested", toJson d.numNested), ("is_rec", toJson d.isRec),
        ("is_reflexive", toJson d.isReflexive), ("is_unsafe", toJson d.isUnsafe)])
    | .ctorInfo d => (.null, Json.mkObj [
        ("induct", toJson d.induct.toString), ("cidx", toJson d.cidx),
        ("num_params", toJson d.numParams), ("num_fields", toJson d.numFields),
        ("is_unsafe", toJson d.isUnsafe)])
    | .recInfo d => (namesOf d.all, Json.mkObj [
        ("all", namesOf d.all),
        ("num_params", toJson d.numParams), ("num_indices", toJson d.numIndices),
        ("num_motives", toJson d.numMotives), ("num_minors", toJson d.numMinors),
        ("k", toJson d.k), ("is_unsafe", toJson d.isUnsafe),
        ("rules", .arr (d.rules.map fun r => Json.mkObj [
          ("ctor", toJson r.ctor.toString), ("nfields", toJson r.nfields),
          ("rhs", tree us r.rhs), ("rhs_binders", .arr (binders r.rhs)),
          ("rhs_deps", depsJson r.rhs)]).toArray)])
    | .quotInfo d => (.null, Json.mkObj [("quot_kind", toJson (quotKind d.kind))])
  let extra := match extra with
    | .obj kv => Json.obj ((kv.insert "module_private_checked" (toJson modulePrivateChecked)).insert
        "body_omitted_reason" (if bodyStatus == "omitted-budget" then toJson "body-node-budget" else .null))
    | j => j
  let ruleDeps : NameSet := match ci with
    | .recInfo d => d.rules.foldl (fun s r => depsInto s r.rhs) {}
    | _ => {}
  let valueDeps : NameSet := match value? with
    | some v => depsInto {} v
    | none => {}
  let typeDeps := depsInto {} ci.type
  let direct := sortedNames ((typeDeps.foldl (·.insert ·) valueDeps).foldl (·.insert ·) ruleDeps)
  let valueStatus := match ci, ks with
    | .axiomInfo _, .publicStubPossible => "unavailable"
    | _, _ => if value?.isSome then "complete" else "not-applicable"
  let directComplete := valueStatus != "unavailable"
  -- shared-dag/v1: one node table for type and body; trees stay null.
  let shared? : Option (SharedTable × Nat × TreeStats × Option (Nat × TreeStats)) :=
    if o.sharedExprs then
      let (tb, tr, ts) := SharedTable.add {} us o.structuredNames ci.type
      match body with
      | some b => let (tb2, br, bs) := tb.add us o.structuredNames b; some (tb2, tr, ts, some (br, bs))
      | none => some (tb, tr, ts, none)
    else none
  let (typeTree, typeStats) := match shared? with
    | some (_, _, ts, _) => (Json.null, ts)
    | none => treeWithStats us ci.type
  let (bodyTree, bodyStats) : Json × Json := match shared?, body with
    | some (_, _, _, some (_, bs)), _ => (.null, bs.json)
    | some _, _ => (.null, .null)
    | none, some b => let (t, s) := treeWithStats us b; (t, s.json)
    | none, none => (.null, .null)
  let sharedFields : List (String × Json) := match shared? with
    | some (tb, tr, _, br?) => [("expr_encoding", toJson "shared-dag/v1"), ("expr_nodes", .arr tb.nodes),
        ("type_root", toJson tr), ("body_root", match br? with | some (br, _) => toJson br | none => .null)]
    | none => []
  let safety := match ci with
    | .defnInfo d => safetyStr d.safety
    | _ => if ci.isUnsafe then "unsafe" else "safe"
  return Json.mkObj <| [
    ("schema_version", toJson 2),
    ("schema", toJson "export-ir-v2"),
    ("module", toJson cx.module),
    ("source_file", toJson cx.sourceFile),
    ("decl_range", rangeJson cx.census.env? ci.name),
    ("name", toJson ci.name.toString),
    ("kind", toJson kind),
    ("kind_status", toJson ks.str),
    ("is_private_name", toJson (isPrivateName ci.name)),
    ("level_params", namesOf us),
    ("type_tree", typeTree),
    ("body_tree", bodyTree),
    ("body_status", toJson bodyStatus),
    ("type_binders", .arr (if o.sharedExprs then #[] else binders ci.type)),
    ("body_binders", .arr (match body with | some b => if o.sharedExprs then #[] else binders b | none => #[])),
    ("deps_type", namesJson (sortedNames typeDeps)),
    ("deps_body", match body with | some b => depsJson b | none => Json.arr #[]),
    ("deps_value", namesJson (sortedNames valueDeps)),
    ("deps_value_status", toJson valueStatus),
    ("deps_rules", namesJson (sortedNames ruleDeps)),
    ("deps_direct", namesJson direct),
    ("is_unsafe", toJson ci.isUnsafe),
    ("safety", toJson safety),
    ("reducibility_hints", match ci with | .defnInfo d => hintsJson d.hints | _ => .null),
    ("mutual_group", mutualGroup),
    ("axiom_census", censusJson cx.census ci direct directComplete),
    ("attributes", attributesJson cx.census.env? cx.attrs? ci.name),
    ("tree_stats", Json.mkObj [("type", typeStats.json), ("body", bodyStats)]),
    ("extra", extra)] ++ sharedFields ++ (if o.structuredNames then [("structured_names", Json.mkObj [
      ("name", nm ci.name),
      ("level_params", .arr (us.map nm).toArray),
      ("type_binders", .arr (if o.sharedExprs then #[] else binderNames ci.type)),
      ("body_binders", .arr (match body with
        | some b => if o.sharedExprs then #[] else binderNames b | none => #[]))])] else [])

/-! ## Provenance -/

structure Shard where
  module : String
  role : String
  path : String
  present : Bool
  loaded : Bool
  hash : Bool

def shardJson (s : Shard) : IO Json := do
  let (digest, bytes, hstatus) ← if s.present && s.hash then
      try
        let b ← IO.FS.readBinFile s.path
        pure (toJson (Sha256.hex b), toJson b.size, "hashed")
      catch e => pure (Json.null, Json.null, s!"read-failed: {e}")
    else pure (Json.null, Json.null,
      if !s.present then "absent" else if s.loaded then "loaded-not-hashed" else "discovered-not-loaded")
  return Json.mkObj [
    ("module", toJson s.module), ("role", toJson s.role), ("path", toJson s.path),
    ("exists", toJson s.present), ("loaded", toJson s.loaded),
    ("sha256", digest), ("bytes", bytes), ("hash_status", toJson hstatus)]

/-- The three declaration shards of a module next to `olean`; `loaded` per role. -/
def shardsOf (module olean : String) (loadedServer loadedPriv hash : Bool) : IO (Array Shard) := do
  let mut out := #[]
  for (role, path, loaded) in [("olean", olean, true),
      ("olean.server", olean ++ ".server", loadedServer),
      ("olean.private", olean ++ ".private", loadedPriv)] do
    let ex ← System.FilePath.pathExists path
    out := out.push { module, role, path, present := ex, loaded := loaded && ex, hash := hash && ex }
  return out

def exporterMode : IO String := do
  let app ← IO.appPath
  let b := baseName app.toString
  return if b == "lean" || b == "lean.exe" then "interpreted" else "native"

def toolchainJson : Json := Json.mkObj [
  ("lean_version", toJson Lean.versionString), ("lean_githash", toJson Lean.githash)]

def jsonStr (j : Json) (k : String) : String :=
  match j.getObjValD k with
  | .str s => s
  | _ => ""

/-- Every loaded or present shard listed was hashed (no read failure, no
module without a located `.olean`). -/
def allHashed (arts : Array Json) : Bool :=
  arts.all fun a =>
    let st := jsonStr a "hash_status"
    st == "hashed" || st == "absent" && jsonStr a "role" != "olean"

def provenanceJson (shards : Array Shard) (coverage : String) (envAuth : Bool) : IO Json := do
  let mut arts := #[]
  for s in shards do arts := arts.push (← shardJson s)
  -- the claim requires that the asserted coverage was actually hashed
  let envAuth := envAuth && allHashed arts
  return Json.mkObj [
    ("hash_alg", toJson "sha256"),
    ("toolchain", toolchainJson),
    ("exporter_mode", toJson (← exporterMode)),
    ("artifacts", .arr arts),
    ("coverage", toJson coverage),
    ("environment_authenticated", toJson envAuth),
    ("excluded", toJson #[".ir / .ir.sig compiled-code artifacts",
      "toolchain binaries", "bytes changed between hashing and mapping (read separately)"])]

/-! ## Receipts -/

structure Timings where
  importNs : Nat := 0
  extractNs : Nat := 0
  serializeNs : Nat := 0
  provenanceNs : Nat := 0

def Timings.json (t : Timings) : Json := Json.mkObj [
  ("import_ms", toJson (t.importNs / 1000000)), ("extract_ms", toJson (t.extractNs / 1000000)),
  ("serialize_ms", toJson (t.serializeNs / 1000000)),
  ("provenance_ms", toJson (t.provenanceNs / 1000000)),
  ("import_us", toJson (t.importNs / 1000)), ("extract_us", toJson (t.extractNs / 1000)),
  ("serialize_us", toJson (t.serializeNs / 1000)), ("provenance_us", toJson (t.provenanceNs / 1000))]

structure ReceiptIn where
  requested : String
  module? : Option String
  moduleComplete : Bool
  emitted : Nat := 0
  filtered : Nat := 0
  truncated : Bool := false
  outcome : String
  error? : Option String := none
  environmentError? : Option String := none
  extractionMode : String
  provenance : Json := .null
  timings : Timings := {}
  kindCounts : Std.HashMap String Nat := {}
  bodyCounts : Std.HashMap String Nat := {}
  /-- `ModuleData.imports` of the requested module (null when not read). -/
  imports : Json := .null

def importsJson (md : ModuleData) : Json :=
  .arr (md.imports.map fun i => Json.mkObj [
    ("module", toJson i.module.toString), ("import_all", toJson i.importAll),
    ("is_exported", toJson i.isExported), ("is_meta", toJson i.isMeta)])

def countsJson (m : Std.HashMap String Nat) : Json :=
  Json.mkObj ((m.toArray.qsort (fun a b => a.1 < b.1)).toList.map fun (k, v) => (k, toJson v))

/-- SHA-256 of the requested module's loaded `.olean`, read back from the
provenance block (null when it was not hashed). -/
def requestedDigest (r : ReceiptIn) : Json :=
  match r.provenance.getObjValD "artifacts" with
  | .arr xs =>
    match xs.find? (fun a => jsonStr a "role" == "olean" && some (jsonStr a "module") == r.module?) with
    | some a => a.getObjValD "sha256"
    | none => .null
  | _ => .null

def emitReceipt (o : Opts) (r : ReceiptIn) : IO Unit := do
  let moduleField := if r.moduleComplete then (match r.module? with | some m => toJson m | none => .null) else .null
  let omittedKnown := !r.truncated && r.outcome == "emitted"
  let mut fields : List (String × Json) := [
    ("schema", toJson "aleph_ir.export_receipt/v2"),
    ("kind", toJson "export_receipt"),
    ("record_schema", toJson "export-ir-v2"),
    ("requested_artifact", toJson r.requested),
    ("artifact_digest", requestedDigest r),
    ("artifact_digest_alg", toJson "sha256"),
    ("compiler_identity", toJson Lean.versionString),
    ("module_identity", moduleField),
    ("module_identity_complete", toJson r.moduleComplete),
    ("extraction_mode", toJson r.extractionMode),
    ("records_emitted", toJson r.emitted),
    ("records_omitted", if omittedKnown then toJson r.filtered else .null),
    ("records_omitted_known", toJson omittedKnown),
    ("filtering_policy", toJson (filteringPolicy o)),
    ("truncation", toJson r.truncated),
    ("proof_body_policy", toJson (if o.includeProofs then "included" else "omitted")),
    ("theorem_body_is_extracted_proof", toJson o.includeProofs),
    ("omitted_theorem_body_is_extracted_proof", toJson false),
    ("kind_counts", countsJson r.kindCounts),
    ("body_status_counts", countsJson r.bodyCounts),
    ("provenance", r.provenance),
    ("module_imports", r.imports),
    ("process_outcome", toJson r.outcome)]
  if let some e := r.error? then fields := fields ++ [("error", toJson e)]
  if let some e := r.environmentError? then
    fields := fields ++ [("environment_error", toJson e),
      ("environment_fallback", toJson "scan: census not collected, attributes not queried")]
  if o.timings then fields := fields ++ [("timings", r.timings.json)]
  IO.eprintln (Json.mkObj fields).compress

def failReceipt (o : Opts) (file modStr outcome err mode : String) : IO Unit :=
  emitReceipt o { requested := file, module? := some modStr, moduleComplete := true,
                  outcome := outcome, error? := some err, extractionMode := mode }

def bump (m : Std.HashMap String Nat) (k : String) : Std.HashMap String Nat :=
  m.insert k (m.getD k 0 + 1)

/-- Emit the records of one module's constants; returns the updated receipt. -/
def emitConstants (cx : Ctx) (consts : Array ConstantInfo)
    (resolve : ConstantInfo → ConstantInfo × KindStatus) (privChecked : Bool)
    (r0 : ReceiptIn) : IO ReceiptIn := do
  let mut r := r0
  for ci0 in consts do
    if r.emitted ≥ cx.opts.maxDecls then
      r := { r with truncated := true }
      break
    if skipped cx.opts ci0.name then
      r := { r with filtered := r.filtered + 1 }
      continue
    let t0 ← IO.monoNanosNow
    let (ci, ks) := resolve ci0
    let row := record cx ci ks privChecked
    let kindS := jsonStr row "kind"
    let bodyS := jsonStr row "body_status"
    let t1 ← IO.monoNanosNow
    IO.println row.compress
    let t2 ← IO.monoNanosNow
    r := { r with emitted := r.emitted + 1, kindCounts := bump r.kindCounts kindS,
                  bodyCounts := bump r.bodyCounts bodyS,
                  timings := { r.timings with extractNs := r.timings.extractNs + (t1 - t0),
                                              serializeNs := r.timings.serializeNs + (t2 - t1) } }
  return r

/-! ## Scan mode -/

@[noinline] def scanLoaded (o : Opts) (module file : String) (hasPriv hasServer : Bool)
    (r0 : ReceiptIn) (t0 : Nat) (loaded : Array (ModuleData × CompactedRegion)) : IO Unit := do
  let some (baseMd, _) := loaded[0]? | emitReceipt o { r0 with outcome := "failed", error? := some "no module data" }
  let mut privMap : Std.HashMap Name ConstantInfo := {}
  if hasPriv then
    if let some (privMd, _) := loaded.back? then
      for pci in privMd.constants do privMap := privMap.insert pci.name pci
  -- private shard information wins over public `axiomInfo` stubs
  let localMap := baseMd.constants.foldl
    (fun m ci => if m.contains ci.name then m else m.insert ci.name ci) privMap
  let isModuleFile := baseMd.isModule
  let resolve (ci : ConstantInfo) : ConstantInfo × KindStatus :=
    match ci with
    | .axiomInfo _ =>
      if hasPriv then
        match privMap[ci.name]? with
        | some (.axiomInfo _) => (ci, .extracted)
        | some other => (other, .extracted)
        | none => (ci, if isModuleFile then .publicStubPossible else .extracted)
      else (ci, if isModuleFile then .publicStubPossible else .extracted)
    | _ => (ci, .extracted)
  let stubs : NameSet := baseMd.constants.foldl (fun st ci =>
    match resolve ci with
    | (_, .publicStubPossible) => st.insert ci.name
    | _ => st) {}
  let cx : Ctx := { opts := o, module, sourceFile := file,
                    census := { env? := none, local? := some localMap, closureComplete := none,
                                localStubs := stubs },
                    attrs? := none }
  let t1 ← IO.monoNanosNow
  -- constants only present in the private shard (private declarations)
  let baseNames := baseMd.constants.foldl (fun s ci => s.insert ci.name) ({} : NameSet)
  let privOnly := (privMap.toArray.map (·.2)).filter (fun ci => !baseNames.contains ci.name)
    |>.qsort (fun a b => a.name.toString < b.name.toString)
  let r ← emitConstants cx (baseMd.constants ++ privOnly) resolve hasPriv
    { r0 with timings := { importNs := t1 - t0 } }
  let t2 ← IO.monoNanosNow
  let shards ← shardsOf module file (hasPriv && hasServer) hasPriv true
  let prov ← provenanceJson shards "requested-module-shards" false
  let t3 ← IO.monoNanosNow
  emitReceipt o { r with provenance := prov, imports := importsJson baseMd,
                         timings := { r.timings with provenanceNs := t3 - t2 } }

def scanFile (o : Opts) (module : String) (moduleComplete : Bool) (file : String)
    (envError? : Option String := none) : IO Unit := do
  let t0 ← IO.monoNanosNow
  let basePath := System.FilePath.mk file
  let serverPath := file ++ ".server"
  let privPath := file ++ ".private"
  let hasServer ← System.FilePath.pathExists serverPath
  let hasPriv ← System.FilePath.pathExists privPath
  let parts : Array System.FilePath :=
    if hasPriv then (if hasServer then #[basePath, serverPath, privPath] else #[basePath, privPath])
    else #[basePath]
  let r0 : ReceiptIn := { requested := file, module? := some module, moduleComplete,
                          outcome := "emitted", extractionMode := "scan",
                          environmentError? := envError? }
  let loaded ← try pure (Except.ok (← readModuleDataParts parts))
    catch e => pure (Except.error (toString e))
  match loaded with
  | .error e =>
    emitReceipt o { r0 with outcome := "failed", error? := some e }
  | .ok loaded =>
    let regions : Array CompactedRegion := loaded.map (·.2)
    -- `loaded` is consumed here; every object of the regions is dead when it returns
    scanLoaded o module file hasPriv hasServer r0 t0 loaded
    (← IO.getStdout).flush
    for region in regions do
      unsafe CompactedRegion.free region

/-! ## Environment mode -/

structure PairIn where
  moduleStr : String
  file : String

def sysrootOf (o : Opts) : IO System.FilePath := do
  match o.sysroot with
  | some d => pure (System.FilePath.mk d)
  | none => findSysroot

/-- Shards Lean read for each loaded module (`readModuleDataPartsOfMod`: `.olean`,
    plus `.server` and `.private` for module-system files). -/
def loadedShards (env : Environment) (hashMods : NameSet) (hashAll : Bool) : IO (Array Shard) := do
  let mut out := #[]
  for i in [0:env.header.modules.size] do
    let mod := env.header.modules[i]!.module
    let isMod := (env.header.moduleData[i]?.map (·.isModule)).getD false
    let path ← try pure (some (← findOLean mod)) catch _ => pure none
    match path with
    | none => out := out.push { module := mod.toString, role := "olean", path := "",
                                present := false, loaded := true, hash := false }
    | some p =>
      out := out ++ (← shardsOf mod.toString p.toString isMod isMod (hashAll || hashMods.contains mod))
  return out

partial def exportEnvPairs (o : Opts) (pairs : Array PairIn) : IO Unit := do
  let t0 ← IO.monoNanosNow
  -- validate pairs: module name decodes and the file ends in the module's path
  let mut good : Array (PairIn × Name) := #[]
  let mut roots : Array System.FilePath := #[]
  for p in pairs do
    let r0 : ReceiptIn := { requested := p.file, module? := some p.moduleStr, moduleComplete := true,
                            outcome := "failed", extractionMode := "environment" }
    match decodeName p.moduleStr with
    | none => emitReceipt o { r0 with error? := some s!"undecodable module name {p.moduleStr}" }
    | some mod =>
      match libRootOf p.file mod with
      | none =>
        let msg := s!"file does not end with {modRelPath mod}"
        emitReceipt o { r0 with outcome := "failed-module-path-mismatch", error? := some msg }
      | some root =>
        good := good.push (p, mod)
        unless roots.contains (System.FilePath.mk root) do roots := roots.push (System.FilePath.mk root)
  if good.isEmpty then return
  initSearchPath (← sysrootOf o) roots.toList
  -- every module must resolve to the given file
  let mut ok : Array (PairIn × Name) := #[]
  for (p, mod) in good do
    let r0 : ReceiptIn := { requested := p.file, module? := some p.moduleStr, moduleComplete := true,
                            outcome := "failed-module-path-mismatch", extractionMode := "environment" }
    let found ← try pure (some (← findOLean mod)) catch _ => pure none
    let a ← realPathStr p.file
    let b ← match found with | some f => realPathStr f.toString | none => pure none
    if a.isSome && a == b then ok := ok.push (p, mod)
    else emitReceipt o { r0 with error? := some s!"search path resolves {mod} to {found.map (·.toString)}, not {p.file}" }
  if ok.isEmpty then return
  let imports := ok.map fun (_, mod) => ({ module := mod } : Import)
  let envE ← try pure (Except.ok (← importModules imports {} (loadExts := false) (level := .private)))
    catch e => pure (Except.error (toString e))
  match envE with
  | .error e =>
    if ok.size > 1 then
      -- isolate the failing module(s): one import per module
      for (p, _) in ok do exportEnvPairs o #[p]
    else
      for (p, _) in ok do
        if o.envOrScan then scanFile o p.moduleStr true p.file (some e)
        else failReceipt o p.file p.moduleStr "failed-import" e "environment"
  | .ok env0 =>
    let env := env0.setExporting false
    let t1 ← IO.monoNanosNow
    let ix ← buildAttrIndex env
    let hashMods := ok.foldl (fun s (_, m) => s.insert m) ({} : NameSet)
    let shards ← loadedShards env hashMods o.hashAllLoaded
    let shardJsons ← shards.mapM shardJson
    let coverage := if o.hashAllLoaded then "all-loaded-declaration-shards" else "requested-module-shards"
    let t2 ← IO.monoNanosNow
    let mut axSt : AxiomMemo.St := {}
    for (p, mod) in ok do
      let some idx := env.getModuleIdx? mod
        | failReceipt o p.file p.moduleStr "failed" "module missing after import" "environment"
      let consts := (env.header.moduleData[idx.toNat]?.map (·.constants)).getD #[]
      -- closure completeness, once per module
      let (_, missing) := missingReachable env (consts.map (·.name)) {}
      axSt := AxiomMemo.run env (consts.map (·.name)) axSt
      let cx : Ctx := { opts := o, module := p.moduleStr, sourceFile := p.file,
                        census := { env? := some env, local? := none, closureComplete := some missing.isEmpty,
                                    axioms? := some axSt.done },
                        attrs? := some ix }
      -- take each constant from the environment (private view), never from a shard stub
      let resolve (ci : ConstantInfo) : ConstantInfo × KindStatus :=
        ((env.find? ci.name).getD ci, .extracted)
      let r0 : ReceiptIn := { requested := p.file, module? := some p.moduleStr, moduleComplete := true,
                              outcome := "emitted", extractionMode := "environment",
                              timings := { importNs := t1 - t0, provenanceNs := t2 - t1 } }
      let r ← emitConstants cx consts resolve true r0
      let mine := (shards.zip shardJsons).filter (fun (s, _) => s.module == mod.toString || o.hashAllLoaded)
      let prov := Json.mkObj [
        ("hash_alg", toJson "sha256"), ("toolchain", toolchainJson),
        ("exporter_mode", toJson (← exporterMode)),
        ("artifacts", .arr (mine.map (·.2))),
        ("loaded_modules", toJson (env.header.moduleNames.map toString)),
        ("loaded_module_count", toJson env.header.modules.size),
        ("coverage", toJson coverage),
        ("environment_authenticated", toJson (o.hashAllLoaded && allHashed (mine.map (·.2)))),
        ("excluded", toJson #[".ir / .ir.sig compiled-code artifacts", "toolchain binaries",
          "bytes changed between hashing and mapping (read separately)"])]
      emitReceipt o { r with provenance := prov,
                             imports := ((env.header.moduleData[idx.toNat]?).map importsJson).getD .null }
    -- release the imported regions; `env` is not used after this point
    (← IO.getStdout).flush
    unsafe env0.freeRegions

def envQuery (o : Opts) : IO Unit := do
  let some modName := o.moduleOverride
    | throw <| IO.userError "--env-query requires --module NAME"
  let some mod := decodeName modName
    | throw <| IO.userError s!"undecodable module name {modName}"
  let t0 ← IO.monoNanosNow
  initSearchPath (← sysrootOf o)
  let env0 ← importModules #[{ module := mod }] {} (loadExts := false) (level := .private)
  let env := env0.setExporting false
  let t1 ← IO.monoNanosNow
  let ix ← buildAttrIndex env
  let cx : Ctx := { opts := o, module := modName, sourceFile := modName,
                    census := { env? := some env, local? := none, closureComplete := none },
                    attrs? := some ix }
  let mut emitted : Nat := 0
  let mut omitted : Nat := 0
  let mut kinds : Std.HashMap String Nat := {}
  let mut bodies : Std.HashMap String Nat := {}
  for d in o.decls do
    let row : Json := match decodeName d with
      | none => Json.mkObj [("requested_name", toJson d), ("found", toJson false),
          ("record", .null), ("error", toJson "undecodable declaration name")]
      | some n => match env.find? n with
        | none => Json.mkObj [("requested_name", toJson d), ("found", toJson false),
            ("record", .null), ("error", toJson "declaration not found in imported environment")]
        | some ci => Json.mkObj [("requested_name", toJson d), ("found", toJson true),
            ("record", record cx ci .extracted true)]
    IO.println row.compress
    match row.getObjValD "record" with
    | .null => omitted := omitted + 1
    | r => emitted := emitted + 1; kinds := bump kinds (jsonStr r "kind"); bodies := bump bodies (jsonStr r "body_status")
  let shards ← loadedShards env {mod} o.hashAllLoaded
  let mine := shards.filter (fun s => s.module == modName || s.module == mod.toString || o.hashAllLoaded)
  let prov ← provenanceJson mine (if o.hashAllLoaded then "all-loaded-declaration-shards" else "requested-module-shards") o.hashAllLoaded
  -- the artifact Lean actually loaded for the module, so consumers can match it
  let requested ← try pure (← findOLean mod).toString catch _ => pure modName
  emitReceipt o { requested := requested, module? := some modName, moduleComplete := true,
                  emitted, filtered := omitted, outcome := "emitted", extractionMode := "environment",
                  provenance := prov, kindCounts := kinds, bodyCounts := bodies,
                  imports := ((env.getModuleIdx? mod).bind (fun i => env.header.moduleData[i.toNat]?)
                              |>.map importsJson).getD .null,
                  timings := { importNs := t1 - t0 } }
  (← IO.getStdout).flush
  unsafe env0.freeRegions

end ExportIR

def main (args : List String) : IO UInt32 := do
  let usage := "usage: aleph-export-ir --pairs [flags] MODULE FILE ... | [flags] [--module M] FILE.olean ... | --env-query --module M --decl NAME ..."
  match args with
  | "--pairs" :: rest =>
    let (o, items) ← match ExportIR.parse rest {} [] with
      | .ok v => pure v
      | .error e => IO.eprintln e; return 2
    if items.isEmpty || items.length % 2 != 0 || o.envQuery || o.moduleOverride.isSome then
      IO.eprintln "expected --pairs [flags] MODULE FILE [MODULE FILE ...]"
      return 2
    let arr := items.toArray
    let pairs := (List.range (arr.size / 2)).toArray.map fun i =>
      ({ moduleStr := arr[2*i]!, file := arr[2*i+1]! } : ExportIR.PairIn)
    if o.scanOnly then
      for p in pairs do ExportIR.scanFile o p.moduleStr true p.file
    else
      ExportIR.exportEnvPairs o pairs
    return 0
  | _ =>
    let (o, files) ← match ExportIR.parse args {} [] with
      | .ok v => pure v
      | .error e => IO.eprintln e; return 2
    if o.envQuery then
      if o.decls.isEmpty then
        IO.eprintln "usage: aleph-export-ir --env-query --module M --decl NAME [--decl NAME ...]"
        return 2
      ExportIR.envQuery o
      return 0
    if files.isEmpty then
      IO.eprintln usage
      return 2
    for f in files do
      ExportIR.scanFile o (ExportIR.moduleOf f o) o.moduleOverride.isSome f
    return 0
