import Lean
open Lean Meta Elab Tactic
namespace ArtinSoluble.Chain

structure St where
  facts : Std.HashMap Expr Expr := {}
  schemas : NameMap (Array (Expr × Expr)) := {}
  waiting : Array (Expr × Expr) := #[]
  failed : Std.HashSet Expr := {}
  heads : Std.HashMap Expr NameSet := {}

abbrev M := StateRefT St MetaM

def ours (n : Name) : Bool := [`ArtinGalois, `ArtinGaloisProofs, `ArtinSoluble].contains n.getRoot

def coreDef1 : List Name := [`ArtinGalois.Fam.canSpec, `ArtinSoluble.Main.trueLoci]
def loci : MetaM (Option Expr) := return (coreDef1.find? (← getEnv).contains).map mkConst

def norm (e : Expr) : MetaM Expr := do
  let l ← loci
  return ((← instantiateMVars e).consumeMData.headBeta.consumeMData).replace fun x =>
    if coreDef1.any x.isConstOf then l else none

def unfold1 (e : Expr) : MetaM (Option Expr) := do
  let .const n us := e.getAppFn | return none
  unless ours n do return none
  let .defnInfo d ← getConstInfo n | return none
  return some ((d.value.instantiateLevelParams d.levelParams us).beta e.getAppArgs)

def parts (e : Expr) : MetaM (Option (Name × Expr × Array Expr)) := do
  let .const n us := e.getAppFn | return none
  unless (n == ``And || ours n) && isStructure (← getEnv) n do return none
  let c := getStructureCtor (← getEnv) n
  let mut t := (c.type.instantiateLevelParams c.levelParams us).getForallBodyMaxDepth c.numParams
  let mut fs := #[]
  for _ in [:c.numFields] do
    if t.bindingBody!.hasLooseBVar 0 then return none
    fs := fs.push (t.bindingDomain!.instantiateRev e.getAppArgs)
    t := t.bindingBody!.lowerLooseBVars 1 1
  return some (n, mkAppN (.const c.name us) e.getAppArgs, fs)

def heads : Nat → Expr → M NameSet
  | 0, _ => return {}
  | k + 1, e => do
    let e := e.consumeMData.headBeta.consumeMData
    if e.isForall then return ← heads k e.getForallBody
    if let some s := (← get).heads[e]? then return s
    let .const n _ := e.getAppFn | return {}
    let mut s : NameSet := if ours n || e.isConst then NameSet.empty.insert n else {}
    let subs ← match ← parts e with
      | some (_, _, fs) => pure fs
      | none => pure (← unfold1 e).toArray
    for f in subs do for x in ← heads k f do s := s.insert x
    modify fun z => { z with heads := z.heads.insert e s }
    return s

def attempt (x : M (Option Expr)) : M (Option Expr) := do
  let m ← getMCtx
  let r ← x
  if r.isNone then setMCtx m
  return r

def extract (sub : Expr → M (Option Expr)) (g : Expr) (h : Name) : Nat → Expr → Expr → M (Option Expr)
  | 0, _, _ => return none
  | k + 1, pf, t => attempt do
    let t ← norm t
    if t.isForall then
      let (xs, bs, b) ← forallMetaTelescope t
      let some r ← extract sub g h k (mkAppN pf xs) b | return none
      for x in xs, bi in bs do
        if ← x.mvarId!.isAssigned then continue
        let a ← instantiateMVars (← inferType x)
        if bi.isInstImplicit then
          if let .some i ← trySynthInstance a then x.mvarId!.assign i; continue
        if a.hasMVar then return none
        unless ← isProp a do
          let some v := (← getLCtx).findDeclRev? fun d => if d.type == a then d.value? else none | return none
          x.mvarId!.assign v; continue
        let some p ← sub a | return none
        x.mvarId!.assign p
      return some (← instantiateMVars r)
    if t.isAppOf h then
      if ← withReducibleAndInstances (isDefEq t g) then return some pf
    unless (← heads 200 t).contains h do return none
    if let some (n, _, fs) ← parts t then
      for f in fs, i in [:fs.size] do
        if let some r ← extract sub g h k (.proj n i pf) f then return some r
      return none
    let some u ← unfold1 t | return none
    extract sub g h k pf u

def solve : Nat → List Expr → Array (Expr × Expr) → Expr → M (Option Expr)
  | 0, _, _, _ => return none
  | k + 1, above, hyps, g => do
    let g ← norm g
    if let some p := (← get).facts[g]? then return some p
    if let some x := hyps.find? (·.2 == g) then return some x.1
    if above.contains g || (← get).failed.contains g then return none
    let sub := solve k (g :: above)
    if let .forallE n a b bi := g then
      return ← withLocalDecl n bi a fun x => do
        let a' ← norm a
        let hs := if (← isProp a) then hyps.push (x, a') else hyps
        (← sub hs (b.instantiate1 x)).mapM fun p => mkLambdaFVars #[x] p
    let .const h _ := g.getAppFn | return none
    for (p, t) in hyps ++ ((← get).schemas.find? h).getD #[] do
      if (← heads 200 t).contains h then
        if let some r ← extract (sub hyps) g h 200 p t then return some r
    let r ← match ← parts g, ← unfold1 g with
      | some (_, c, fs), _ => (fs.foldlM (fun c f => return .app c (← OptionT.mk (sub hyps f))) c : OptionT M Expr).run
      | _, some u => sub hyps u
      | _, _ => pure none
    if r.isNone then modify fun z => { z with failed := z.failed.insert g }
    return r

def learn : Nat → Expr → Expr → M Unit
  | 0, _, _ => return
  | k + 1, pf, t => do
    let t ← norm t
    if (← get).facts.contains t then return
    let pf := mkApp2 (.const ``id [.zero]) t pf
    modify fun z => { z with facts := z.facts.insert t pf }
    if let .forallE _ a b _ := t then
      if a.isConstOf `ArtinGalois.Fam.CanP then
        if let some l ← loci then learn k (.app pf l) (b.instantiate1 l)
      else if ← isProp a then
        if let some p := (← get).facts[← norm a]? then learn k (.app pf p) (b.instantiate1 p)
        else modify fun z => { z with waiting := z.waiting.push (pf, t) }
      else for h in ← heads 200 t do
        modify fun z => { z with schemas := z.schemas.insert h (((z.schemas.find? h).getD #[]).push (pf, t)) }
    else if let some (n, _, fs) ← parts t then
      for f in fs, i in [:fs.size] do learn k (.proj n i pf) f
    else if let some u ← unfold1 t then learn k pf u

def saturate : Nat → M Unit
  | 0 => return
  | k + 1 => do
    let w ← modifyGet fun z => (z.waiting, { z with waiting := #[], failed := {} })
    let mut more := false
    for (pf, t) in w do
      if let some p ← solve 400 [] #[] t.bindingDomain! then
        learn 400 p t.bindingDomain!
        learn 400 (.app pf p) (t.bindingBody!.instantiate1 p)
        more := true
      else modify fun z => { z with waiting := z.waiting.push (pf, t) }
    if more then saturate k

def lacks : Nat → Expr → M (Array Expr)
  | 0, g => return #[g]
  | k + 1, g => do
    if (← solve 400 [] #[] g).isSome then return #[]
    let some (_, _, fs) ← parts ((← unfold1 g).getD g) | return #[g]
    fs.flatMapM (lacks k)

syntax "chain%" : term

elab "chain% " "[" ts:ident,* "]" : tactic => withMainContext do
  let g ← getMainGoal
  instantiateMVarDeclMVars g
  g.withContext do
  let mut ps ← ts.getElems.mapM fun t => do
    let c ← getConstInfo (← realizeGlobalConstNoOverload t)
    return Expr.const c.name (c.levelParams.map fun _ => .zero)
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← isProp d.type) then ps := ps.push d.toExpr
  let run : M Unit := do
    for p in ps do learn 400 p (← inferType p)
    saturate 5000
    if let some p ← solve 400 [] #[] (← g.getType) then return ← g.assign p
    let w := (← get).waiting.map (·.2)
    let mut later : NameSet := {}
    for t in w do for h in ← heads 200 t do later := later.insert h
    let mut stuck := #[]
    for a in (w.map (·.bindingDomain!)).push (← norm (← g.getType)) do
      for x in ← lacks 50 a do unless stuck.contains x do stuck := stuck.push x
    let (b, a) := stuck.partition fun x => later.contains x.getForallBody.getAppFn.constName
    throwError "chain: nothing gives {a}\nalso waiting: {b}"
  run.run' {}

elab "every% " c:ident : term => do
  let c ← getConstInfo (← realizeGlobalConstNoOverload c)
  let mut e := Expr.const c.name (c.levelParams.map fun _ => .zero)
  if c.type.isForall && c.type.bindingDomain!.isConstOf `ArtinGalois.Fam.CanP then
    if let some l ← loci then e := .app e l
  forallTelescope (← inferType e) fun xs _ => mkForallFVars xs (mkAppN e xs)

end ArtinSoluble.Chain
