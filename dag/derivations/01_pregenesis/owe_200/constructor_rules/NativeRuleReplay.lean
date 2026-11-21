import LicensedExamples
import ListExtension

namespace Owe200.ConstructorRules.Examples
open Lean Lean4Lean Owe200.CorrectedHost Owe200.TargetEnvironment Owe200.CoreModel.Source
open Owe200.DeclarationBridge Owe200.ForkSets

universe u v
inductive Thicket (A B : Type u) : Type u where
  | leaf (a : A) (b : B)
  | grove (trees : List (Thicket A B))

/-- The second trailing argument has a type indexed by the first. -/
noncomputable def appliedList (A : Type u) (P : A → Sort v) (z : A) (t : List A) (x : A) (h : P x) : P x :=
  @List.rec A (fun _ => (a : A) → P a → P a) (fun _ y => y) (fun _ _ ih => ih) (List.cons z t) x h

set_option maxRecDepth 32768 in
/-- The previously realized basis with logic, both object axioms and lists
    has no header for the auxiliary recursor produced by this permitted declaration. -/
theorem missing_auxiliary {U Γ ls T} (wf : OnCtx Γ (Lists.combined.IsType U)) :
    ¬ Lists.combined.HasType U Γ (.const ``Thicket.rec_1 ls) T := by
  have fresh : Lists.Fresh Quotients.logical := ⟨rfl,rfl,rfl,rfl⟩
  have ord : Lists.combined.Ordered := CoreModel.Environments.ordered Quotients.logical_ordered Lists.library_ordered (by
    intro n a b ha hb
    rw [Lists.fresh_absent fresh ⟨b,hb⟩] at ha
    contradiction)
  intro typed
  obtain ⟨ci,found⟩ := CoreModel.supported_typed ord wf typed
  have absent : Lists.combined.constants ``Thicket.rec_1 = none := rfl
  rw [absent] at found
  cases found

#print axioms missing_auxiliary

private structure Sample where
  redex : Expr
  type : Expr
  closedRedex : Expr
  closedType : Expr
  ctx : LocalContext
  bindings : List Binding

private def Sample.locals (s : Sample) : Locals :=
  s.bindings.reverse.zipIdx.map fun (b,i) => (b.id, .bvar i)

/-- Open the table RHS only to obtain its parameter and field variables. Infer
    the constructor indices from its checked result type. The caller supplies
    native constructor parameters, which can differ for auxiliary recursors. -/
private def sample (env : Environment) (info : RecursorVal) (r : RecursorRule)
    (ctorParams : List Expr → List Expr) (ctorLevels : List Level) : Option Sample :=
  visit (info.getFirstIndexIdx+r.nfields) r.rhs [] {} [] where
  visit : Nat → Expr → List Expr → LocalContext → List Binding → Option Sample
    | n+1, .lam name A body bi, xs, ctx, bs => do
      let id : FVarId := ⟨Name.num `arg n⟩
      let x := mkFVar id
      let s ← visit n (body.instantiate1 x) (xs ++ [x]) (ctx.mkLocalDecl id name A bi) (bs ++ [⟨id,A,none⟩])
      return {s with closedRedex := .lam name A (s.closedRedex.abstract #[x]) bi,
                     closedType := .forallE name A (s.closedType.abstract #[x]) bi}
    | 0, _, xs, ctx, bs => do
      let prefixArgs := xs.take info.getFirstIndexIdx
      let fields := xs.drop info.getFirstIndexIdx
      let ctor := Native.apps (.const r.ctor ctorLevels) (ctorParams prefixArgs ++ fields)
      let ty ← (Kernel.check env ctx ctor).toOption
      let ty ← (Kernel.whnf env ctx ty).toOption
      let .const ind _ := ty.getAppFn | none
      let some (.inductInfo iv) := env.toKernelEnv.find? ind | none
      guard (info.getMajorInduct == ind && info.numIndices == iv.numIndices &&
        ty.getAppArgs.size == iv.numParams + iv.numIndices)
      let indices := ty.getAppArgs.toList.drop iv.numParams
      let call := Native.apps (.const info.name (info.levelParams.map .param)) (prefixArgs ++ indices ++ [ctor])
      let T ← (Kernel.check env ctx call).toOption
      return ⟨call,T,call,T,ctx,bs⟩
    | _, _, _, _, _ => none

private def openDefinition (n : Nat) (l type : Expr) : Option Sample := visit n l type {} [] where
  visit : Nat → Expr → Expr → LocalContext → List Binding → Option Sample
    | 0, redex, T, ctx, bs => some ⟨redex,T,l,type,ctx,bs⟩
    | k+1, .lam nm A b bi, .forallE _ B T _, ctx, bs => do
      guard (A == B)
      let id : FVarId := ⟨Name.num `argument k⟩
      let x := mkFVar id
      visit k (b.instantiate1 x) (T.instantiate1 x) (ctx.mkLocalDecl id nm A bi) (bs ++ [⟨id,A,none⟩])
    | _, _, _, _, _ => none

/-- Compare the table reader with the pinned executable and ask the corrected
    kernel for open typed equality to the exact raw output before beta reduction. -/
private def exercise (k : Kernel.Environment) (ps : List Name) (s : Sample) : Option Native.Selection := do
  let env := Environment.ofKernelEnv k
  let whnf t := ((Kernel.whnf env s.ctx t).toOption).getD t
  let infer t := ((Kernel.check env s.ctx t).toOption).getD t
  let cmp a b := ((Kernel.isDefEq env s.ctx a b).toOption).getD false
  let p ← Native.dispatch k s.redex whnf infer cmp
  let result ← Lean4Lean.inductiveReduceRec (m := Id) k s.redex whnf infer cmp
  guard (result == p.raw)
  guard (observes env ps s.bindings s.redex result s.type)
  let l ← (Kernel.whnf env s.ctx s.redex).toOption
  let r ← (Kernel.whnf env s.ctx result).toOption
  guard (l == r)
  return p

run_cmd do
  let seed := (← mkEmptyEnvironment 0).toKernelEnv
  unless seed.header.trustLevel == 0 && seed.constants.toList.isEmpty && !seed.quotInit do
    throwError "Expected an empty trust-zero environment"
  let some k := replay seed [sourceDecl% List, sourceDecl% IndexedW.Tree, sourceDecl% Thicket] |
    throwError "The corrected kernel did not generate the three inductive declarations"
  let env := Environment.ofKernelEnv k
  let fromFront (n : Nat) := fun (xs : List Expr) => xs.take n
  let mut rows := 0
  let mut registered := 0
  let mut nestedCons := 0
  for (_,c) in k.constants.toList do
    let .recInfo info := c | continue
    for rule in info.rules do
      let some (.ctorInfo ctor) := k.find? rule.ctor | throwError "Missing table constructor {rule.ctor}"
      let aux := info.numParams != ctor.numParams
      let us := ctor.levelParams.map Level.param
      let nativeParams := if aux then
          fun xs => [Native.apps (.const ``Thicket us) (xs.take 2)]
        else fromFront ctor.numParams
      let some s := sample env info rule nativeParams us | throwError "Cannot construct {info.name} on {rule.ctor}"
      let some p := exercise k info.levelParams s | throwError "Table replay failed for {info.name} on {rule.ctor}"
      unless p.rule.ctor == rule.ctor && p.fields.length == rule.nfields && p.extra.isEmpty do
        throwError "Incorrect selected operands for {info.name} on {rule.ctor}"
      let some schema := readSchema info rule info.levelParams s.closedRedex s.closedType |
        throwError "Cannot read the generic equation for {info.name} on {rule.ctor}"
      rows := rows+1
      if info.name == ``List.rec || info.name == ``IndexedW.Tree.rec then
        let (wanted,pass) := if rule.ctor == ``List.nil then
            (nilSchema,identityStep Lists.library Lists.library_ordered nilSchema nil_license)
          else if rule.ctor == ``List.cons then
            (consSchema,identityStep Lists.library Lists.library_ordered consSchema cons_license)
          else (treeSchema,identityStep IndexedRule.treeEnv IndexedRule.environment_ordered treeSchema tree_license)
        unless schema.uvars = wanted.uvars ∧ schema.context = wanted.context ∧ schema.redex = wanted.redex ∧
            schema.branch = wanted.branch ∧ schema.result = wanted.result do
          throwError "The computed generic equation differs for {rule.ctor}"
        unless pass k info.levelParams s.locals s.redex s.type s.ctx do
          throwError "The typed certificate did not read the actual selected native rule for {rule.ctor}"
        registered := registered+1
      if aux then
        unless info.numParams == 2 && ctor.numParams == 1 && info.numMotives == 2 do
          throwError "Unexpected nested auxiliary recursor shape"
        if rule.nfields > 0 then
          unless p.fields != p.ctorArgs.toList.drop info.numParams do
            throwError "The unequal parameter counts did not distinguish field extraction"
          nestedCons := nestedCons+1
      logInfo m!"{info.name} / {rule.ctor}: {info.numParams} recursor parameters, {ctor.numParams} constructor parameters, {info.numMotives} motives, {info.numMinors} minors, {info.numIndices} indices, {rule.nfields} fields"
  unless rows == 7 && registered == 3 && nestedCons == 1 do
    throwError "Missing constructor, registered equation or nested field-suffix case"
  let d ← getConstInfoDefn ``appliedList
  let some s := openDefinition 6 d.value d.type | throwError "Cannot open the overapplied list"
  let some p := exercise k d.levelParams s | throwError "Overapplied native list did not compute"
  unless p.extra.length == 2 && p.rule.ctor == ``List.cons do throwError "Lost the dependent arguments after the major"
  unless (k.constants.toList.all fun (_,c) => !c.isAxiom) do throwError "Unexpected object axiom"
  logInfo "Three generated equations matched their typed reference entries. The open List.cons specialization retained both dependent arguments after the major. The source kernel had zero object axioms."

end Owe200.ConstructorRules.Examples
