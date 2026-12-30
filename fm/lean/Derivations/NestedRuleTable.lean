import NativeRuleReplay

namespace Owe200.NestedRules
open Lean Lean4Lean Owe200.ConstructorRules Owe200.ConstructorRules.Examples
open Owe200.DeclarationBridge Owe200.ForkSets Owe200.ForkSets.Primitives
open Owe200.CorrectedHost Owe200.CoreModel.Source

inductive Row where
  | leaf | grove | nil | cons
  deriving Repr, DecidableEq

def Row.recursor : Row → Name
  | .leaf | .grove => ``Thicket.rec
  | .nil | .cons => ``Thicket.rec_1

def Row.ctor : Row → Name
  | .leaf => ``Thicket.leaf
  | .grove => ``Thicket.grove
  | .nil => ``List.nil
  | .cons => ``List.cons

def Row.fields : Row → Nat
  | .leaf | .cons => 2
  | .grove => 1
  | .nil => 0

/-- The two recursors share parameters, motives and minor premises. A forest
    constructor instead takes a single parameter, the type of its trees. -/
private def endpoints (row : Row) (vs : List Level) (data : Level)
    (xs : List Expr) : Option (Expr × Expr) := do
  let A :: B :: _M :: _N :: leaf :: grove :: nil :: cons :: fields := xs | none
  let type := Native.apps (.const ``Thicket [data]) [A,B]
  let args := xs.take 8
  let call := fun (n : Name) (x : Expr) => Native.apps (.const n vs) (args ++ [x])
  let ctorArgs := match row with
    | .leaf | .grove => [A,B]
    | .nil | .cons => [type]
  let major := Native.apps (.const row.ctor [data]) (ctorArgs ++ fields)
  let rhs ← match row, fields with
    | .leaf, [a,b] => some (Native.apps leaf [a,b])
    | .grove, [ts] => some (Native.apps grove [ts,call ``Thicket.rec_1 ts])
    | .nil, [] => some nil
    | .cons, [h,t] => some (Native.apps cons [h,t,call ``Thicket.rec h,call ``Thicket.rec_1 t])
    | _, _ => none
  return (call row.recursor major,rhs)

structure NativeRow where
  schema : Schema
  params : List Name
  redex : Expr
  type : Expr
  locals : Locals
  context : LocalContext

private structure OpenCase where
  closedRedex : Expr
  closedType : Expr
  redex : Expr
  type : Expr
  locals : Locals
  context : LocalContext

/-- Open the actual branch telescope. Build the constructor call and its
    expected recursive result independently from those bound variables. -/
def readRow (k : Kernel.Environment) (row : Row) : Option NativeRow := do
  let some (.recInfo info) := k.find? row.recursor | none
  let rule ← info.rules.find? (·.ctor == row.ctor)
  let [_,data] := info.levelParams.map Level.param | none
  guard (!info.k && !info.isUnsafe && info.numParams == 2 && info.numMotives == 2 &&
    info.numMinors == 4 && info.numIndices == 0 && row.fields == rule.nfields)
  let n := 8 + row.fields
  let env := Environment.ofKernelEnv k
  let rec visit (depth : Nat) (rhs : Expr) (xs : List Expr) (ctx : LocalContext) (bs : List Binding) :
      Option OpenCase := do
    match depth with
    | depth+1 =>
      let .lam nm A body bi := rhs | none
      let id : FVarId := ⟨Name.num `nested depth⟩
      let x := mkFVar id
      let opened ← visit depth (body.instantiate1 x) (xs ++ [x]) (ctx.mkLocalDecl id nm A bi) (bs ++ [⟨id,A,none⟩])
      return {opened with
        closedRedex := .lam nm A (opened.closedRedex.abstract #[x]) bi
        closedType := .forallE nm A (opened.closedType.abstract #[x]) bi}
    | 0 =>
      let (left,expected) ← endpoints row (info.levelParams.map Level.param) data xs
      let T ← (Kernel.check env ctx left).toOption
      guard (rhs == expected && observes env info.levelParams bs left expected T)
      guard ((Kernel.whnf env ctx left).toOption == some expected)
      let ls := bs.reverse.zipIdx.map fun (b,i) => (b.id,.bvar i)
      return ⟨left,T,left,T,ls,ctx⟩
  let opened ← visit n rule.rhs [] {} []
  let s ← readSchema info rule info.levelParams opened.closedRedex opened.closedType
  return ⟨s,info.levelParams,opened.redex,opened.type,opened.locals,opened.context⟩

deriving instance ToExpr for Schema

elab "nestedSchema%" n:ident : term => do
  let row ← match n.getId with
    | `leaf => pure Row.leaf
    | `grove => pure Row.grove
    | `nil => pure Row.nil
    | `cons => pure Row.cons
    | _ => throwErrorAt n "Unknown nested constructor"
  let some nativeRow := readRow (← getEnv).toKernelEnv row | throwError "Cannot read the generated {repr row} equation"
  return toExpr nativeRow.schema

def schema : Row → Schema
  | .leaf => nestedSchema% leaf
  | .grove => nestedSchema% grove
  | .nil => nestedSchema% nil
  | .cons => nestedSchema% cons

def headers : List VConstVal := [
  primitiveHeader% Thicket,primitiveHeader% Thicket.leaf,primitiveHeader% Thicket.grove,
  primitiveHeader% Thicket.rec,primitiveHeader% Thicket.rec_1]

/-- Each header must have a sort in the preceding environment and a fresh name. -/
theorem orderedHeaders {E F : VEnv} (ord : E.Ordered) (hs : List VConstVal)
    (accepted : hs.foldlM addHeader E = some F) : F.Ordered := by
  induction hs generalizing E with
  | nil => cases Option.some.inj accepted; exact ord
  | cons h hs ih =>
    cases add : addHeader E h with
    | none => simp [List.foldlM,add] at accepted
    | some G => exact ih (addHeader_ordered ord add) (by simpa [List.foldlM,add] using accepted)

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem prior_ordered : Lists.combined.Ordered := by
  have fresh : Lists.Fresh Quotients.logical := ⟨rfl,rfl,rfl,rfl⟩
  apply CoreModel.Environments.ordered Quotients.logical_ordered Lists.library_ordered
  intro n a b ha hb
  rw [Lists.fresh_absent fresh ⟨b,hb⟩] at ha
  contradiction

def signature : VEnv := (headers.foldlM addHeader Lists.combined).getD .empty

theorem signature_ordered : signature.Ordered := orderedHeaders prior_ordered headers rfl

/-- Check both equation endpoints before any nested computation is registered. -/
theorem before_rules (r : Row) : (schema r).equation.WF signature := by
  cases r <;> exact ⟨inferred_hasType rfl,inferred_hasType rfl⟩

def rows : List Row := [.leaf,.grove,.nil,.cons]
def library := rows.foldl (fun E r => E.addDefEq (schema r).equation) signature

private theorem install_rules (rs : List Row) {E : VEnv} (base : signature ≤ E) (ord : E.Ordered) :
    (rs.foldl (fun F r => F.addDefEq (schema r).equation) E).Ordered ∧
    E ≤ rs.foldl (fun F r => F.addDefEq (schema r).equation) E ∧
    ∀ r ∈ rs, (rs.foldl (fun F s => F.addDefEq (schema s).equation) E).defeqs (schema r).equation := by
  induction rs generalizing E with
  | nil => exact ⟨ord,.rfl,by simp⟩
  | cons r rs ih =>
    have typed := before_rules r
    have step : E ≤ E.addDefEq (schema r).equation := VEnv.addDefEq_le
    obtain ⟨formed,incl,mem⟩ := ih (base.trans step) (.defeq ord ⟨typed.1.mono base,typed.2.mono base⟩)
    refine ⟨formed,step.trans incl,?_⟩
    intro s present
    rcases List.mem_cons.mp present with eq | tail
    · subst s; exact incl.defeqs (Or.inl rfl)
    · exact mem _ tail

theorem library_ordered : library.Ordered := (install_rules rows .rfl signature_ordered).1

theorem license (r : Row) : License library (schema r) := by
  have present : r ∈ rows := by cases r <;> decide
  have entry := (install_rules rows .rfl signature_ordered).2.2 r present
  refine ⟨entry,?_,?_⟩
  · have tel := (telescope_formed library_ordered (Γ := []) trivial
      ((library_ordered.defEqWF entry).1.isType library_ordered trivial) (8 + r.fields)).1
    cases r <;> exact tel
  · cases r <;> exact inferred_hasType rfl

/-- The previously missing auxiliary header is usable at any two scoped
    levels, including when the motive is proof-valued. -/
theorem auxiliary_typed {U Γ ls} (scope : ∀ l ∈ ls, l.WF U) (arity : ls.length = 2) :
    library.HasType U Γ (.const ``Thicket.rec_1 ls) ((primitiveHeader% Thicket.rec_1).type.instL ls) :=
  VEnv.HasType.const (ci := (primitiveHeader% Thicket.rec_1).toVConstant) rfl scope arity

/-- A single derivation schema instantiates each of the four native rows in
    every ordered extension, with definitionally equal dependent arguments. -/
theorem substituted (r : Row) {E : VEnv} (ord : E.Ordered) (incl : library ≤ E)
    {U Γ σ τ} (ls : List VLevel) (scope : ∀ l ∈ ls, l.WF U) (wf : OnCtx Γ (E.IsType U))
    (inputs : VEnv.Ctx.SubstEq E U Γ σ τ ((schema r).context.map (VExpr.instL ls))) :
    E.IsDefEq U Γ (((schema r).redex.instL ls).subst σ)
      (vApps ((schema r).branch.instL ls) (arguments τ (schema r).context.length))
      (((schema r).result.instL ls).subst σ) := by
  have h := license r
  exact instantiate _ library_ordered ord incl h.entry h.context h.left ls scope wf inputs

#print axioms auxiliary_typed
#print axioms substituted

#print axioms signature_ordered
#print axioms before_rules
#print axioms library_ordered
#print axioms license

end Owe200.NestedRules
