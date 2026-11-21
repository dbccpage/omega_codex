import RuleMeaning
import ListEquations
import TreeConversion

namespace Owe200.ConstructorRules.Examples
open Lean Lean4Lean Owe200.DeclarationBridge Owe200.ForkSets Owe200.CoreModel.Source
open Owe200.ForkSets.Primitives

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

def fromEquation (n : Nat) (d : VDefEq) : Schema :=
  ⟨d.uvars,domains n d,unlam n d.lhs,d.rhs,resultType n d⟩

def nilSchema := fromEquation 4 Lists.nilRule
def consSchema := fromEquation 6 Lists.consRule
def treeSchema := fromEquation 9 IndexedRule.iota

theorem nil_license : License Lists.library nilSchema := by
  have mem : Lists.library.defeqs Lists.nilRule := Or.inr (Or.inl rfl)
  exact ⟨mem, (telescope_formed Lists.library_ordered (Γ := []) trivial
    ((Lists.library_ordered.defEqWF mem).1.isType Lists.library_ordered trivial) 4).1, inferred_hasType rfl⟩

theorem cons_license : License Lists.library consSchema := by
  have mem : Lists.library.defeqs Lists.consRule := Or.inl rfl
  exact ⟨mem, (telescope_formed Lists.library_ordered (Γ := []) trivial
    ((Lists.library_ordered.defEqWF mem).1.isType Lists.library_ordered trivial) 6).1, inferred_hasType rfl⟩

theorem tree_license : License IndexedRule.treeEnv treeSchema :=
  ⟨Or.inl rfl, IndexedRule.telescope_wellFormed, inferred_hasType rfl⟩

/-- An open call on fresh variables supplies the identity substitution;
    arbitrary typed substitutions use checkCall directly. -/
def identityStep (E : VEnv) (ord : E.Ordered) (s : Schema) (licensed : License E s)
    (k : Kernel.Environment) (ps : List Name) (locals : Locals) (redex type : Expr) (ctx : LocalContext) : Bool :=
  let ls := VLevel.params ps.length
  let wf := licensed.context.instL (U' := ps.length) (ls := ls) VLevel.params_wf
  let env := Environment.ofKernelEnv k
  let whnf t := ((Kernel.whnf env ctx t).toOption).getD t
  let typeof t := ((Kernel.check env ctx t).toOption).getD t
  let cmp a b := ((Kernel.isDefEq env ctx a b).toOption).getD false
  (checkedStep k redex type whnf typeof cmp fun p =>
    checkCall ord ord .rfl s licensed p ps locals _ wf redex type ls VLevel.params_wf
      .id .id (.id ord wf) [] _ .nil).isSome

#print axioms nil_license
#print axioms cons_license
#print axioms tree_license
#print axioms identityStep

end Owe200.ConstructorRules.Examples
