import ForestEquations
import NestedFork

namespace Owe200.NestedRules
open Lean Lean4Lean Owe200.ConstructorRules Owe200.ConstructorRules.Examples Owe200.DeclarationBridge
open Owe200.TargetEnvironment Owe200.CorrectedHost Owe200.ForkSets

/-- Compare the elaborated headers and stored rows with independently
    regenerated kernel declarations. The call reader certifies the actual
    unnormalized result selected by the pinned reference reduction. -/
private def checkTable (k : Kernel.Environment) : Bool := Id.run do
  let env := Environment.ofKernelEnv k
  for h in headers do
    let some ci := k.find? h.name | return false
    unless ci.levelParams.length == h.uvars && lower ci.levelParams ci.type == some h.type &&
        observes env ci.levelParams [] (.const h.name (ci.levelParams.map .param))
          (.const h.name (ci.levelParams.map .param)) ci.type do return false
  for r in rows do
    let some nativeRow := readRow k r | return false
    let s := schema r
    let t := nativeRow.schema
    unless s.uvars = t.uvars ∧ s.redex = t.redex ∧ s.branch = t.branch ∧ s.result = t.result ∧
      s.context = t.context do return false
    unless identityStep library library_ordered s (license r) k nativeRow.params nativeRow.locals
        nativeRow.redex nativeRow.type nativeRow.context do return false
  return true

run_cmd do
  let seed := (← mkEmptyEnvironment 0).toKernelEnv
  unless seed.constants.toList.isEmpty && !seed.quotInit && seed.header.trustLevel == 0 do
    throwError "Expected an empty trust-zero kernel"
  let treeDecl := sourceDecl% Thicket
  let some bare := replay seed [sourceDecl% List,treeDecl] | throwError "Bare nested declaration failed"
  unless bare.constants.toList.all (fun (_,c) => !c.isAxiom) && checkTable bare do
    throwError "The bare kernel and typed nested equations differ"
  logInfo "Empty-axiom kernel: five native headers and all four typed constructor equations matched"
  let some logic := replay seed (Logic.formers ++ [sourceDecl% Eq,sourceDecl% Iff,sourceDecl% propext]) |
    throwError "Logical basis failed"
  let some quotient := step logic .quotDecl | throwError "Quotient initialization failed"
  let some both := step quotient (sourceDecl% Quot.sound) | throwError "Quotient soundness failed"
  let some lists := replay both (Logic.definitions ++ [sourceDecl% List]) | throwError "List and logic declarations failed"
  unless (lists.find? ``Thicket.rec_1).isNone do throwError "Auxiliary name already present"
  let some k := step lists treeDecl | throwError "Nested declaration over the permitted environment failed"
  let axioms := k.constants.toList.filterMap fun (_,c) => if c.isAxiom then some c.name else none
  unless axioms.length == 2 && axioms.contains ``propext && axioms.contains ``Quot.sound && checkTable k do
    throwError "The permitted kernel and typed nested equations differ"
  logInfo "Permitted kernel: propext and Quot.sound, five native headers and all four typed constructor equations matched"

end Owe200.NestedRules
