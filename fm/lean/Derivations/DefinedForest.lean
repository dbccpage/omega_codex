import NestedRuleTable
import ForkDeclarations

namespace Owe200.NestedRules.DefinedForest
open Lean Lean4Lean Owe200.ConstructorRules Owe200.ConstructorRules.Examples Owe200.DeclarationBridge
open Owe200.ForkSets Owe200.ForkSets.Primitives Owe200.CoreModel

universe u v
/-- The auxiliary is a fold on the ordinary list once the tree result at the
    head is available. Its implementation only mentions the main recursor. -/
noncomputable def listFold (A B : Type u) (M : Thicket A B → Sort v) (N : List (Thicket A B) → Sort v)
    (leaf : ∀ a b, M (.leaf a b)) (grove : ∀ ts, N ts → M (.grove ts)) (nil : N [])
    (cons : ∀ h t, M h → N t → N (h::t)) (ts : List (Thicket A B)) : N ts :=
  @List.rec (Thicket A B) N nil (fun h t ih => cons h t (@Thicket.rec A B M N leaf grove nil cons h) ih) ts

/-- Pointwise comparison holds on every forest, including a variable forest.
    Induction is needed precisely when the native major is neutral. -/
theorem pointwise (A B : Type u) (M : Thicket A B → Sort v) (N : List (Thicket A B) → Sort v)
    (leaf : ∀ a b, M (.leaf a b)) (grove : ∀ ts, N ts → M (.grove ts)) (nil : N [])
    (cons : ∀ h t, M h → N t → N (h::t)) (ts : List (Thicket A B)) :
    @Thicket.rec_1 A B M N leaf grove nil cons ts = listFold A B M N leaf grove nil cons ts := by
  induction ts with
  | nil => rfl
  | cons h t ih => exact congrArg (cons h t (@Thicket.rec A B M N leaf grove nil cons h)) ih

elab "forestBody%" : term => do
  let native ← getConstInfo ``Thicket.rec_1
  let fold ← getConstInfoDefn ``listFold
  let ps := [`v,`u]
  let some T := lower native.levelParams native.type | throwError "Cannot translate the native auxiliary type"
  unless fold.levelParams.length == 2 && fold.levelParams.all ps.contains && lower ps fold.type == some T do
    throwError "The list fold differs from the native auxiliary type in recursor universe order"
  let some b := lower ps fold.value | throwError "Cannot translate the list fold body"
  return toExpr b

/-- The four preceding headers include the main tree recursor. They carry no
    new computation equations. The auxiliary name is still fresh here. -/
def prior := ((headers.take 4).foldlM addHeader Lists.combined).getD .empty
def auxiliary : Entry := ⟨.definition, ⟨primitiveHeader% Thicket.rec_1,forestBody%⟩⟩
def defined := (install prior auxiliary).getD .empty

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem prior_formed : prior.Ordered := orderedHeaders prior_ordered (headers.take 4) rfl
theorem checked : Checked prior auxiliary := ⟨inferred_hasType rfl,nofun⟩
theorem added : install prior auxiliary = some defined := rfl
theorem ordered : defined.Ordered := install_ordered prior_formed checked added

private theorem retains_headers (hs : List VConstVal) {E F : VEnv} (accepted : hs.foldlM addHeader E = some F) : E ≤ F := by
  induction hs generalizing E with
  | nil => cases Option.some.inj accepted; exact .rfl
  | cons h hs ih =>
    cases add : addHeader E h with
    | none => simp [List.foldlM,add] at accepted
    | some G =>
      exact (VEnv.addConst_le (header_facts add).2).trans (ih (by simpa [List.foldlM,add] using accepted))

theorem lists_included : Lists.library ≤ defined :=
  (Environments.right_le Quotients.logical Lists.library).trans
    ((retains_headers (headers.take 4) (E := Lists.combined) (F := prior) rfl).trans (install_extends added))

/-- The only computation added to the old list and logic equations is the
    unfolding of the auxiliary definition. -/
theorem equation_inventory (d : VDefEq) :
    defined.defeqs d ↔ d = auxiliary.val.toDefEq ∨ Lists.combined.defeqs d := Iff.rfl

/-- Interpretation of the new name only requires a realization of the four
    preceding headers. No auxiliary computation is a premise. -/
theorem realization {V : Type u} [ConLeche.SetTheory V] {C : Symbols (Value V)} (h : Satisfies operations C prior) :
    Satisfies operations (addSymbol operations C auxiliary) defined ∧ Agrees prior C (addSymbol operations C auxiliary) :=
  ForkSets.installed_meaning prior_formed h checked added

#print axioms pointwise
#print axioms equation_inventory
#print axioms checked
#print axioms ordered
#print axioms realization

end Owe200.NestedRules.DefinedForest
