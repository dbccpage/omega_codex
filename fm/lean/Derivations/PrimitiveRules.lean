import ForkIffElimination

namespace Owe200.ForkSets.Primitives

open Lean Lean4Lean Owe200.DeclarationBridge

universe u v
noncomputable def eqRedex (A : Sort u) (a : A) (m : (b : A) → a = b → Sort v) (d : m a (Eq.refl a)) :
    m a (Eq.refl a) := @Eq.rec A a m d a (Eq.refl a)
def eqBranch (A : Sort u) (a : A) (m : (b : A) → a = b → Sort v) (d : m a (Eq.refl a)) : m a (Eq.refl a) := d

noncomputable def iffRedex (p q : Prop) (m : (p ↔ q) → Sort v) (d : ∀ (f : p → q) (g : q → p), m ⟨f,g⟩)
    (f : p → q) (g : q → p) : m ⟨f,g⟩ := @Iff.rec p q m d ⟨f,g⟩
def iffBranch (p q : Prop) (m : (p ↔ q) → Sort v) (d : ∀ (f : p → q) (g : q → p), m ⟨f,g⟩)
    (f : p → q) (g : q → p) : m ⟨f,g⟩ := d f g

elab "primitiveRule%" l:ident r:ident "[" us:ident,* "]" : term => do
  let x ← getConstInfoDefn (← Elab.realizeGlobalConstNoOverloadWithInfo l)
  let y ← getConstInfoDefn (← Elab.realizeGlobalConstNoOverloadWithInfo r)
  let ps := us.getElems.toList.map (·.getId)
  unless x.levelParams == y.levelParams && x.type == y.type && ps.Nodup &&
      ps.length == x.levelParams.length && x.levelParams.all ps.contains do
    throwError "The universe lists or endpoint types differ"
  let some lhs := lower ps x.value | throwError "Cannot translate the redex"
  let some rhs := lower ps y.value | throwError "Cannot translate the branch"
  let some T := lower ps x.type | throwError "Cannot translate the result type"
  return toExpr (⟨ps.length, lhs, rhs, T⟩ : VDefEq)

def eqRule : VDefEq := primitiveRule% eqRedex eqBranch [v,u]
def iffRule : VDefEq := primitiveRule% iffRedex iffBranch [v]

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

theorem eq_rule_typed : eqRule.WF iffRecEnv := ⟨inferred_hasType rfl, inferred_hasType rfl⟩
theorem iff_rule_typed : iffRule.WF iffRecEnv := ⟨inferred_hasType rfl, inferred_hasType rfl⟩

def rulesEnv := (iffRecEnv.addDefEq eqRule).addDefEq iffRule

theorem rules_ordered : rulesEnv.Ordered := .defeq (.defeq recs_ordered eq_rule_typed)
  ⟨iff_rule_typed.1.mono VEnv.addDefEq_le, iff_rule_typed.2.mono VEnv.addDefEq_le⟩

#print axioms eq_rule_typed
#print axioms iff_rule_typed
#print axioms rules_ordered

end Owe200.ForkSets.Primitives
