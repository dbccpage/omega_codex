import OpenPrimitiveRules

namespace Owe200.ForkSets.Primitives

open Lean Lean4Lean Owe200.DeclarationBridge
universe u v

noncomputable def kRedex (A : Sort u) (a : A) (m : (b : A) → a = b → Sort v) (d : m a (Eq.refl a))
    (h : a = a) : m a h := @Eq.rec A a m d a h
def kBranch (A : Sort u) (a : A) (m : (b : A) → a = b → Sort v) (d : m a (Eq.refl a)) (h : a = a) : m a h := d

def kRule : VDefEq := primitiveRule% kRedex kBranch [v,u]

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

/-- K conversion at a neutral proof is derivable from constructor β and
    proof irrelevance. The dependent return type retains the supplied proof. -/
theorem eq_k : OpenJudgment rulesEnv 5 kRule := by
  let Δ := domains 5 kRule
  let A := VExpr.bvar 4
  let a := VExpr.bvar 3
  let m := VExpr.bvar 2
  let d := VExpr.bvar 1
  let h := VExpr.bvar 0
  let I := VExpr.app (.app (.app (.const ``Eq [.param 1]) A) a) a
  let refl := VExpr.app (.app (.const ``Eq.refl [.param 1]) A) a
  let ma := m.app a
  let recursor := [A,a,m,d,a].foldl VExpr.app (.const ``Eq.rec [.param 0,.param 1])
  have prop : rulesEnv.HasType 2 Δ I (.sort .zero) := inferred_hasType rfl
  have same : rulesEnv.IsDefEq 2 Δ h refl I := .proofIrrel prop (inferred_hasType rfl) (inferred_hasType rfl)
  have recHead : rulesEnv.HasType 2 Δ recursor (.forallE I (.app ma.lift (.bvar 0))) := inferred_hasType rfl
  have major : rulesEnv.IsDefEq 2 Δ (.app recursor h) (.app recursor refl) (.app ma h) := .appDF recHead same
  have motive : rulesEnv.HasType 2 Δ ma (.forallE I (.sort (.param 0))) := inferred_hasType rfl
  have align : rulesEnv.IsDefEq 2 Δ (.app ma refl) (.app ma h) (.sort (.param 0)) := .appDF motive same.symm
  have constructor : rulesEnv.IsDefEq 2 Δ (.app recursor refl) d (.app ma refl) :=
    eq_iota.weak (B := Δ.head!) rules_ordered
  exact major.trans (.defeqDF align constructor)

#print axioms eq_k

end Owe200.ForkSets.Primitives
