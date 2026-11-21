import PrimitiveRules

namespace Owe200.ForkSets.Primitives

open Lean Lean4Lean Owe200.DeclarationBridge

def unlam : Nat → VExpr → VExpr
  | n+1, .lam _ b => unlam n b
  | _, t => t

def domains (n : Nat) (d : VDefEq) := (OpenTerm.telescope n [] d.type).1
def resultType (n : Nat) (d : VDefEq) := (OpenTerm.telescope n [] d.type).2

theorem telescope_formed {E : VEnv} (ord : E.Ordered) {U Γ T} (wf : OnCtx Γ (E.IsType U))
    (formed : E.IsType U Γ T) (n : Nat) :
    OnCtx (OpenTerm.telescope n Γ T).1 (E.IsType U) ∧ E.IsType U (OpenTerm.telescope n Γ T).1 (OpenTerm.telescope n Γ T).2 := by
  induction n generalizing Γ T with
  | zero => exact ⟨wf, formed⟩
  | succ n ih =>
    cases T with
    | forallE A B =>
      obtain ⟨dom, cod⟩ := formed.forallE_inv ord
      exact ih ⟨wf, dom⟩ cod
    | _ => exact ⟨wf, formed⟩

/-- Apply the closed equation to the newest variable, then use typed β
    on both endpoints. Repeat in telescope order. -/
theorem under_lambdas {E : VEnv} {U : Nat} (ord : E.Ordered) (Δ : List VExpr) {l r T : VExpr}
    (wf : OnCtx Δ (E.IsType U)) (hl : E.HasType U Δ l T) (hr : E.HasType U Δ r T)
    (eqn : E.IsDefEq U [] (Δ.foldl (fun t A => .lam A t) l) (Δ.foldl (fun t A => .lam A t) r)
      (Δ.foldl (fun t A => .forallE A t) T)) : E.IsDefEq U Δ l r T := by
  induction Δ generalizing l r T with
  | nil => exact eqn
  | cons A Γ ih =>
    obtain ⟨_, hA⟩ := wf.2
    have f := ih wf.1 (.lamDF hA hl) (.lamDF hA hr) eqn
    have var : E.HasType U (A :: Γ) (.bvar 0) A.lift := .bvar .zero
    have left := VEnv.IsDefEq.beta (hl.weakN ord (.succ (.one (A := A)))) var
    have right := VEnv.IsDefEq.beta (hr.weakN ord (.succ (.one (A := A)))) var
    have ap := VEnv.IsDefEq.appDF (f.weak (B := A) ord) var
    simpa only [VExpr.inst_liftN_bvar] using left.symm.trans (ap.trans right)

def OpenJudgment (E : VEnv) (n : Nat) (d : VDefEq) :=
  E.IsDefEq d.uvars (domains n d) (unlam n d.lhs) (unlam n d.rhs) (resultType n d)

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

theorem eq_iota : OpenJudgment rulesEnv 4 eqRule := by
  have mem : rulesEnv.defeqs eqRule := Or.inr (Or.inl rfl)
  have wf := (telescope_formed rules_ordered (Γ := []) trivial
    ((rules_ordered.defEqWF mem).1.isType rules_ordered trivial) 4).1
  apply under_lambdas rules_ordered _ wf (inferred_hasType rfl) (inferred_hasType rfl)
  exact .extra (df := eqRule) (ls := [.param 0,.param 1]) mem (by decide) rfl

theorem iff_iota : OpenJudgment rulesEnv 6 iffRule := by
  have mem : rulesEnv.defeqs iffRule := Or.inl rfl
  have wf := (telescope_formed rules_ordered (Γ := []) trivial
    ((rules_ordered.defEqWF mem).1.isType rules_ordered trivial) 6).1
  apply under_lambdas rules_ordered _ wf (inferred_hasType rfl) (inferred_hasType rfl)
  exact .extra (df := iffRule) (ls := [.param 0]) mem (by decide) rfl

/-- Instantiate the open rule's universe levels and substitute any pair
    of typed, definitionally equal argument spines in an ordered extension. -/
theorem OpenJudgment.substitute {E F : VEnv} {n d} (openEq : OpenJudgment E n d)
    (ord : F.Ordered) (inc : E ≤ F) {U Γ σ τ} (ls : List VLevel) (levels : ∀ l ∈ ls, l.WF U)
    (wf : OnCtx Γ (F.IsType U)) (args : VEnv.Ctx.SubstEq F U Γ σ τ ((domains n d).map (VExpr.instL ls))) :
    F.IsDefEq U Γ (((unlam n d.lhs).instL ls).subst σ) (((unlam n d.rhs).instL ls).subst τ)
      (((resultType n d).instL ls).subst σ) :=
  ((openEq.instL levels).mono inc).substDF ord args.wf wf args

#print axioms eq_iota
#print axioms iff_iota
#print axioms OpenJudgment.substitute

end Owe200.ForkSets.Primitives
