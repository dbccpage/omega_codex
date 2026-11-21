import EnvironmentSemantics

namespace Owe200.ConstructorRules
open Lean4Lean Owe200.DeclarationBridge
open VEnv

/-- A constructor equation uses the generated closed branch function. The
    telescope lists its variables in reference-context order, newest first. -/
structure Schema where
  uvars : Nat
  context : List VExpr
  redex : VExpr
  branch : VExpr
  result : VExpr

def Schema.equation (s : Schema) : VDefEq :=
  ⟨s.uvars,s.context.foldl (fun b A => .lam A b) s.redex,s.branch,
    s.context.foldl (fun b A => .forallE A b) s.result⟩

def atVars (f : VExpr) : Nat → VExpr
  | 0 => f
  | n+1 => .app (atVars f n).lift (.bvar 0)

def arguments (σ : VExpr.Subst) : Nat → List VExpr
  | 0 => []
  | n+1 => arguments σ.tail n ++ [σ 0]

def vApps (f : VExpr) (xs : List VExpr) := xs.foldl .app f

theorem vars_substitution {f : VExpr} (closed : f.Closed) (ls : List VLevel) (n : Nat) (σ : VExpr.Subst) :
    ((atVars f n).instL ls).subst σ = vApps (f.instL ls) (arguments σ n) := by
  induction n generalizing σ with
  | zero => exact closed.instL.subst_eq (fun _ h => nomatch h)
  | succ n ih =>
    simp only [atVars, VExpr.instL, VExpr.subst, VExpr.instL_liftN, VExpr.lift_subst, arguments,
      vApps,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact congrArg (fun t => VExpr.app t (σ 0)) (ih σ.tail)

private theorem open_left {E : VEnv} (ord : E.Ordered) {U} (Δ : List VExpr) {l r T : VExpr}
    (wf : OnCtx Δ (E.IsType U)) (typed : E.HasType U Δ l T)
    (eqn : E.IsDefEq U [] (Δ.foldl (fun b A => .lam A b) l) r (Δ.foldl (fun b A => .forallE A b) T)) :
    E.IsDefEq U Δ l (atVars r Δ.length) T := by
  induction Δ generalizing l T with
  | nil => exact eqn
  | cons A Γ ih =>
    obtain ⟨_,hA⟩ := wf.2
    have f := ih wf.1 (.lamDF hA typed) eqn
    have var : E.HasType U (A :: Γ) (.bvar 0) A.lift := .bvar .zero
    have beta := VEnv.IsDefEq.beta (typed.weakN ord (.succ (.one (A := A)))) var
    have ap := VEnv.IsDefEq.appDF (f.weak (B := A) ord) var
    simpa only [List.length_cons,atVars,VExpr.inst_liftN_bvar] using beta.symm.trans ap

/-- The equation is licensed once at the generic telescope. Its right side
    need not be normalized or even visibly lambda-shaped. -/
theorem instantiate {E F : VEnv} (s : Schema) (ord : E.Ordered) (target : F.Ordered) (extendsE : E ≤ F)
    (entry : E.defeqs s.equation) (sourceCtx : OnCtx s.context (E.IsType s.uvars))
    (left : E.HasType s.uvars s.context s.redex s.result)
    {U Γ σ τ} (ls : List VLevel) (scope : ∀ l ∈ ls, l.WF U) (wf : OnCtx Γ (F.IsType U))
    (inputs : VEnv.Ctx.SubstEq F U Γ σ τ (s.context.map (VExpr.instL ls))) :
    F.IsDefEq U Γ ((s.redex.instL ls).subst σ)
      (vApps (s.branch.instL ls) (arguments τ s.context.length)) ((s.result.instL ls).subst σ) := by
  have eqn := VEnv.IsDefEq.extra0 entry (ord.defEqWF entry)
  have openEq := open_left ord s.context sourceCtx left (r := s.branch) eqn
  have specialized := ((openEq.instL scope).mono extendsE).substDF target inputs.wf wf inputs
  have closed : s.branch.Closed := (ord.closed.2 entry).2.1
  rw [vars_substitution closed] at specialized
  exact specialized

/-- Extra arguments may be dependent and the exposed function type may
    require conversion before the next application. -/
inductive Spine (E : VEnv) (U : Nat) (Γ : List VExpr) : VExpr → List VExpr → List VExpr → VExpr → Prop
  | nil : Spine E U Γ T [] [] T
  | cons : E.IsDefEq U Γ a b A → Spine E U Γ (B.inst a) xs ys T →
      Spine E U Γ (.forallE A B) (a::xs) (b::ys) T
  | convert : E.IsDefEq U Γ S S' (.sort v) → Spine E U Γ S' xs ys T → Spine E U Γ S xs ys T

theorem Spine.apply {E U Γ S xs ys T f g} (sp : Spine E U Γ S xs ys T) (eqn : E.IsDefEq U Γ f g S) :
    E.IsDefEq U Γ (vApps f xs) (vApps g ys) T := by
  induction sp generalizing f g with
  | nil => exact eqn
  | cons arg _ ih => exact ih (eqn.appDF arg)
  | convert type _ ih => exact ih (.defeqDF type eqn)

#print axioms vars_substitution
#print axioms instantiate
#print axioms Spine.apply

end Owe200.ConstructorRules
