import PackedTranslation
import Lean4Lean.Theory.Typing.Strong

namespace Owe200.PackedTranslation

open Lean4Lean

private def abstractLams : List VExpr → VExpr → VExpr
  | [], e => e
  | A :: Γ, e => abstractLams Γ (.lam A e)

private def abstractPis : List VExpr → VExpr → VExpr
  | [], e => e
  | A :: Γ, e => abstractPis Γ (.forallE A e)

variable {E : VEnv} {U : Nat} {Γ : List VExpr}

/-- Open one binder of a typed equation in the extended context. Applying the
    weakened functions to its newest variable recovers both original bodies. -/
private theorem openBinder (ord : E.Ordered) {A B l r : VExpr}
    (hl : E.HasType U (A :: Γ) l B) (hr : E.HasType U (A :: Γ) r B)
    (h : E.IsDefEq U Γ (.lam A l) (.lam A r) (.forallE A B)) :
    E.IsDefEq U (A :: Γ) l r B := by
  have var0 : E.HasType U (A :: Γ) (.bvar 0) A.lift := .bvar .zero
  have wl := hl.weakN ord (Ctx.LiftN.succ (Ctx.LiftN.one (A := A)))
  have wr := hr.weakN ord (Ctx.LiftN.succ (Ctx.LiftN.one (A := A)))
  have leftβ := VEnv.IsDefEq.beta wl var0
  have rightβ := VEnv.IsDefEq.beta wr var0
  have app := VEnv.IsDefEq.appDF (h.weak (B := A) ord) var0
  simpa only [VExpr.inst_liftN_bvar] using leftβ.symm.trans (app.trans rightβ)

private theorem openRule (ord : E.Ordered) (Δ : List VExpr) {l r T : VExpr}
    (wf : OnCtx Δ (E.IsType U)) (hl : E.HasType U Δ l T) (hr : E.HasType U Δ r T)
    (h : E.IsDefEq U [] (abstractLams Δ l) (abstractLams Δ r) (abstractPis Δ T)) :
    E.IsDefEq U Δ l r T := by
  induction Δ generalizing l r T with
  | nil => exact h
  | cons A Δ ih =>
    obtain ⟨v, hA⟩ := wf.2
    exact openBinder ord hl hr (ih wf.1 (.lamDF hA hl) (.lamDF hA hr) h)

private theorem closeTyped (Δ : List VExpr) {e T : VExpr}
    (wf : OnCtx Δ (E.IsType U)) (he : E.HasType U Δ e T) :
    E.HasType U [] (abstractLams Δ e) (abstractPis Δ T) := by
  induction Δ generalizing e T with
  | nil => exact he
  | cons A Δ ih =>
    obtain ⟨_, hA⟩ := wf.2
    exact ih wf.1 (.lamDF hA he)

/-- The context in newest-first order holds x, A, the minor premise, and the motive. -/
private def ruleCtx (v : VLevel) : List VExpr :=
  [.bvar 0, small, branchType (.bvar 0), motiveType v]

private abbrev lhs (v : VLevel) := elim v (.bvar 3) (.bvar 2) (pack (.bvar 1) (.bvar 0))
private abbrev rhs_ : VExpr := .app (.app (.bvar 2) (.bvar 1)) (.bvar 0)
private abbrev resultType : VExpr := .app (.bvar 3) (pack (.bvar 1) (.bvar 0))

/-- One closed, universe-polymorphic `VDefEq` for recursor computation. -/
def packedIotaRule : VDefEq :=
  let v := VLevel.param 0
  ⟨1, abstractLams (ruleCtx v) (lhs v), abstractLams (ruleCtx v) rhs_,
    abstractPis (ruleCtx v) resultType⟩

theorem motiveIsType (s : Constructors E) {v : VLevel} (hv : v.WF U) :
    E.IsType U Γ (motiveType v) :=
  ⟨_, .forallEDF (box_type s) (.sortDF hv hv rfl)⟩

theorem branchIsType (s : Constructors E) (ord : E.Ordered) {v : VLevel} {m : VExpr}
    (hm : E.HasType U Γ m (motiveType v)) :
    E.IsType U Γ (branchType m) := by
  let Δ := VExpr.bvar 0 :: small :: Γ
  have ma : E.HasType U Δ (m.liftN 2) (motiveType v) :=
    hm.weakN ord (.zero [.bvar 0, small])
  have a : E.HasType U Δ (.bvar 1) small := .bvar (.succ .zero)
  have x : E.HasType U Δ (.bvar 0) (.bvar 1) := .bvar .zero
  have app := VEnv.IsDefEq.appDF ma (pack_type s a x)
  exact ⟨_, .forallEDF small_type (.forallEDF (.bvar .zero) app)⟩

private def ruleArgs (m b a x : VExpr) : VExpr.Subst :=
  (((VExpr.Subst.id.cons m).cons b).cons a).cons x

private theorem typedRuleBodies (s : Signature E) (ord : E.Ordered) {v : VLevel}
    (hv : v.WF U) : OnCtx (ruleCtx v) (E.IsType U) ∧
    E.HasType U (ruleCtx v) (lhs v) resultType ∧ E.HasType U (ruleCtx v) rhs_ resultType := by
  have freshM : E.HasType U [motiveType v] (.bvar 0) (motiveType v) := .bvar .zero
  have wf : OnCtx (ruleCtx v) (E.IsType U) :=
    ⟨⟨⟨⟨trivial, motiveIsType s.toConstructors hv⟩, branchIsType s.toConstructors ord freshM⟩,
      _, small_type⟩, _, .bvar .zero⟩
  have mvar : E.HasType U (ruleCtx v) (.bvar 3) (motiveType v) :=
    .bvar (.succ (.succ (.succ .zero)))
  have bvar : E.HasType U (ruleCtx v) (.bvar 2) (branchType (.bvar 3)) :=
    .bvar (.succ (.succ .zero))
  have avar : E.HasType U (ruleCtx v) (.bvar 1) small := .bvar (.succ .zero)
  have xvar : E.HasType U (ruleCtx v) (.bvar 0) (.bvar 1) := .bvar .zero
  exact ⟨wf, elim_congr s hv mvar bvar (pack_type s.toConstructors avar xvar),
    .appDF (.appDF bvar avar) xvar⟩

theorem iotaRule_wellTyped (s : Signature E) (ord : E.Ordered) : packedIotaRule.WF E := by
  obtain ⟨wf, hl, hr⟩ := typedRuleBodies s ord (v := .param 0) (U := 1) (by decide)
  exact ⟨closeTyped _ wf hl, closeTyped _ wf hr⟩

/-- Turn the single closed environment equation into the typed rule in any
    well-formed context. No projection rule is installed in this derivation. -/
theorem iota_of_installed_rule (s : Signature E) (ord : E.Ordered)
    (installed : E.defeqs packedIotaRule) : Iota E := by
  intro U Γ v m b a x hv wf hm hb ha hx
  have raw : E.IsDefEq U [] (abstractLams (ruleCtx v) (lhs v))
      (abstractLams (ruleCtx v) rhs_) (abstractPis (ruleCtx v) resultType) :=
    .extra (ls := [v]) installed (by simpa using hv) rfl
  obtain ⟨wfRule, hl, hr⟩ := typedRuleBodies s ord hv
  obtain ⟨_, hM⟩ := wfRule.1.1.1.2
  obtain ⟨_, hB⟩ := wfRule.1.1.2
  have sub : VEnv.Ctx.SubstEq E U Γ (ruleArgs m b a x) (ruleArgs m b a x) (ruleCtx v) := by
    refine .cons (.cons (.cons (.cons .nil hM hm) hB ?_) small_type ha) (.bvar .zero) hx
    change E.HasType U Γ b (.forallE small (.forallE (.bvar 0) (.app m.lift.lift (pack (.bvar 1) (.bvar 0)))))
    simpa [branchType, VExpr.liftN_succ] using hb
  exact (openRule ord (ruleCtx v) wfRule hl hr raw).subst ord sub wf

theorem installed_element_projection (s : Signature E) (ord : E.Ordered)
    (installed : E.defeqs packedIotaRule) (wf : OnCtx Γ (E.IsType U)) {p q : VExpr}
    (hp : E.IsDefEq U Γ p q box) :
    E.IsDefEq U Γ (element p) (element q) (carrier p) :=
  element_congr s ord (iota_of_installed_rule s ord installed) wf hp

theorem installed_element_computation (s : Signature E) (ord : E.Ordered)
    (installed : E.defeqs packedIotaRule) (wf : OnCtx Γ (E.IsType U)) {a x : VExpr}
    (ha : E.HasType U Γ a small) (hx : E.HasType U Γ x a) :
    E.IsDefEq U Γ (element (pack a x)) x a :=
  element_iota s ord (iota_of_installed_rule s ord installed) wf ha hx

#print axioms iota_of_installed_rule
#print axioms iotaRule_wellTyped
#print axioms installed_element_projection
#print axioms installed_element_computation

end Owe200.PackedTranslation
