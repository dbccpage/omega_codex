import EqualityK
import SourceConversions

namespace Owe200.ForkSets.Primitives

open Lean Lean4Lean Owe200.CoreModel.Source

/-- The open native right-hand sides, redexes and result types for these
    rules consist of argument slots, universe-instantiated names and application. -/
inductive Pattern
  | arg (i : Nat)
  | const (name : Name) (levels : List Nat)
  | app (fn arg : Pattern)

namespace Pattern

def native (levels : Nat → Level) (args : Nat → Expr) : Pattern → Expr
  | .arg n => args n
  | .const n is => .const n (is.map levels)
  | .app f a => .app (native levels args f) (native levels args a)

def expr : Pattern → VExpr
  | .arg i => .bvar i
  | .const n is => .const n (is.map VLevel.param)
  | .app f a => .app f.expr a.expr

def Scoped (n u : Nat) : Pattern → Prop
  | .arg i => i < n
  | .const _ is => ∀ i ∈ is, i < u
  | .app f a => f.Scoped n u ∧ a.Scoped n u

private theorem lower_levels {params ls levels u} (translated : ∀ i, i < u →
    VLevel.ofLevel params (levels i) = some ((VLevel.param i).inst ls)) (is : List Nat) (inScope : ∀ i ∈ is, i < u) :
    (is.map levels).mapM (VLevel.ofLevel params) = some (is.map (fun i => (VLevel.param i).inst ls)) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp [List.mapM_cons, translated i (inScope i (by simp)), ih (fun j hj => inScope j (by simp [hj]))]

theorem lower_native {params locals ls levels a σ n u} (t : Pattern) (inScope : t.Scoped n u)
    (args : ∀ i, i < n → lowerIn params locals 0 (a i) = some (σ i))
    (us : ∀ i, i < u → VLevel.ofLevel params (levels i) = some ((VLevel.param i).inst ls)) :
    lowerIn params locals 0 (t.native levels a) = some ((t.expr.instL ls).subst σ) := by
  induction t with
  | arg i => exact args i inScope
  | const c is => simp [native, expr, lowerIn, lower_levels us is inScope, VExpr.instL, List.map_map, Function.comp_def]
  | app f a ih jh => simp [native, expr, lowerIn, ih inScope.1, jh inScope.2, VExpr.instL]

end Pattern

inductive RuleKind | equalityConstructor | equalityK | iffConstructor

namespace RuleKind

def binders : RuleKind → Nat | .equalityConstructor => 4 | .equalityK => 5 | .iffConstructor => 6
def rule : RuleKind → VDefEq | .equalityConstructor => eqRule | .equalityK => kRule | .iffConstructor => iffRule

structure Endpoints where
  lhs : Pattern
  rhs : Pattern
  type : Pattern

private def apps (name : Name) (us : List Nat) (xs : List Pattern) := xs.foldl Pattern.app (.const name us)

def endpoints : RuleKind → Endpoints
  | .equalityConstructor =>
    let A := Pattern.arg 3; let a := Pattern.arg 2; let m := Pattern.arg 1; let d := Pattern.arg 0
    let r := apps ``Eq.refl [1] [A,a]
    ⟨apps ``Eq.rec [0,1] [A,a,m,d,a,r], d, .app (.app m a) r⟩
  | .equalityK =>
    let A := Pattern.arg 4; let a := Pattern.arg 3; let m := Pattern.arg 2; let d := Pattern.arg 1; let h := Pattern.arg 0
    ⟨apps ``Eq.rec [0,1] [A,a,m,d,a,h], d, .app (.app m a) h⟩
  | .iffConstructor =>
    let p := Pattern.arg 5; let q := Pattern.arg 4; let m := Pattern.arg 3; let d := Pattern.arg 2
    let f := Pattern.arg 1; let g := Pattern.arg 0
    let major := apps ``Iff.intro [] [p,q,f,g]
    ⟨apps ``Iff.rec [0] [p,q,m,d,major], .app (.app d f) g, .app m major⟩

theorem exact_shapes (k : RuleKind) :
    k.endpoints.lhs.expr = unlam k.binders k.rule.lhs ∧ k.endpoints.rhs.expr = unlam k.binders k.rule.rhs ∧
      k.endpoints.type.expr = resultType k.binders k.rule := by cases k <;> exact ⟨rfl,rfl,rfl⟩

private theorem inScope (k : RuleKind) :
    k.endpoints.lhs.Scoped k.binders k.rule.uvars ∧ k.endpoints.rhs.Scoped k.binders k.rule.uvars ∧
      k.endpoints.type.Scoped k.binders k.rule.uvars := by
  cases k <;> simp [endpoints, binders, rule, eqRule, kRule, iffRule, apps, Pattern.Scoped]

theorem sound (k : RuleKind) : OpenJudgment rulesEnv k.binders k.rule := by
  cases k
  · exact eq_iota
  · exact eq_k
  · exact iff_iota

/-- For the corrected source expressions of one rule, descend from the
    translated universes and argument judgments to a typed reference
    conversion. The right-hand arguments may be definitionally equal replacements. -/
theorem forward (k : RuleKind) {F : VEnv} (ord : F.Ordered) (inc : rulesEnv ≤ F)
    (ps : List Name) (locals : Locals) {Γ σ τ} (wf : OnCtx Γ (F.IsType ps.length))
    (nativeLevels : Nat → Level) (ls : List VLevel) (_arity : ls.length = k.rule.uvars)
    (us : ∀ i, i < k.rule.uvars → VLevel.ofLevel ps (nativeLevels i) = some ((VLevel.param i).inst ls))
    (sc : ∀ l ∈ ls, l.WF ps.length) (a z : Nat → Expr)
    (la : ∀ i, i < k.binders → lowerIn ps locals 0 (a i) = some (σ i))
    (lz : ∀ i, i < k.binders → lowerIn ps locals 0 (z i) = some (τ i))
    (args : VEnv.Ctx.SubstEq F ps.length Γ σ τ ((domains k.binders k.rule).map (VExpr.instL ls))) :
    ∃ l r T, lowerIn ps locals 0 (k.endpoints.lhs.native nativeLevels a) = some l ∧
      lowerIn ps locals 0 (k.endpoints.rhs.native nativeLevels z) = some r ∧
      lowerIn ps locals 0 (k.endpoints.type.native nativeLevels a) = some T ∧ F.IsDefEq ps.length Γ l r T := by
  obtain ⟨l, r, T⟩ := inScope k
  refine ⟨_, _, _, Pattern.lower_native _ l la us, Pattern.lower_native _ r lz us, Pattern.lower_native _ T la us, ?_⟩
  obtain ⟨hl,hr,hT⟩ := exact_shapes k
  rw [hl, hr, hT]
  exact k.sound.substitute ord inc ls sc wf args

#print axioms exact_shapes
#print axioms forward

end RuleKind
end Owe200.ForkSets.Primitives
