import Lean4Lean.Theory.Typing.Lemmas

namespace Owe200.CoreModel

open Lean4Lean
universe u

structure Operations (D : Type u) where
  mem : D → D → Prop
  sort : Nat → D
  app : D → D → D
  lam : D → (D → D) → D
  pi : D → (D → D) → D

abbrev Symbols (D : Type u) := Lean.Name → List Nat → D
abbrev Values (D : Type u) := Nat → D

private theorem congrTwo (f : α → β → γ) {a a' b b'} (ha : a = a') (hb : b = b') :
    f a b = f a' b' := by cases ha; cases hb; rfl

def push (x : D) (ρ : Values D) : Values D
  | 0 => x
  | i+1 => ρ i

variable {D : Type u} (M : Operations D) (C : Symbols D)

def eval (vs : List Nat) (ρ : Values D) : VExpr → D
  | .bvar i => ρ i
  | .sort l => M.sort (l.eval vs)
  | .const c ls => C c (ls.map (fun v => v.eval vs))
  | .app f a => M.app (eval vs ρ f) (eval vs ρ a)
  | .lam A e => M.lam (eval vs ρ A) (fun x => eval vs (push x ρ) e)
  | .forallE A B => M.pi (eval vs ρ A) (fun x => eval vs (push x ρ) B)

theorem eval_agrees {k : Nat} (e : VExpr) (h : e.ClosedN k) (vs : List Nat) {ρ τ : Values D}
    (same : ∀ i < k, ρ i = τ i) : eval M C vs ρ e = eval M C vs τ e := by
  induction e generalizing k ρ τ with
  | bvar i => exact same i h
  | sort | const => rfl
  | app f a ih jh => exact congrTwo M.app (ih h.1 same) (jh h.2 same)
  | lam A e ih jh | forallE A e ih jh =>
    apply congrTwo _ (ih h.1 same)
    funext x
    apply jh h.2
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact same i (Nat.lt_of_succ_lt_succ hi)

theorem eval_closed {e : VExpr} (h : e.ClosedN) (vs : List Nat) (ρ τ : Values D) :
    eval M C vs ρ e = eval M C vs τ e := eval_agrees M C e h vs (fun i hi => (Nat.not_lt_zero i hi).elim)

theorem eval_levels (e : VExpr) (ls : List VLevel) (vs : List Nat) (ρ : Values D) :
    eval M C vs ρ (e.instL ls) = eval M C (ls.map (fun l => l.eval vs)) ρ e := by
  induction e generalizing ρ with
  | bvar => rfl
  | sort | const => simp [eval, VExpr.instL, VLevel.eval_inst, List.map_map, Function.comp_def]
  | app _ _ ih jh => exact congrTwo M.app (ih _) (jh _)
  | lam _ _ ih jh | forallE _ _ ih jh => exact congrTwo _ (ih _) (funext fun _ => jh _)

private theorem liftVal_binder (x : D) (ρ : Values D) (n k : Nat) :
    (fun i => push x ρ (liftVar n i (k+1))) = push x (fun i => ρ (liftVar n i k)) := by
  funext i; cases i <;> simp [push]

theorem eval_liftN (e : VExpr) (vs : List Nat) (ρ : Values D) (n k : Nat) :
    eval M C vs ρ (e.liftN n k) = eval M C vs (fun i => ρ (liftVar n i k)) e := by
  induction e generalizing k ρ with
  | bvar | sort | const => rfl
  | app _ _ ih jh => exact congrTwo M.app (ih ..) (jh ..)
  | lam _ _ ih jh | forallE _ _ ih jh =>
    apply congrTwo _ (ih ρ k)
    funext x
    exact (jh (push x ρ) (k+1)).trans (congrArg (fun τ => eval M C vs τ _) (liftVal_binder x ρ n k))

theorem eval_lift (e : VExpr) (vs : List Nat) (ρ : Values D) (x : D) :
    eval M C vs (push x ρ) e.lift = eval M C vs ρ e := by
  rw [VExpr.lift, eval_liftN]
  exact congrArg (fun τ => eval M C vs τ e) (funext fun i => by simp [push])

theorem eval_subst (e : VExpr) (vs : List Nat) (ρ : Values D) (σ : VExpr.Subst) :
    eval M C vs ρ (e.subst σ) = eval M C vs (fun i => eval M C vs ρ (σ i)) e := by
  induction e generalizing ρ σ with
  | bvar | sort | const => rfl
  | app _ _ ih jh => exact congrTwo M.app (ih ..) (jh ..)
  | lam _ _ ih jh | forallE _ _ ih jh =>
    apply congrTwo _ (ih ρ σ)
    funext x
    refine (jh (push x ρ) σ.lift).trans (congrArg (fun τ => eval M C vs τ _) ?_)
    funext i
    cases i with
    | zero => rfl
    | succ i => exact eval_lift M C (σ i) vs ρ x

theorem eval_inst (e a : VExpr) (vs : List Nat) (ρ : Values D) :
    eval M C vs ρ (e.inst a) = eval M C vs (push (eval M C vs ρ a) ρ) e := by
  rw [VExpr.inst_eq, eval_subst]
  exact congrArg (fun τ => eval M C vs τ e) (funext fun i => by cases i <;> rfl)

/-- Each variable is interpreted in the values of its older declarations. -/
def Fits (vs : List Nat) : List VExpr → Values D → Prop
  | [], _ => True
  | A :: Γ, ρ => Fits vs Γ (fun i => ρ (i+1)) ∧ M.mem (ρ 0) (eval M C vs (fun i => ρ (i+1)) A)

theorem Fits.extend {vs Γ ρ} (h : Fits M C vs Γ ρ) {a A} (ha : M.mem a (eval M C vs ρ A)) :
    Fits M C vs (A :: Γ) (push a ρ) := ⟨h, ha⟩

theorem lookup_member {vs i A Γ} (lookup : Lookup Γ i A) {ρ : Values D} (h : Fits M C vs Γ ρ) :
    M.mem (ρ i) (eval M C vs ρ A) := by
  have drop_eq (e : VExpr) (τ : Values D) :
      eval M C vs τ e.lift = eval M C vs (fun i => τ (i+1)) e := by
    rw [VExpr.lift, eval_liftN]
    exact congrArg (fun η => eval M C vs η e) (funext fun i => by simp)
  induction lookup generalizing ρ with
  | zero => rw [drop_eq]; exact h.2
  | succ _ ih => rw [drop_eq]; exact ih h.1

#print axioms eval_agrees
#print axioms eval_levels
#print axioms eval_subst
#print axioms eval_inst
#print axioms lookup_member

end Owe200.CoreModel
