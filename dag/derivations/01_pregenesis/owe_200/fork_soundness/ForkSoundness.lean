import ForkEvaluation

namespace Owe200.ForkSets

open Lean4Lean ConLeche ConLeche.SetTheory Owe200.CoreModel
universe u
variable {V : Type u} [SetTheory V] {C : Symbols (Value V)} {E : VEnv}

private theorem under_binder (ord : E.Ordered) (model : Satisfies operations C E)
    {U Γ A b c T vs ρ} (deriv : E.IsDefEqStrong U (A :: Γ) b c T)
    (root : ∀ {τ}, Fits operations C vs (A :: Γ) τ → Valid operations C vs τ b c T)
    (fits : Fits operations C vs Γ ρ) :
    EqualOn (eval operations C vs ρ A) (body C vs ρ b) (body C vs ρ c) ∧
    InFamily (eval operations C vs ρ A) (body C vs ρ b) (body C vs ρ T) := by
  have atLeaf (i : Bool) (x : V) (hx : x ∈ˢ (eval operations C vs ρ A).leaf i) :
      (body C vs ρ b).leaf i x = (body C vs ρ c).leaf i x ∧
      (body C vs ρ b).leaf i x ∈ˢ (body C vs ρ T).leaf i x := by
    rw [eval_leaf] at hx
    simp only [body_leaf]
    exact CoreModel.strong_sound ClassicalSets.laws ord (satisfies_leaf i model) deriv vs
      ((fits_leaf i fits).extend _ _ hx)
  have atRoot (x : Value V) (hx : Member x (eval operations C vs ρ A)) :
      (body C vs ρ b).val x = (body C vs ρ c).val x ∧
        Member ((body C vs ρ b).val x) ((body C vs ρ T).val x) := by
    simp only [body_value]
    exact root (fits.extend _ _ hx)
  exact ⟨⟨fun x h => (atLeaf false x h).1, fun x h => (atLeaf true x h).1, fun x h => (atRoot x h).1⟩,
    ⟨fun x h => (atLeaf false x h).2, fun x h => (atLeaf true x h).2, fun x h => (atRoot x h).2⟩⟩

private theorem levels_agree {ls rs : List VLevel} (h : List.Forall₂ (· ≈ ·) ls rs) (vs : List Nat) :
    ls.map (fun l => l.eval vs) = rs.map (fun l => l.eval vs) := by
  induction h with
  | nil => rfl
  | cons eq _ ih => simp [VLevel.equiv_def.mp eq vs, ih]

/-- Equality and membership at the root. Each binder proof also interprets
    its two leaf restrictions on all leaf arguments in the same environment. -/
theorem strong_sound (ord : E.Ordered) (model : Satisfies operations C E)
    {U Γ t s A} (h : E.IsDefEqStrong U Γ t s A) (vs : List Nat) {ρ : Values (Value V)}
    (fits : Fits operations C vs Γ ρ) : Valid operations C vs ρ t s A := by
  induction h generalizing ρ with
  | bvar lookup _ _ _ => exact ⟨rfl, lookup_member operations C lookup fits⟩
  | symm _ ih =>
    obtain ⟨eq, h⟩ := ih fits
    exact ⟨eq.symm, eq ▸ h⟩
  | trans _ _ l r => exact ⟨(l fits).1.trans (r fits).1, (l fits).2⟩
  | sortDF _ _ same => exact ⟨congrArg sort (VLevel.equiv_def.mp same vs), sort_member _⟩
  | constDF found _ _ size same _ _ _ _ _ =>
    refine ⟨congrArg (C _) (levels_agree same vs), ?_⟩
    rw [eval_levels, eval_closed operations C (ord.closedC found) _ ρ (fun _ => sort 0)]
    exact model.header found _ (by simpa using size)
  | appDF _ _ _ _ _ _ _ _ _ fn arg _ =>
    obtain ⟨hf, member⟩ := fn fits
    obtain ⟨ha, input⟩ := arg fits
    refine ⟨by simp only [eval, hf, ha], ?_⟩
    rw [eval_inst, ← body_value]
    exact apply_member member input
  | lamDF _ _ _ codomain _ term _ dom cod _ termIH _ =>
    have eq := (dom fits).1
    have family := under_binder ord model term (@termIH) fits
    have types := (under_binder ord model codomain (@cod) fits).2
    simp only [Valid, eval, ← eq]
    exact ⟨abstraction_congr family.1, abstract_member family.2 types⟩
  | forallEDF _ _ _ codomain _ dom cod _ =>
    obtain ⟨eq, small⟩ := dom fits
    have family := under_binder ord model codomain (@cod) fits
    simp only [Valid, eval, ← eq, VLevel.eval]
    exact ⟨product_congr family.1, product_small small family.2⟩
  | defeqDF _ _ _ ty terms => exact ⟨(terms fits).1, (ty fits).1 ▸ (terms fits).2⟩
  | @beta _ _ _ _ _ b a _ _ _ _ _ _ _ _ _ _ _ arg _ rhs =>
    have eq := (ForkSets.beta (body C vs ρ b) (arg fits).2).trans
      ((body_value C vs ρ b _).trans (eval_inst operations C b a vs ρ).symm)
    exact ⟨eq, (congrArg (fun x => Member x _) eq).mpr (rhs fits).2⟩
  | eta _ _ _ codomain _ _ _ _ _ cod _ fn _ _ =>
    have mem := (fn fits).2
    have eq := ForkSets.eta mem (under_binder ord model codomain (@cod) fits).2
    simp only [Valid, eval, eval_lift, push]
    exact ⟨eq, (congrArg (fun x => Member x _) eq).mpr mem⟩
  | proofIrrel _ _ _ prop left right =>
    exact ⟨irrelevant (prop fits).2 (left fits).2 (right fits).2, (left fits).2⟩
  | extra hd _ size _ _ _ _ _ _ _ _ _ l _ =>
    refine ⟨?_, (l fits).2⟩
    have closed := ord.closed.2 hd
    rw [eval_levels, eval_levels, eval_closed operations C closed.1.1 _ ρ (fun _ => sort 0),
      eval_closed operations C closed.2.1 _ ρ (fun _ => sort 0)]
    exact model.equation hd _ (by simpa using size)

theorem typed_equality_sound (ord : E.Ordered) (model : Satisfies operations C E)
    {U Γ t s A} (wf : OnCtx Γ (E.IsType U)) (h : E.IsDefEq U Γ t s A) (vs : List Nat)
    {ρ : Values (Value V)} (fits : Fits operations C vs Γ ρ) : Valid operations C vs ρ t s A :=
  strong_sound ord model (h.strong ord wf) vs fits

theorem typing_sound (ord : E.Ordered) (model : Satisfies operations C E)
    {U Γ t A} (wf : OnCtx Γ (E.IsType U)) (h : E.HasType U Γ t A) (vs : List Nat)
    {ρ : Values (Value V)} (fits : Fits operations C vs Γ ρ) :
    Member (eval operations C vs ρ t) (eval operations C vs ρ A) :=
  (typed_equality_sound ord model wf h vs fits).2

theorem body_small (ord : E.Ordered) (model : Satisfies operations C E) {U Γ A b l vs ρ}
    (wf : OnCtx (A :: Γ) (E.IsType U)) (h : E.HasType U (A :: Γ) b (.sort l))
    (fits : Fits operations C vs Γ ρ) :
    InFamily (eval operations C vs ρ A) (body C vs ρ b) (constant (sort (l.eval vs))) :=
  (under_binder ord model (h.strong ord wf) (fun fit => typed_equality_sound ord model wf h vs fit) fits).2

#print axioms strong_sound
#print axioms typed_equality_sound
#print axioms typing_sound

end Owe200.ForkSets
