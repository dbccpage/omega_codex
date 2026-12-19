/-
Paper 000, Tier 3: Constructor Increment Factorization and Subcategory Boundary.
Formalization of Lemma S6 (PL-000-1) morphism factorization and Conjecture K2 subcategory boundary.

Note on claim scoping:
- Candidate constructor increment generation and certificate minimality under ≤_cert
  is evaluated computationally in Python (`code/search_s6_countermodel.py`).
- This module supplies the structural morphism factorization theorems on confluent
  increments and demonstrates in a finite model that unconstrained factorization fails.
-/

structure RawSystem (V C : Type) where
  profile : V → Nat
  action : C → V → V

def ContextWitness {V C : Type} (S : RawSystem V C) (x y : V) (c : C) : Prop :=
  S.profile x = S.profile y ∧ S.profile (S.action c x) ≠ S.profile (S.action c y)

def CongSystem {V C : Type} (S : RawSystem V C) : Prop :=
  ∀ x y c, ¬ ContextWitness S x y c

structure SystemHom {V_S V_T C : Type} (S : RawSystem V_S C) (T : RawSystem V_T C) where
  toFun : V_S → V_T
  congruence_preserving : ∀ x y, S.profile x = S.profile y → T.profile (toFun x) = T.profile (toFun y)
  action_intertwining : ∀ c x, toFun (S.action c x) = T.action c (toFun x)

def HomEq {V_S V_T C : Type} {S : RawSystem V_S C} {T : RawSystem V_T C}
    (f g : SystemHom S T) : Prop :=
  ∀ x, f.toFun x = g.toFun x

def ConfluentIncrement {V_S V_S' C : Type}
    (S : RawSystem V_S C) (S' : RawSystem V_S' C) (eta : SystemHom S S') : Prop :=
  ∀ {V_M : Type} (M : RawSystem V_M C),
    CongSystem M →
    ∀ (f : SystemHom S M),
      (∀ u v, eta.toFun u = eta.toFun v → f.toFun u = f.toFun v) ∧
      (∀ y, ∃ x, eta.toFun x = y)

-- Theorem: On a confluent constructor increment, factorization exists and is unique.
theorem confluent_increment_initiality
    {V_S V_S' V_M C : Type}
    {S : RawSystem V_S C} {S' : RawSystem V_S' C} {M : RawSystem V_M C}
    (eta : SystemHom S S') (f : SystemHom S M)
    (h_ker : ∀ u v, eta.toFun u = eta.toFun v → f.toFun u = f.toFun v)
    (h_surj : ∀ y, ∃ x, eta.toFun x = y) :
    ∃ (f_bar_fun : V_S' → V_M),
      (∀ x, f_bar_fun (eta.toFun x) = f.toFun x) ∧
      (∀ (g : V_S' → V_M), (∀ x, g (eta.toFun x) = f.toFun x) → g = f_bar_fun) := by
  have h_bar : ∃ f_bar : V_S' → V_M, ∀ x, f_bar (eta.toFun x) = f.toFun x := by
    let f_bar := fun y => f.toFun (Classical.choose (h_surj y))
    refine ⟨f_bar, ?_⟩
    intro x
    have h_eq := Classical.choose_spec (h_surj (eta.toFun x))
    exact h_ker (Classical.choose (h_surj (eta.toFun x))) x h_eq
  rcases h_bar with ⟨f_bar, h_fac⟩
  refine ⟨f_bar, h_fac, ?_⟩
  intro g hg
  funext y
  rcases h_surj y with ⟨x, rfl⟩
  rw [hg x, h_fac x]

-- Full SystemHom Factorization Theorem
theorem confluent_system_hom_factorization
    {V_S V_S' V_M C : Type}
    {S : RawSystem V_S C} {S' : RawSystem V_S' C} {M : RawSystem V_M C}
    (eta : SystemHom S S') (f : SystemHom S M)
    (h_ker : ∀ u v, eta.toFun u = eta.toFun v → f.toFun u = f.toFun v)
    (h_surj : ∀ y, ∃ x, eta.toFun x = y)
    (h_prof_desc : ∀ y1 y2 x1 x2, eta.toFun x1 = y1 → eta.toFun x2 = y2 →
      S'.profile y1 = S'.profile y2 → S.profile x1 = S.profile x2)
    (h_act_lift : ∀ c x, S'.action c (eta.toFun x) = eta.toFun (S.action c x)) :
    ∃ (f_bar : SystemHom S' M),
      (∀ x, f_bar.toFun (eta.toFun x) = f.toFun x) := by
  rcases confluent_increment_initiality eta f h_ker h_surj with ⟨f_bar_fun, h_fac, _⟩
  have h_cp : ∀ y1 y2, S'.profile y1 = S'.profile y2 → M.profile (f_bar_fun y1) = M.profile (f_bar_fun y2) := by
    intro y1 y2 h_py
    rcases h_surj y1 with ⟨x1, rfl⟩
    rcases h_surj y2 with ⟨x2, rfl⟩
    rw [h_fac x1, h_fac x2]
    have h_sx : S.profile x1 = S.profile x2 := h_prof_desc (eta.toFun x1) (eta.toFun x2) x1 x2 rfl rfl h_py
    exact f.congruence_preserving x1 x2 h_sx
  have h_ai : ∀ c y, f_bar_fun (S'.action c y) = M.action c (f_bar_fun y) := by
    intro c y
    rcases h_surj y with ⟨x, rfl⟩
    rw [h_fac x]
    rw [h_act_lift c x]
    rw [h_fac (S.action c x)]
    exact f.action_intertwining c x
  refine ⟨⟨f_bar_fun, h_cp, h_ai⟩, h_fac⟩

-- Theorem: Countermodel demonstrating that unconstrained initiality fails.
theorem unconstrained_initiality_fails :
    ∃ (V_S V_S' V_M : Type) (C : Type)
      (S : RawSystem V_S C) (S' : RawSystem V_S' C) (M : RawSystem V_M C)
      (eta : SystemHom S S') (f : SystemHom S M),
      CongSystem M ∧
      (¬ ∃ (f_bar : V_S' → V_M), ∀ x, f_bar (eta.toFun x) = f.toFun x) := by
  let V_S := Bool
  let V_S' := Unit
  let V_M := Bool
  let C := Unit
  let S : RawSystem V_S C := {
    profile := fun b => if b then 1 else 0,
    action := fun _ b => b
  }
  let S' : RawSystem V_S' C := {
    profile := fun _ => 0,
    action := fun _ _ => ()
  }
  let M : RawSystem V_M C := {
    profile := fun b => if b then 1 else 0,
    action := fun _ b => b
  }
  let eta : SystemHom S S' := {
    toFun := fun _ => (),
    congruence_preserving := fun _ _ _ => rfl,
    action_intertwining := fun _ _ => rfl
  }
  let f : SystemHom S M := {
    toFun := id,
    congruence_preserving := fun _ _ h => h,
    action_intertwining := fun _ _ => rfl
  }
  have h_M_cong : CongSystem M := by
    intro x y c h_wit
    rcases h_wit with ⟨h_eq, h_neq⟩
    dsimp [M] at h_eq h_neq
    exact h_neq h_eq
  refine ⟨V_S, V_S', V_M, C, S, S', M, eta, f, h_M_cong, ?_⟩
  intro ⟨f_bar, h_fac⟩
  have h_true := h_fac true
  have h_false := h_fac false
  dsimp [eta, f] at h_true h_false
  have h_contra : true = false := by
    calc true = id true := rfl
      _ = f_bar () := h_true.symm
      _ = id false := h_false
      _ = false := rfl
  cases h_contra

#print axioms confluent_increment_initiality
#print axioms confluent_system_hom_factorization
#print axioms unconstrained_initiality_fails
