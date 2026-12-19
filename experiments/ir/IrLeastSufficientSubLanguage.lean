```lean
/-
DemandRelativeElimination.lean

UNCOMPILED: no Lean 4 executable was available in this environment.  The
following is source, not a compilation or kernel-verification receipt.

Trust base: `Std` and, where explicitly used, Lean's standard classical
choice/propositional-extensionality principles.  No `sorry`, `admit`, new
axioms, `unsafe`, or `native_decide`.

The object language is always the supplied word/term grammar.  Quotients,
finite tables, certificates, and saturation metadata occur only in the
metalanguage.

Open boundaries, deliberately not strengthened into theorems:
  * Relational/nondeterministic quotient rigidity is not claimed.
  * Unbounded grammar monoids are not claimed to have finite saturation.
  * A complete list-level implementation of constructive partition refinement
    is not claimed below; `FinQuot` is the exact verified interface it must
    implement.
  * The actual Aleph sources were not supplied.  `FinQuot`, `Safe`,
    `run_obstruction_sound`, and the term interfaces are the intended generic
    instantiation points; no Aleph constructors are invented here.
-/
import Std

namespace DRE

/-!
## Words, demands, translations, and certificates
-/

section Words

variable {X C O : Type}

def run (step : C → X → X) : List C → X → X
  | [], x => x
  | k :: w, x => run step w (step k x)

theorem run_append (step : C → X → X) (u v : List C) (x : X) :
    run step (u ++ v) x = run step v (run step u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons k u ih => exact ih (step k x)

def tr (ρ : C → List C) : List C → List C
  | [] => []
  | k :: w => ρ k ++ tr ρ w

theorem tr_append (ρ : C → List C) (u v : List C) :
    tr ρ (u ++ v) = tr ρ u ++ tr ρ v := by
  induction u with
  | nil => rfl
  | cons k u ih => simp [tr, ih, List.append_assoc]

/-- Empty syntax and identity semantic effect are deliberately separate. -/
def AdmittedWord (allowEmpty : Bool) (w : List C) : Prop :=
  allowEmpty = true ∨ w ≠ []

def WordIn (S : C → Prop) (w : List C) : Prop :=
  ∀ k, k ∈ w → S k

def ValidTranslation (allowEmpty : Bool) (S : C → Prop)
    (ρ : C → List C) : Prop :=
  (∀ k, WordIn S (ρ k)) ∧ (∀ k, AdmittedWord allowEmpty (ρ k))

/-- A structural retraction fixes every retained constructor. -/
def Retraction (allowEmpty : Bool) (S : C → Prop)
    (ρ : C → List C) : Prop :=
  ValidTranslation allowEmpty S ρ ∧ (∀ s, S s → ρ s = [s])

def Suff (step : C → X → X) (obs : X → O) (A : X → Prop)
    (ρ : C → List C) : Prop :=
  ∀ a, A a → ∀ w, obs (run step w a) = obs (run step (tr ρ w) a)

/-- Arbitrary demand-preserving compositional recoding. -/
def ContractA (step : C → X → X) (obs : X → O)
    (allowEmpty : Bool) (S : C → Prop) (A : X → Prop) : Prop :=
  ∃ ρ, ValidTranslation allowEmpty S ρ ∧ Suff step obs A ρ

/-- Demand-preserving structural retraction. -/
def ContractB (step : C → X → X) (obs : X → O)
    (allowEmpty : Bool) (S : C → Prop) (A : X → Prop) : Prop :=
  ∃ ρ, Retraction allowEmpty S ρ ∧ Suff step obs A ρ

/-- Exact semantic elimination on every state, not merely on a demand quotient. -/
def ExactElim (step : C → X → X) (allowEmpty : Bool)
    (S : C → Prop) (ρ : C → List C) : Prop :=
  ValidTranslation allowEmpty S ρ ∧
  ∀ k x, step k x = run step (ρ k) x

theorem tr_wordIn {C : Type} {S : C → Prop} {ρ : C → List C}
    (h : ∀ k, WordIn S (ρ k)) :
    ∀ w, WordIn S (tr ρ w) := by
  intro w
  induction w with
  | nil =>
      intro c hc
      cases hc
  | cons k w ih =>
      intro c hc
      have hc' : c ∈ ρ k ++ tr ρ w := hc
      rcases List.mem_append.mp hc' with hk | hw
      · exact h k c hk
      · exact ih c hw

theorem tr_admittedWord {C : Type} {allowEmpty : Bool} {ρ : C → List C}
    (h : ∀ k, AdmittedWord allowEmpty (ρ k)) :
    ∀ w, AdmittedWord allowEmpty w → AdmittedWord allowEmpty (tr ρ w) := by
  intro w
  induction w with
  | nil =>
      intro hw
      exact hw
  | cons k w ih =>
      intro _
      cases allowEmpty with
      | true => exact Or.inl rfl
      | false =>
          apply Or.inr
          have hk : ρ k ≠ [] := by
            rcases h k with hfalse | hk
            · cases hfalse
            · exact hk
          simp only [tr]
          intro heq
          have : ρ k = [] := List.eq_nil_of_append_eq_nil_left heq
          exact hk this

theorem tr_fixes {C : Type} {S : C → Prop} {ρ : C → List C}
    (hfix : ∀ s, S s → ρ s = [s]) :
    ∀ w, WordIn S w → tr ρ w = w := by
  intro w
  induction w with
  | nil =>
      intro _
      rfl
  | cons k w ih =>
      intro hw
      have hk : S k := hw k (by simp)
      have hw' : WordIn S w := by
        intro q hq
        exact hw q (by simp [hq])
      simp [tr, hfix k hk, ih hw']

theorem retraction_idempotent {C : Type} {allowEmpty : Bool}
    {S : C → Prop} {ρ : C → List C}
    (h : Retraction allowEmpty S ρ) (w : List C) :
    tr ρ (tr ρ w) = tr ρ w := by
  exact tr_fixes h.2 (tr ρ w) (tr_wordIn h.1.1 w)

theorem contractB_to_contractA {X C O : Type}
    {step : C → X → X} {obs : X → O} {allowEmpty : Bool}
    {S : C → Prop} {A : X → Prop} :
    ContractB step obs allowEmpty S A → ContractA step obs allowEmpty S A := by
  rintro ⟨ρ, ⟨hvalid, _⟩, hsuff⟩
  exact ⟨ρ, hvalid, hsuff⟩

theorem contractA_upward {X C O : Type}
    {step : C → X → X} {obs : X → O} {allowEmpty : Bool}
    {S T : C → Prop} {A : X → Prop}
    (hST : ∀ k, S k → T k) :
    ContractA step obs allowEmpty S A → ContractA step obs allowEmpty T A := by
  rintro ⟨ρ, ⟨hsupp, hadm⟩, hsuff⟩
  refine ⟨ρ, ⟨?_, hadm⟩, hsuff⟩
  intro k q hq
  exact hST q (hsupp k q hq)

theorem exactElim_suff {X C O : Type}
    (step : C → X → X) (obs : X → O) (allowEmpty : Bool)
    (S : C → Prop) (ρ : C → List C)
    (h : ExactElim step allowEmpty S ρ) :
    ∀ w x, run step w x = run step (tr ρ w) x := by
  intro w
  induction w with
  | nil =>
      intro x
      rfl
  | cons k w ih =>
      intro x
      calc
        run step (k :: w) x = run step w (step k x) := rfl
        _ = run step (tr ρ w) (step k x) := ih _
        _ = run step (tr ρ w) (run step (ρ k) x) := by rw [h.2 k]
        _ = run step (ρ k ++ tr ρ w) x := (run_append step _ _ _).symm
        _ = run step (tr ρ (k :: w)) x := rfl

/-- Exact elimination implies demand preservation for every demand and input class. -/
theorem exactElim_any_suff {X C O : Type}
    (step : C → X → X) (obs : X → O) (allowEmpty : Bool)
    (S : C → Prop) (A : X → Prop) (ρ : C → List C)
    (h : ExactElim step allowEmpty S ρ) :
    Suff step obs A ρ := by
  intro a _ w
  exact congrArg obs (exactElim_suff step obs allowEmpty S ρ h w a)

/-- Independent finite invariant certificate. -/
structure Safe (step : C → X → X) (obs : X → O)
    (A : X → Prop) (ρ : C → List C) (R : X → X → Prop) : Prop where
  init : ∀ a, A a → R a a
  next : ∀ x y k, R x y → R (step k x) (run step (ρ k) y)
  obs_eq : ∀ x y, R x y → obs x = obs y

theorem safe_sound {X C O : Type}
    (step : C → X → X) (obs : X → O) (A : X → Prop)
    (ρ : C → List C) (R : X → X → Prop)
    (h : Safe step obs A ρ R) :
    Suff step obs A ρ := by
  have aux : ∀ w x y, R x y →
      obs (run step w x) = obs (run step (tr ρ w) y) := by
    intro w
    induction w with
    | nil =>
        intro x y hxy
        exact h.obs_eq x y hxy
    | cons k w ih =>
        intro x y hxy
        have hn := h.next x y k hxy
        calc
          obs (run step (k :: w) x)
              = obs (run step w (step k x)) := rfl
          _ = obs (run step (tr ρ w) (run step (ρ k) y)) := ih _ _ hn
          _ = obs (run step (tr ρ (k :: w)) y) := by
                simp [tr, run_append]
  intro a ha w
  exact aux w a a (h.init a ha)

/-- A closed retained-language obstruction.  It refutes every translation,
not merely one proposed translation. -/
theorem run_obstruction_sound {X C O : Type}
    (step : C → X → X) (obs : X → O)
    (allowEmpty : Bool) (S : C → Prop) (A : X → Prop)
    (R : X → Prop) (x : X) (hx : A x) (hxR : R x)
    (hclosed : ∀ y k, R y → S k → R (step k y))
    (target : O) (hmiss : ∀ y, R y → obs y ≠ target)
    (w : List C) (hcounter : obs (run step w x) = target) :
    ¬ ContractA step obs allowEmpty S A := by
  have hrun : ∀ y, R y → ∀ v, WordIn S v → R (run step v y) := by
    intro y hy v
    induction v generalizing y with
    | nil =>
        intro _
        exact hy
    | cons k v ih =>
        intro hv
        have hk : S k := hv k (by simp)
        have hv' : WordIn S v := by
          intro q hq
          exact hv q (by simp [hq])
        exact ih (step k y) (hclosed y k hy hk) hv'
  rintro ⟨ρ, ⟨hsupp, _⟩, hsuff⟩
  have hR : R (run step (tr ρ w) x) :=
    hrun x hxR (tr ρ w) (tr_wordIn hsupp w)
  have heq := hsuff x hx w
  have hbad : obs (run step (tr ρ w) x) = target := heq ▸ hcounter
  exact hmiss _ hR hbad

/-- Functional projection obstruction. -/
theorem projection_obstruction {X Y O : Type}
    (F : X → Y) (D : X → O) (D' : Y → O)
    (x y : X) (hF : F x = F y) (hD : D x ≠ D y) :
    ¬ ∀ z, D z = D' (F z) := by
  intro h
  apply hD
  rw [h x, h y, hF]

end Words

/-!
## Reachability and observational congruence
-/

section Observational

variable {X C O : Type}

def obsEq (step : C → X → X) (obs : X → O) (x y : X) : Prop :=
  ∀ w, obs (run step w x) = obs (run step w y)

theorem obsEq_refl (step : C → X → X) (obs : X → O) (x : X) :
    obsEq step obs x x := fun _ => rfl

theorem obsEq_symm {step : C → X → X} {obs : X → O} {x y : X}
    (h : obsEq step obs x y) : obsEq step obs y x :=
  fun w => (h w).symm

theorem obsEq_trans {step : C → X → X} {obs : X → O} {x y z : X}
    (h₁ : obsEq step obs x y) (h₂ : obsEq step obs y z) :
    obsEq step obs x z :=
  fun w => (h₁ w).trans (h₂ w)

theorem obsEq_obs {step : C → X → X} {obs : X → O} {x y : X}
    (h : obsEq step obs x y) : obs x = obs y := h []

/-- Contextual suffix closure makes this a constructor congruence. -/
theorem obsEq_step (step : C → X → X) (obs : X → O)
    (k : C) {x y : X} (h : obsEq step obs x y) :
    obsEq step obs (step k x) (step k y) :=
  fun w => h (k :: w)

theorem obsEq_run (step : C → X → X) (obs : X → O)
    (w : List C) {x y : X} (h : obsEq step obs x y) :
    obsEq step obs (run step w x) (run step w y) := by
  induction w generalizing x y with
  | nil => exact h
  | cons k w ih => exact ih (obsEq_step step obs k h)

def Reach (step : C → X → X) (A : X → Prop) (x : X) : Prop :=
  ∃ a, A a ∧ ∃ w, run step w a = x

theorem reach_init {step : C → X → X} {A : X → Prop} {a : X}
    (ha : A a) : Reach step A a :=
  ⟨a, ha, [], rfl⟩

theorem reach_step {step : C → X → X} {A : X → Prop} {x : X}
    (hx : Reach step A x) (k : C) : Reach step A (step k x) := by
  rcases hx with ⟨a, ha, w, rfl⟩
  exact ⟨a, ha, w ++ [k], by rw [run_append]; rfl⟩

theorem reach_run {step : C → X → X} {A : X → Prop} {x : X}
    (hx : Reach step A x) (v : List C) :
    Reach step A (run step v x) := by
  induction v generalizing x with
  | nil => exact hx
  | cons k v ih => exact ih (reach_step hx k)

/-- Constructor-wise realizability on the reachable demand quotient. -/
def QuotientRealizable (step : C → X → X) (obs : X → O)
    (A : X → Prop) (S : C → Prop) (allowEmpty : Bool) (k : C) : Prop :=
  ∃ w, WordIn S w ∧ AdmittedWord allowEmpty w ∧
    ∀ x, Reach step A x → obsEq step obs (step k x) (run step w x)

/-- The universal sufficient direction needs no finiteness hypothesis. -/
theorem quotientRealizable_suff {X C O : Type}
    (step : C → X → X) (obs : X → O) (A : X → Prop)
    (ρ : C → List C)
    (hreal : ∀ k x, Reach step A x →
      obsEq step obs (step k x) (run step (ρ k) x)) :
    Suff step obs A ρ := by
  let R : X → X → Prop := fun x y => Reach step A x ∧ obsEq step obs x y
  have hsafe : Safe step obs A ρ R := by
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      exact ⟨reach_init ha, obsEq_refl step obs a⟩
    · intro x y k hxy
      rcases hxy with ⟨hx, heq⟩
      refine ⟨reach_step hx k, ?_⟩
      exact obsEq_trans step obs (hreal k x hx)
        (obsEq_run step obs (ρ k) heq)
    · intro x y hxy
      exact obsEq_obs hxy.2
  exact safe_sound step obs A ρ R hsafe

/-- A retained-symbol-fixing sufficient translation has constructor-wise
quotient realizations, again without finiteness. -/
theorem retraction_realization {X C O : Type}
    (step : C → X → X) (obs : X → O)
    (allowEmpty : Bool) (S : C → Prop) (A : X → Prop)
    (ρ : C → List C)
    (hret : Retraction allowEmpty S ρ)
    (hsuff : Suff step obs A ρ) :
    ∀ k x, Reach step A x →
      obsEq step obs (step k x) (run step (ρ k) x) := by
  intro k x hx
  rcases hx with ⟨a, ha, u, rfl⟩
  intro v
  have hfix : tr ρ (ρ k) = ρ k :=
    tr_fixes hret.2 (ρ k) (hret.1.1 k)
  have htr : tr ρ ((u ++ [k]) ++ v) = tr ρ ((u ++ ρ k) ++ v) := by
    simp [tr_append, hfix]
  have h₁ := hsuff a ha ((u ++ [k]) ++ v)
  have h₂ := hsuff a ha ((u ++ ρ k) ++ v)
  rw [htr] at h₁
  simpa [run_append] using h₁.trans h₂.symm

/-- Joint demand preservation implies preservation of each component. -/
theorem joint_suff_components {X C O₁ O₂ : Type}
    (step : C → X → X) (obs₁ : X → O₁) (obs₂ : X → O₂)
    (A : X → Prop) (ρ : C → List C)
    (h : Suff step (fun x => (obs₁ x, obs₂ x)) A ρ) :
    Suff step obs₁ A ρ ∧ Suff step obs₂ A ρ := by
  constructor
  · intro a ha w
    exact congrArg Prod.fst (h a ha w)
  · intro a ha w
    exact congrArg Prod.snd (h a ha w)

/-- The joint quotient embeds into the product of the individual quotients. -/
theorem obsEq_prod_iff {X C O₁ O₂ : Type}
    (step : C → X → X) (obs₁ : X → O₁) (obs₂ : X → O₂) (x y : X) :
    obsEq step (fun z => (obs₁ z, obs₂ z)) x y ↔
      obsEq step obs₁ x y ∧ obsEq step obs₂ x y := by
  constructor
  · intro h
    exact ⟨fun w => congrArg Prod.fst (h w),
           fun w => congrArg Prod.snd (h w)⟩
  · rintro ⟨h₁, h₂⟩ w
    exact Prod.ext (h₁ w) (h₂ w)

end Observational

/-!
## Abstract and finite rigidity
-/

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iter f n x)

theorem iter_add {α : Type} (f : α → α) (m n : Nat) (x : α) :
    iter f (m + n) x = iter f m (iter f n x) := by
  induction m with
  | zero => simp [iter]
  | succ m ih => simp [iter, Nat.succ_add, ih]

theorem iter_mul_fixed {α : Type} (f : α → α) {k : Nat} {x : α}
    (h : iter f k x = x) : ∀ m, iter f (m * k) x = x
  | 0 => rfl
  | m + 1 => by
      rw [Nat.succ_mul, Nat.add_comm, iter_add, h, iter_mul_fixed f h m]

theorem iter_inj_cancel {α : Type} {f : α → α}
    (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {n : Nat} {x y : α}, iter f n x = iter f n y → x = y
  | 0, _, _, h => h
  | n + 1, _, _, h => iter_inj_cancel hinj (hinj _ _ h)

/-- Membership recovery needs invariance, not finiteness by itself. -/
theorem membership_recovery {U : Type} (Φ : U → U) (M : U → Prop)
    (hinj : ∀ u v, Φ u = Φ v → u = v)
    (hpre : ∀ m, M m → ∃ m', M m' ∧ Φ m' = m) :
    ∀ u, M (Φ u) → M u := by
  intro u hu
  rcases hpre (Φ u) hu with ⟨m', hm', heq⟩
  have hum : m' = u := hinj m' u heq
  rwa [← hum]

/-- Locally periodic invariant closure is invariant in both directions. -/
theorem closure_inv_of_local_period {U : Type} (Φ : U → U) (M : U → Prop)
    (hclosed : ∀ m, M m → M (Φ m))
    (hper : ∀ m, M m → ∃ N, N > 0 ∧ iter Φ N m = m) :
    ∀ m, M m → ∃ m', M m' ∧ Φ m' = m := by
  intro m hm
  rcases hper m hm with ⟨N, hNpos, hfix⟩
  cases N with
  | zero => exact False.elim (Nat.lt_irrefl 0 hNpos)
  | succ k =>
      have hc : ∀ n x, M x → M (iter Φ n x) := by
        intro n
        induction n with
        | zero => intro x hx; exact hx
        | succ n ih => intro x hx; exact hclosed _ (ih x hx)
      exact ⟨iter Φ k m, hc k m hm, hfix⟩

theorem membership_recovery_of_finite_order {U : Type}
    (Φ : U → U) (M : U → Prop)
    (hinj : ∀ u v, Φ u = Φ v → u = v)
    (hclosed : ∀ m, M m → M (Φ m))
    (hord : ∃ N, N > 0 ∧ ∀ u, iter Φ N u = u) :
    ∀ u, M (Φ u) → M u := by
  rcases hord with ⟨N, hNpos, hN⟩
  exact membership_recovery Φ M hinj
    (closure_inv_of_local_period Φ M hclosed (fun m _ => ⟨N, hNpos, hN m⟩))

/-- The finite pigeonhole development is constructive apart from later,
explicitly marked quotient-representative choice. -/
def swapFin {n : Nat} (a b x : Fin n) : Fin n :=
  if x = a then b else if x = b then a else x

theorem swapFin_invol {n : Nat} (a b x : Fin n) :
    swapFin a b (swapFin a b x) = x := by
  unfold swapFin
  by_cases h₁ : x = a
  · subst h₁
    by_cases h₂ : b = a
    · subst h₂; simp
    · simp [h₂]
  · by_cases h₂ : x = b
    · subst h₂; simp [h₁]
    · simp [h₁, h₂]

theorem swapFin_inj {n : Nat} (a b : Fin n) {x y : Fin n}
    (h : swapFin a b x = swapFin a b y) : x = y := by
  have h' := congrArg (swapFin a b) h
  simpa [swapFin_invol] using h'

theorem fin_inj_surj : ∀ {n : Nat} (f : Fin n → Fin n),
    (∀ x y, f x = f y → x = y) → (∀ y, ∃ x, f x = y)
  | 0, _, _, y => Fin.elim0 y
  | n + 1, f, hinj, y => by
      let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
      let emb : Fin n → Fin (n + 1) := fun i =>
        ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have val_lt_of_ne_last : ∀ z : Fin (n + 1), z ≠ last → z.val < n := by
        intro z hz
        have hle : z.val ≤ n := Nat.le_of_lt_succ z.isLt
        by_contra hn
        have hv : z.val = n := by omega
        exact hz (Fin.ext hv)
      by_cases hy : y = f last
      · exact ⟨last, hy.symm⟩
      · let g : Fin (n + 1) → Fin (n + 1) := fun x =>
          swapFin (f last) last (f x)
        have hglast : g last = last := by simp [g, swapFin]
        have hginj : ∀ x₁ x₂, g x₁ = g x₂ → x₁ = x₂ := fun x₁ x₂ h =>
          hinj x₁ x₂ (swapFin_inj (f last) last h)
        have hgne : ∀ i : Fin n, g (emb i) ≠ last := by
          intro i heq
          have hi := hginj (emb i) last (heq.trans hglast.symm)
          have hv := congrArg Fin.val hi
          exact (Nat.ne_of_lt i.isLt) hv
        let g' : Fin n → Fin n := fun i =>
          ⟨(g (emb i)).val, val_lt_of_ne_last _ (hgne i)⟩
        have hg'inj : ∀ i j, g' i = g' j → i = j := by
          intro i j hij
          have hge : g (emb i) = g (emb j) :=
            Fin.ext (congrArg Fin.val hij)
          exact Fin.ext (congrArg Fin.val (hginj _ _ hge))
        let y' : Fin (n + 1) := swapFin (f last) last y
        have hy'ne : y' ≠ last := by
          intro heq
          have hya : y = f last := by
            have h' := congrArg (swapFin (f last) last) heq
            simpa [y', swapFin_invol, swapFin] using h'
          exact hy hya
        let y'fin : Fin n := ⟨y'.val, val_lt_of_ne_last _ hy'ne⟩
        rcases fin_inj_surj g' hg'inj y'fin with ⟨x, hx⟩
        refine ⟨emb x, ?_⟩
        have hgx : g (emb x) = y' := Fin.ext (congrArg Fin.val hx)
        exact swapFin_inj (f last) last hgx

theorem fin_pigeonhole : ∀ {n : Nat} (f : Fin (n + 1) → Fin n),
    ∃ i j : Fin (n + 1), i.val < j.val ∧ f i = f j
  | 0, f => Fin.elim0 (f ⟨0, Nat.lt_succ_self 0⟩)
  | n + 1, f => by
      let last : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
      let emb : Fin (n + 1) → Fin (n + 2) := fun i =>
        ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      by_cases hex : ∃ i : Fin (n + 1), f (emb i) = f last
      · rcases hex with ⟨i, hi⟩
        exact ⟨emb i, last, i.isLt, hi⟩
      · let target : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
        let g : Fin (n + 1) → Fin n := fun i =>
          let v := swapFin (f last) target (f (emb i))
          have hne : v ≠ target := by
            intro heq
            have hfl : f (emb i) = f last := by
              have h' := congrArg (swapFin (f last) target) heq
              simpa [v, swapFin_invol, swapFin] using h'
            exact hex ⟨i, hfl⟩
          have hle : v.val ≤ n := Nat.le_of_lt_succ v.isLt
          have hv : v.val ≠ n := fun hv => hne (Fin.ext hv)
          ⟨v.val, by omega⟩
        rcases fin_pigeonhole g with ⟨i, j, hlt, heq⟩
        have hv : swapFin (f last) target (f (emb i)) =
            swapFin (f last) target (f (emb j)) :=
          Fin.ext (congrArg Fin.val heq)
        exact ⟨emb i, emb j, hlt, swapFin_inj (f last) target hv⟩

theorem fin_inj_pointwise_period {q : Nat} (ψ : Fin q → Fin q)
    (hinj : ∀ x y, ψ x = ψ y → x = y) (x : Fin q) :
    ∃ p, p > 0 ∧ iter ψ p x = x := by
  let seq : Fin (q + 1) → Fin q := fun i => iter ψ i.val x
  rcases fin_pigeonhole seq with ⟨i, j, hlt, heq⟩
  refine ⟨j.val - i.val, by omega, ?_⟩
  have hsplit : j.val = i.val + (j.val - i.val) := by omega
  have heq' : iter ψ i.val x = iter ψ i.val (iter ψ (j.val - i.val) x) := by
    have h₀ : iter ψ i.val x = iter ψ j.val x := heq
    rw [hsplit, iter_add] at h₀
    exact h₀
  exact (iter_inj_cancel hinj heq').symm

theorem fin_inj_finite_order {q : Nat} (ψ : Fin q → Fin q)
    (hinj : ∀ x y, ψ x = ψ y → x = y) :
    ∃ N, N > 0 ∧ ∀ x, iter ψ N x = x := by
  have haux : ∀ k : Nat, k ≤ q →
      ∃ N, N > 0 ∧ ∀ x : Fin q, x.val < k → iter ψ N x = x := by
    intro k
    induction k with
    | zero =>
        intro _
        exact ⟨1, by omega, fun x hx => False.elim (Nat.not_lt_zero _ hx)⟩
    | succ k ih =>
        intro hk
        rcases ih (Nat.le_of_succ_le hk) with ⟨N, hNpos, hN⟩
        let xk : Fin q := ⟨k, hk⟩
        rcases fin_inj_pointwise_period ψ hinj xk with ⟨p, hppos, hp⟩
        refine ⟨p * N, Nat.mul_pos hppos hNpos, ?_⟩
        intro x hx
        by_cases hlt : x.val < k
        · exact iter_mul_fixed ψ (hN x hlt) p
        · have hxeq : x = xk := Fin.ext (by omega)
          rw [hxeq, Nat.mul_comm]
          exact iter_mul_fixed ψ hp N
  rcases haux q (Nat.le_refl q) with ⟨N, hNpos, hN⟩
  exact ⟨N, hNpos, fun x => hN x x.isLt⟩

/-- Surjection from a subset of a finite carrier forces full domain and a
two-sided inverse. -/
theorem finite_subset_surj_bijective {q : Nat} (Y : Fin q → Prop)
    (ψ : (y : Fin q) → Y y → Fin q)
    (hsurj : ∀ z, ∃ y, ∃ hy : Y y, ψ y hy = z) :
    (∀ y, Y y) ∧
    ∃ ψinv : Fin q → Fin q,
      (∀ z, ∃ hz : Y (ψinv z), ψ (ψinv z) hz = z) ∧
      (∀ y (hy : Y y), ψinv (ψ y hy) = y) := by
  let ψinv : Fin q → Fin q := fun z => Classical.choose (hsurj z)
  have hspec : ∀ z, ∃ hz : Y (ψinv z), ψ (ψinv z) hz = z :=
    fun z => Classical.choose_spec (hsurj z)
  have hinv_inj : ∀ z₁ z₂, ψinv z₁ = ψinv z₂ → z₁ = z₂ := by
    intro z₁ z₂ heq
    rcases hspec z₁ with ⟨_, e₁⟩
    rcases hspec z₂ with ⟨_, e₂⟩
    rw [← e₁, ← e₂, heq]
  have hinv_surj : ∀ y, ∃ z, ψinv z = y := fin_inj_surj ψinv hinv_inj
  have hY : ∀ y, Y y := by
    intro y
    rcases hinv_surj y with ⟨z, hz⟩
    rcases hspec z with ⟨hzY, _⟩
    rwa [hz] at hzY
  refine ⟨hY, ψinv, hspec, ?_⟩
  intro y hy
  rcases hinv_surj y with ⟨z, hz⟩
  have hyval : ψ y hy = z := by
    rcases hspec z with ⟨_, hzeq⟩
    rwa [← hz] at hzeq
  calc
    ψinv (ψ y hy) = ψinv z := congrArg ψinv hyval
    _ = y := hz

/-- An abstract infinite counterexample to closure rigidity: an injective
self-map may preserve an infinite closed family strictly. -/
theorem infinite_closure_boundary :
    ∃ (Φ : Nat → Nat) (M : Nat → Prop),
      (∀ x y, Φ x = Φ y → x = y) ∧
      (∀ m, M m → M (Φ m)) ∧
      (∃ u, M (Φ u) ∧ ¬ M u) := by
  refine ⟨fun n => 2 * n, fun n => n % 2 = 0, ?_, ?_, ?_⟩
  · intro x y h
    omega
  · intro m hm
    simp [Nat.mul_mod]
  · refine ⟨1, by decide, by decide⟩

/-!
## Complete finite unary retraction theorem
-/

section FiniteUnary

variable {X C O : Type}

/-- Constructive finite-quotient interface.  A partition-refinement
implementation must prove exactly these fields, including exact reachability
and coarsest observational equality. -/
structure FinQuot (step : C → X → X) (obs : X → O)
    (A : X → Prop) (q : Nat) where
  proj : X → Fin q
  rep : Fin q → X
  rep_reach : ∀ i, Reach step A (rep i)
  proj_rep : ∀ i, proj (rep i) = i
  proj_eq_iff : ∀ x y, Reach step A x → Reach step A y →
    (proj x = proj y ↔ obsEq step obs x y)

def qAct {step : C → X → X} {obs : X → O} {A : X → Prop} {q : Nat}
    (Q : FinQuot step obs A q) (k : C) : Fin q → Fin q :=
  fun i => Q.proj (step k (Q.rep i))

def qRun {step : C → X → X} {obs : X → O} {A : X → Prop} {q : Nat}
    (Q : FinQuot step obs A q) (w : List C) : Fin q → Fin q :=
  fun i => Q.proj (run step w (Q.rep i))

theorem qRun_proj {step : C → X → X} {obs : X → O} {A : X → Prop} {q : Nat}
    (Q : FinQuot step obs A q) (w : List C) {x : X} (hx : Reach step A x) :
    qRun Q w (Q.proj x) = Q.proj (run step w x) := by
  unfold qRun
  have hrep : obsEq step obs (Q.rep (Q.proj x)) x :=
    (Q.proj_eq_iff _ _ (Q.rep_reach _) hx).mp (Q.proj_rep _)
  exact (Q.proj_eq_iff _ _
    (reach_run (Q.rep_reach _) w) (reach_run hx w)).mpr
    (obsEq_run step obs w hrep)

theorem qRun_append {step : C → X → X} {obs : X → O} {A : X → Prop} {q : Nat}
    (Q : FinQuot step obs A q) (u v : List C) (i : Fin q) :
    qRun Q (u ++ v) i = qRun Q v (qRun Q u i) := by
  unfold qRun
  rw [run_append]
  exact (qRun_proj Q v (reach_run (Q.rep_reach i) u)).symm

def conj {q : Nat} (ψ ψinv : Fin q → Fin q)
    (f : Fin q → Fin q) : Fin q → Fin q :=
  fun x => ψinv (f (ψ x))

theorem conj_inj {q : Nat} (ψ ψinv : Fin q → Fin q)
    (hLR : ∀ x, ψ (ψinv x) = x) {f g : Fin q → Fin q}
    (h : conj ψ ψinv f = conj ψ ψinv g) : f = g := by
  funext x
  have hx := congrArg ψ (congrFun h (ψinv x))
  simpa [conj, hLR] using hx

theorem iter_conj {q : Nat} (ψ ψinv : Fin q → Fin q) :
    ∀ n f x, iter (conj ψ ψinv) n f x =
      iter ψinv n (f (iter ψ n x))
  | 0, _, _ => rfl
  | n + 1, f, x => by
      simp [iter, conj, iter_conj ψ ψinv n f (ψ x)]

/-- Demand preservation itself constructs the observational surjection;
finite rigidity then makes it a bijection. -/
theorem build_intertwine_of_suff {step : C → X → X} {obs : X → O}
    {A : X → Prop} {q : Nat}
    (Q : FinQuot step obs A q) (ρ : C → List C)
    (hsuff : Suff step obs A ρ) :
    ∃ ψ ψinv : Fin q → Fin q,
      (∀ z, ψ (ψinv z) = z) ∧
      (∀ y, ψinv (ψ y) = y) ∧
      (∀ k, conj ψ ψinv (qAct Q k) = qRun Q (ρ k)) := by
  have well_defined : ∀ a₁, A a₁ → ∀ a₂, A a₂ → ∀ w₁ w₂,
      obsEq step obs (run step (tr ρ w₁) a₁) (run step (tr ρ w₂) a₂) →
      obsEq step obs (run step w₁ a₁) (run step w₂ a₂) := by
    intro a₁ ha₁ a₂ ha₂ w₁ w₂ heq u
    have h₁ := hsuff a₁ ha₁ (w₁ ++ u)
    have h₂ := hsuff a₂ ha₂ (w₂ ++ u)
    have h₃ := heq (tr ρ u)
    simpa [run_append, tr_append] using h₁.trans (h₃.trans h₂.symm)
  let Y : Fin q → Prop := fun y =>
    ∃ a, A a ∧ ∃ w, Q.proj (run step (tr ρ w) a) = y
  let ψsub : (y : Fin q) → Y y → Fin q := fun y hy =>
    let a := Classical.choose hy
    let w := Classical.choose (Classical.choose_spec hy).2
    Q.proj (run step w a)
  have hψval : ∀ y (hy : Y y) a (ha : A a) w,
      Q.proj (run step (tr ρ w) a) = y →
      ψsub y hy = Q.proj (run step w a) := by
    intro y hy a ha w hw
    let a₀ := Classical.choose hy
    let w₀ := Classical.choose (Classical.choose_spec hy).2
    have ha₀ : A a₀ := (Classical.choose_spec hy).1
    have hw₀ : Q.proj (run step (tr ρ w₀) a₀) = y :=
      Classical.choose_spec (Classical.choose_spec hy).2
    have heq : obsEq step obs
        (run step (tr ρ w₀) a₀) (run step (tr ρ w) a) :=
      (Q.proj_eq_iff _ _
        ⟨a₀, ha₀, tr ρ w₀, rfl⟩ ⟨a, ha, tr ρ w, rfl⟩).mp
        (hw₀.trans hw.symm)
    have horig := well_defined a₀ ha₀ a ha w₀ w heq
    exact (Q.proj_eq_iff _ _
      ⟨a₀, ha₀, w₀, rfl⟩ ⟨a, ha, w, rfl⟩).mpr horig
  have hsurj : ∀ z, ∃ y, ∃ hy : Y y, ψsub y hy = z := by
    intro z
    rcases Q.rep_reach z with ⟨a, ha, w, hw⟩
    let y := Q.proj (run step (tr ρ w) a)
    have hy : Y y := ⟨a, ha, w, rfl⟩
    refine ⟨y, hy, ?_⟩
    rw [hψval y hy a ha w rfl, hw, Q.proj_rep]
  rcases finite_subset_surj_bijective Y ψsub hsurj with
    ⟨hY, ψinv, hLRsub, hRLsub⟩
  let ψ : Fin q → Fin q := fun y => ψsub y (hY y)
  have hLR : ∀ z, ψ (ψinv z) = z := by
    intro z
    rcases hLRsub z with ⟨_, hz⟩
    exact hz
  have hRL : ∀ y, ψinv (ψ y) = y := fun y => hRLsub y (hY y)
  refine ⟨ψ, ψinv, hLR, hRL, ?_⟩
  intro k
  funext i
  rcases hY i with ⟨a, ha, w, hw⟩
  have hψi : ψ i = Q.proj (run step w a) := hψval i (hY i) a ha w hw
  have hLHS : qAct Q k (ψ i) = Q.proj (run step (w ++ [k]) a) := by
    rw [hψi]
    have hq : qAct Q k (Q.proj (run step w a)) =
        qRun Q [k] (Q.proj (run step w a)) := rfl
    rw [hq, qRun_proj Q [k] ⟨a, ha, w, rfl⟩, run_append]
    rfl
  have hRHS : qRun Q (ρ k) i = Q.proj (run step (tr ρ (w ++ [k])) a) := by
    rw [← hw, qRun_proj Q (ρ k) ⟨a, ha, tr ρ w, rfl⟩,
      tr_append, run_append]
    simp [tr]
  have hψrhs : ψ (qRun Q (ρ k) i) = Q.proj (run step (w ++ [k]) a) :=
    hψval _ (hY _) a ha (w ++ [k]) hRHS.symm
  unfold conj
  rw [hLHS, ← hψrhs, hRL]

/-- Arbitrary finite demand-preserving recoding forces every original
constructor action into the admitted retained closure. -/
theorem arbitrary_suff_implies_quotientRealizable
    {step : C → X → X} {obs : X → O} {A : X → Prop} {q : Nat}
    (Q : FinQuot step obs A q) (allowEmpty : Bool) (S : C → Prop)
    (ρ : C → List C)
    (hvalid : ValidTranslation allowEmpty S ρ)
    (hsuff : Suff step obs A ρ) :
    ∀ k, ∃ w, WordIn S w ∧ AdmittedWord allowEmpty w ∧
      qRun Q w = qAct Q k := by
  rcases build_intertwine_of_suff Q ρ hsuff with ⟨ψ, ψinv, hLR, hRL, hint⟩
  let M : (Fin q → Fin q) → Prop := fun f =>
    ∃ w, WordIn S w ∧ AdmittedWord allowEmpty w ∧ qRun Q w = f
  have hint_word : ∀ w, conj ψ ψinv (qRun Q w) = qRun Q (tr ρ w) := by
    intro w
    induction w with
    | nil =>
        funext i
        have h₁ : qRun Q [] (ψ i) = ψ i := Q.proj_rep _
        have h₂ : qRun Q [] i = i := Q.proj_rep _
        simp [tr, conj, h₁, h₂, hRL]
    | cons k w ih =>
        funext i
        have h₁ : qRun Q (k :: w) (ψ i) =
            qRun Q w (qAct Q k (ψ i)) := by
          simpa [qRun, qAct, List.singleton_append] using
            qRun_append Q [k] w (ψ i)
        have h₂ : conj ψ ψinv (qRun Q (k :: w)) i =
            conj ψ ψinv (qRun Q w) (conj ψ ψinv (qAct Q k) i) := by
          simp [conj, h₁, hLR]
        rw [h₂, ih, hint k]
        simpa [tr] using (qRun_append Q (ρ k) (tr ρ w) i).symm
  have hclosed : ∀ f, M f → M (conj ψ ψinv f) := by
    rintro f ⟨w, hwS, hwA, rfl⟩
    rw [hint_word w]
    exact ⟨tr ρ w, tr_wordIn hvalid.1 w,
      tr_admittedWord hvalid.2 w hwA, rfl⟩
  have hψinj : ∀ x y, ψ x = ψ y → x = y := by
    intro x y h
    have hi := congrArg ψinv h
    simpa [hRL] using hi
  have hψinvinj : ∀ x y, ψinv x = ψinv y → x = y := by
    intro x y h
    rw [← hLR x, ← hLR y, h]
  rcases fin_inj_finite_order ψ hψinj with ⟨N, hNpos, hN⟩
  rcases fin_inj_finite_order ψinv hψinvinj with ⟨K, hKpos, hK⟩
  let T := N * K
  have hNT : ∀ x, iter ψ T x = x := iter_mul_fixed ψ hN K
  have hKT : ∀ x, iter ψinv T x = x := by
    dsimp [T]
    rw [Nat.mul_comm]
    exact iter_mul_fixed ψinv hK N
  have hord : ∃ T, T > 0 ∧ ∀ f, iter (conj ψ ψinv) T f = f := by
    refine ⟨T, Nat.mul_pos hNpos hKpos, ?_⟩
    intro f
    funext x
    rw [iter_conj, hNT, hKT]
  intro k
  have hin : M (conj ψ ψinv (qAct Q k)) := by
    rw [hint k]
    exact ⟨ρ k, hvalid.1 k, hvalid.2 k, rfl⟩
  have hout := membership_recovery_of_finite_order
    (conj ψ ψinv) M (fun _ _ h => conj_inj ψ ψinv hLR h)
    hclosed hord _ hin
  exact hout

/-- Realizability constructs an idempotent structural retraction. -/
theorem quotientRealizable_structural_retraction
    {step : C → X → X} {obs : X → O} {A : X → Prop}
    (allowEmpty : Bool) (S : C → Prop)
    (hreal : ∀ k, ∃ w, WordIn S w ∧ AdmittedWord allowEmpty w ∧
      ∀ x, Reach step A x → obsEq step obs (step k x) (run step w x)) :
    ∃ ρ, Retraction allowEmpty S ρ ∧ Suff step obs A ρ ∧
      (∀ w, tr ρ (tr ρ w) = tr ρ w) := by
  classical
  let ρ : C → List C := fun k =>
    if S k then [k] else Classical.choose (hreal k)
  have hret : Retraction allowEmpty S ρ := by
    refine ⟨?_, ?_⟩
    · constructor
      · intro k
        dsimp [ρ]
        by_cases hk : S k
        · simp [hk, WordIn]
        · simp only [hk, ite_false]
          exact (Classical.choose_spec (hreal k)).1
      · intro k
        dsimp [ρ]
        by_cases hk : S k
        · simp [hk, AdmittedWord]
        · simp only [hk, ite_false]
          exact (Classical.choose_spec (hreal k)).2.1
    · intro s hs
      simp [ρ, hs]
  have hreal' : ∀ k x, Reach step A x →
      obsEq step obs (step k x) (run step (ρ k) x) := by
    intro k x hx
    dsimp [ρ]
    by_cases hk : S k
    · simp [hk, run]
      exact obsEq_refl step obs _
    · simp only [hk, ite_false]
      exact (Classical.choose_spec (hreal k)).2.2 x hx
  exact ⟨ρ, hret, quotientRealizable_suff step obs A ρ hreal',
    retraction_idempotent hret⟩

/-- The three finite contracts have the same sufficient signatures. -/
theorem finite_contractA_iff_contractB
    {step : C → X → X} {obs : X → O} {A : X → Prop} {q : Nat}
    (Q : FinQuot step obs A q) (allowEmpty : Bool) (S : C → Prop) :
    ContractA step obs allowEmpty S A ↔
      ContractB step obs allowEmpty S A := by
  constructor
  · rintro ⟨ρ, hvalid, hsuff⟩
    have hreal := arbitrary_suff_implies_quotientRealizable
      Q allowEmpty S ρ hvalid hsuff
    have hreal' : ∀ k, ∃ w, WordIn S w ∧ AdmittedWord allowEmpty w ∧
        ∀ x, Reach step A x →
          obsEq step obs (step k x) (run step w x) := by
      intro k
      rcases hreal k with ⟨w, hwS, hwA, hq⟩
      refine ⟨w, hwS, hwA, ?_⟩
      intro x hx
      have hr : Q.proj (run step w x) = Q.proj (step k x) := by
        rw [← qRun_proj Q w hx, hq]
        rfl
      exact (Q.proj_eq_iff _ _ (reach_run hx w) (reach_step hx k)).mp hr
    exact quotientRealizable_structural_retraction allowEmpty S hreal'
  · exact contractB_to_contractA

/-- Independently checkable finite closed-cover certificate. -/
structure QCover {step : C → X → X} {obs : X → O} {A : X → Prop} {q : Nat}
    (Q : FinQuot step obs A q) (allowEmpty : Bool) (S : C → Prop)
    (M : (Fin q → Fin q) → Prop) : Prop where
  has_id : allowEmpty = true → M (qRun Q [])
  has_gen : ∀ s, S s → M (qRun Q [s])
  closed : ∀ u v, M (qRun Q u) → M (qRun Q v) → M (qRun Q (u ++ v))

theorem qCover_word {step : C → X → X} {obs : X → O} {A : X → Prop} {q : Nat}
    {Q : FinQuot step obs A q} {allowEmpty : Bool} {S : C → Prop}
    {M : (Fin q → Fin q) → Prop}
    (hc : QCover Q allowEmpty S M) :
    ∀ w, WordIn S w → AdmittedWord allowEmpty w → M (qRun Q w) := by
  intro w
  induction w with
  | nil =>
      intro _ ha
      cases allowEmpty with
      | true => exact hc.has_id rfl
      | false =>
          rcases ha with h | h
          · cases h
          · exact False.elim (h rfl)
  | cons k w ih =>
      intro hw ha
      have hk : S k := hw k (by simp)
      have hw' : WordIn S w := by
        intro q hq
        exact hw q (by simp [hq])
      cases w with
      | nil => exact hc.has_gen k hk
      | cons j v =>
          have hprev := ih hw' (Or.inr (by simp))
          exact hc.closed [k] (j :: v) (hc.has_gen k hk) hprev

/-- A missing action in a checked closed cover refutes arbitrary recoding,
not just structural retraction. -/
theorem qCover_refutes_contractA {step : C → X → X} {obs : X → O}
    {A : X → Prop} {q : Nat}
    (Q : FinQuot step obs A q) (allowEmpty : Bool) (S : C → Prop)
    (M : (Fin q → Fin q) → Prop)
    (hc : QCover Q allowEmpty S M) (k : C)
    (hmiss : qAct Q k ∉ M) :
    ¬ ContractA step obs allowEmpty S A := by
  rintro ⟨ρ, hvalid, hsuff⟩
  rcases arbitrary_suff_implies_quotientRealizable
    Q allowEmpty S ρ hvalid hsuff k with ⟨w, hwS, hwA, hq⟩
  have hin : M (qRun Q w) := qCover_word hc w hwS hwA
  rw [hq] at hin
  exact hmiss hin

end FiniteUnary

/-!
## Multi-arity terms, substitution, and exact elimination
-/

section Terms

variable {X C : Type}

inductive Term (C : Type) (ar : C → Nat) (r : Nat) where
  | var : Fin r → Term C ar r
  | app : (k : C) → (Fin (ar k) → Term C ar r) → Term C ar r

def evalTerm {ar : C → Nat} {r : Nat}
    (sem : (k : C) → (Fin (ar k) → X) → X)
    (env : Fin r → X) : Term C ar r → X
  | Term.var i => env i
  | Term.app k args => sem k (fun i => evalTerm sem env (args i))

def substTerm {ar : C → Nat} {r m : Nat}
    (σ : Fin r → Term C ar m) : Term C ar r → Term C ar m
  | Term.var i => σ i
  | Term.app k args => Term.app k (fun i => substTerm σ (args i))

theorem eval_substTerm {ar : C → Nat} {r m : Nat}
    (sem : (k : C) → (Fin (ar k) → X) → X)
    (env : Fin m → X) (σ : Fin r → Term C ar m) (t : Term C ar r) :
    evalTerm sem env (substTerm σ t) =
      evalTerm sem (fun i => evalTerm sem env (σ i)) t := by
  induction t with
  | var i => rfl
  | app k args ih =>
      simp only [substTerm, evalTerm]
      congr
      funext i
      exact ih i

def trTerm {ar : C → Nat} {r : Nat}
    (ρ : (k : C) → Term C ar (ar k)) : Term C ar r → Term C ar r
  | Term.var i => Term.var i
  | Term.app k args => substTerm (fun i => trTerm ρ (args i)) (ρ k)

/-- Exact constructor realization suffices for exact compositional elimination. -/
theorem exact_term_elimination {ar : C → Nat} {r : Nat}
    (sem : (k : C) → (Fin (ar k) → X) → X)
    (ρ : (k : C) → Term C ar (ar k))
    (hreal : ∀ k (env : Fin (ar k) → X), evalTerm sem env (ρ k) = sem k env)
    (env : Fin r → X) (t : Term C ar r) :
    evalTerm sem env (trTerm ρ t) = evalTerm sem env t := by
  induction t with
  | var i => rfl
  | app k args ih =>
      simp only [trTerm, evalTerm]
      rw [eval_substTerm, hreal]
      congr
      funext i
      exact ih i

/-- Admitted terms carry both semantic operations and grammar state. -/
inductive AdmittedTerm {G : Type} {ar : C → Nat} {r : Nat}
    (S : C → Prop)
    (varG : Fin r → G)
    (compOK : (k : C) → (Fin (ar k) → G) → Prop)
    (compG : (k : C) → (Fin (ar k) → G) → G) :
    Term C ar r → G → Prop where
  | var (i : Fin r) : AdmittedTerm S varG compOK compG (Term.var i) (varG i)
  | app (k : C) (hk : S k)
      (args : Fin (ar k) → Term C ar r) (gs : Fin (ar k) → G)
      (hargs : ∀ i, AdmittedTerm S varG compOK compG (args i) (gs i))
      (hok : compOK k gs) :
      AdmittedTerm S varG compOK compG (Term.app k args) (compG k gs)

/-- Closure modulo a dominance preorder is sufficient for negative
certificates; exact saturation closure is the special case `Dom = Eq`. -/
theorem dominance_cover_sound {G : Type} {ar : C → Nat} {r : Nat}
    (sem : (k : C) → (Fin (ar k) → X) → X)
    (S : C → Prop)
    (varG : Fin r → G)
    (compOK : (k : C) → (Fin (ar k) → G) → Prop)
    (compG : (k : C) → (Fin (ar k) → G) → G)
    (Dom : G → G → Prop)
    (htrans : ∀ a b c, Dom a b → Dom b c → Dom a c)
    (hOK : ∀ k (gs₁ gs₂ : Fin (ar k) → G),
      (∀ i, Dom (gs₁ i) (gs₂ i)) → compOK k gs₂ → compOK k gs₁)
    (hG : ∀ k (gs₁ gs₂ : Fin (ar k) → G),
      (∀ i, Dom (gs₁ i) (gs₂ i)) → compOK k gs₂ →
        Dom (compG k gs₁) (compG k gs₂))
    (Cover : ((Fin r → X) → X) → G → Prop)
    (hBase : ∀ i, ∃ g, Cover (fun env => env i) g ∧ Dom g (varG i))
    (hClosed : ∀ k, S k → ∀ (fs : Fin (ar k) → (Fin r → X) → X)
      (gs : Fin (ar k) → G),
      (∀ i, Cover (fs i) (gs i)) → compOK k gs →
      ∃ g', Cover (fun env => sem k (fun i => fs i env)) g' ∧
        Dom g' (compG k gs)) :
    ∀ t g, AdmittedTerm S varG compOK compG t g →
      ∃ g', Cover (fun env => evalTerm sem env t) g' ∧ Dom g' g := by
  intro t g ht
  induction ht with
  | var i => exact hBase i
  | app k hk args gs _ hok ih =>
      let gs' : Fin (ar k) → G := fun i => Classical.choose (ih i)
      have hcov : ∀ i, Cover (fun env => evalTerm sem env (args i)) (gs' i) :=
        fun i => (Classical.choose_spec (ih i)).1
      have hdom : ∀ i, Dom (gs' i) (gs i) :=
        fun i => (Classical.choose_spec (ih i)).2
      have hok' : compOK k gs' := hOK k gs' gs hdom hok
      rcases hClosed k hk (fun i env => evalTerm sem env (args i)) gs'
        hcov hok' with ⟨g', hg'c, hg'd⟩
      exact ⟨g', hg'c, htrans _ _ _ hg'd (hG k gs' gs hdom hok)⟩

theorem dominance_cover_impossibility {G : Type} {ar : C → Nat} {r : Nat}
    (sem : (k : C) → (Fin (ar k) → X) → X)
    (S : C → Prop)
    (varG : Fin r → G)
    (compOK : (k : C) → (Fin (ar k) → G) → Prop)
    (compG : (k : C) → (Fin (ar k) → G) → G)
    (Dom : G → G → Prop) (Accepted : G → Prop)
    (htrans : ∀ a b c, Dom a b → Dom b c → Dom a c)
    (hOK : ∀ k (gs₁ gs₂ : Fin (ar k) → G),
      (∀ i, Dom (gs₁ i) (gs₂ i)) → compOK k gs₂ → compOK k gs₁)
    (hG : ∀ k (gs₁ gs₂ : Fin (ar k) → G),
      (∀ i, Dom (gs₁ i) (gs₂ i)) → compOK k gs₂ →
        Dom (compG k gs₁) (compG k gs₂))
    (hAcc : ∀ g₁ g₂, Dom g₁ g₂ → Accepted g₂ → Accepted g₁)
    (Cover : ((Fin r → X) → X) → G → Prop)
    (hBase : ∀ i, ∃ g, Cover (fun env => env i) g ∧ Dom g (varG i))
    (hClosed : ∀ k, S k → ∀ (fs : Fin (ar k) → (Fin r → X) → X)
      (gs : Fin (ar k) → G),
      (∀ i, Cover (fs i) (gs i)) → compOK k gs →
      ∃ g', Cover (fun env => sem k (fun i => fs i env)) g' ∧
        Dom g' (compG k gs))
    (target : (Fin r → X) → X)
    (hmiss : ∀ g, Cover target g → ¬ Accepted g) :
    ¬ ∃ t g, AdmittedTerm S varG compOK compG t g ∧
      Accepted g ∧ (fun env => evalTerm sem env t) = target := by
  rintro ⟨t, g, ht, hacc, heq⟩
  rcases dominance_cover_sound sem S varG compOK compG Dom
    htrans hOK hG Cover hBase hClosed t g ht with ⟨g', hcov, hdom⟩
  rw [heq] at hcov
  exact hmiss g' hcov (hAcc g' g hdom hacc)

end Terms

/-!
## Grammar-state dominance: weakest metadata for the established fragments
-/

def Mask (r : Nat) := Fin r → Bool

def maskLe {r : Nat} (g h : Mask r) : Prop :=
  ∀ i, g i = true → h i = true

def maskUnion {r : Nat} (g h : Mask r) : Mask r :=
  fun i => g i || h i

def maskDisjoint {r : Nat} (g h : Mask r) : Prop :=
  ∀ i, ¬ (g i = true ∧ h i = true)

def maskFull {r : Nat} (g : Mask r) : Prop :=
  ∀ i, g i = true

/-- Affine grammar needs only support masks and disjointness.  A smaller
support dominates a larger one for existential future realizability. -/
theorem affine_downward_dominance {r : Nat} {g₁ g₂ h : Mask r}
    (hdom : maskLe g₁ g₂) (hd : maskDisjoint g₂ h) :
    maskDisjoint g₁ h := by
  intro i ⟨hg, hh⟩
  exact hd i ⟨hdom i hg, hh⟩

theorem affine_union_monotone {r : Nat} {g₁ g₂ h₁ h₂ : Mask r}
    (hg : maskLe g₁ g₂) (hh : maskLe h₁ h₂) :
    maskLe (maskUnion g₁ h₁) (maskUnion g₂ h₂) := by
  intro i hi
  simp [maskUnion] at hi ⊢
  rcases hi with hi | hi
  · exact Or.inl (hg i hi)
  · exact Or.inr (hh i hi)

/-- Non-erasing grammar reverses dominance: larger support is stronger for
the final full-support acceptance demand. -/
theorem nonErasing_upward_dominance {r : Nat} {g₁ g₂ h : Mask r}
    (hdom : maskLe g₂ g₁) (hf : maskFull (maskUnion g₂ h)) :
    maskFull (maskUnion g₁ h) := by
  intro i
  have hi := hf i
  simp [maskUnion] at hi ⊢
  rcases hi with hi | hi
  · exact Or.inl (hdom i hi)
  · exact Or.inr hi

/-- Unrestricted grammar needs no usage metadata.  Linear and non-erasing
final acceptance needs the full support mask; affine acceptance needs none.
Unbounded exact multiplicities are deliberately not represented here. -/

/-!
## Structural classification and conservative unresolved information
-/

section Classification

variable {C : Type}

def Sub (S T : List C) : Prop := ∀ x, x ∈ S → x ∈ T
def Proper (S T : List C) : Prop := Sub S T ∧ ¬ Sub T S

def Least (Good : List C → Prop) (L : List C) : Prop :=
  Good L ∧ ∀ S, Good S → Sub L S

def Minimal (Good : List C → Prop) (L : List C) : Prop :=
  Good L ∧ ∀ S, Good S → Sub S L → Sub L S

def MinimumCost (Good : List C → Prop) (cost : List C → Nat)
    (L : List C) : Prop :=
  Good L ∧ ∀ S, Good S → cost L ≤ cost S

theorem least_unique {Good : List C → Prop} {L₁ L₂ : List C}
    (h₁ : Least Good L₁) (h₂ : Least Good L₂) :
    Sub L₁ L₂ ∧ Sub L₂ L₁ :=
  ⟨h₁.2 L₂ h₂.1, h₂.2 L₁ h₁.1⟩

structure Evidence (C : Type) where
  candidates : List (List C)
  sufficient : List (List C)
  insufficient : List (List C)
  unresolved : List (List C)
  complete : ∀ S, S ∈ candidates →
    S ∈ sufficient ∨ S ∈ insufficient ∨ S ∈ unresolved

namespace Evidence

variable (E : Evidence C)

def Possible (S : List C) : Prop := S ∈ E.sufficient ∨ S ∈ E.unresolved

def Completion (F : List C → Prop) : Prop :=
  (∀ S, S ∈ E.sufficient → F S) ∧
  (∀ S, F S → E.Possible S) ∧
  (∀ S, S ∈ E.insufficient → ¬ F S)

/-- Potential minima contain every minimum of every completion. -/
def PotentialMinimal (S : List C) : Prop :=
  E.Possible S ∧ ∀ T, T ∈ E.sufficient → ¬ Proper T S

theorem minimal_mem_potentialMinimal {F : List C → Prop}
    (hF : E.Completion F) {M : List C}
    (hM : Minimal F M) : E.PotentialMinimal M := by
  refine ⟨hF.2.1 M hM.1, ?_⟩
  intro T hT hproper
  have hFT : F T := hF.1 T hT
  have hback := hM.2 T hFT hproper.1
  exact hproper.2 hback

theorem certified_indispensable_sound {F : List C → Prop}
    (hF : E.Completion F) (k : C)
    (hk : ∀ S, E.Possible S → k ∈ S) :
    ∀ S, F S → k ∈ S := by
  intro S hS
  exact hk S (hF.2.1 S hS)

theorem certified_least_sound {F : List C → Prop}
    (hF : E.Completion F) {L : List C}
    (hLsuff : L ∈ E.sufficient)
    (hL : ∀ S, E.Possible S → Sub L S) :
    Least F L := by
  refine ⟨hF.1 L hLsuff, ?_⟩
  intro S hS
  exact hL S (hF.2.1 S hS)

/-- A minimality certificate checks every admissible proper subset, not only
single-constructor deletions. -/
theorem certified_minimal_sound {F : List C → Prop}
    (hF : E.Completion F) {L : List C}
    (hLsuff : L ∈ E.sufficient)
    (hsmall : ∀ T, T ∈ E.candidates → Proper T L → T ∈ E.insufficient) :
    Minimal F L := by
  refine ⟨hF.1 L hLsuff, ?_⟩
  intro T hT hsub
  by_cases hTL : Sub L T
  · exact hTL
  · exfalso
    have hproper : Proper T L := ⟨hsub, hTL⟩
    have hpossible := hF.2.1 T hT
    have hins : T ∈ E.insufficient := by
      by_cases hc : T ∈ E.candidates
      · exact hsmall T hc hproper
      · rcases hpossible with hs | hu
        · exact False.elim (hproper.2 hsub)
        · exact False.elim (hproper.2 hsub)
    exact hF.2.2 T hins hT

end Evidence

end Classification

/-!
## The five-state demand-relative countermodel
-/

namespace Five

inductive C : Type where | c | a | b | r deriving DecidableEq, Repr
inductive St : Type where | s0 | s1 | s2 | s3 | s4 deriving DecidableEq, Repr

open C St

def step : C → St → St
  | c, s0 => s3 | c, s1 => s2 | c, s2 => s2 | c, s3 => s3 | c, s4 => s4
  | a, s0 => s0 | a, s1 => s1 | a, s2 => s3 | a, s3 => s3 | a, s4 => s4
  | b, s0 => s0 | b, s1 => s1 | b, s2 => s3 | b, s3 => s3 | b, s4 => s0
  | r, x => x

def obs : St → Bool
  | s3 => true
  | _ => false

def A : St → Prop
  | s0 | s1 => True
  | _ => False

def S_CA : C → Prop
  | c | a => True
  | _ => False

def S_CB : C → Prop
  | c | b => True
  | _ => False

def rhoA : C → List C
  | c => [c] | a => [a] | b => [a] | r => []

def rhoB : C → List C
  | c => [c] | a => [b] | b => [b] | r => []

def Good (x y : St) : Prop := x = y ∧ x ≠ s4

theorem good_init (x : St) (hx : A x) : Good x x := by
  cases x <;> simp_all [A, Good]

theorem good_obs (x y : St) (h : Good x y) : obs x = obs y := by
  rcases h with ⟨rfl, _⟩
  rfl

theorem good_next_A (x y : St) (k : C) :
    Good x y → Good (step k x) (run step (rhoA k) y) := by
  rintro ⟨rfl, hx⟩
  cases k <;> cases x <;> simp_all [Good, step, rhoA, run]

theorem good_next_B (x y : St) (k : C) :
    Good x y → Good (step k x) (run step (rhoB k) y) := by
  rintro ⟨rfl, hx⟩
  cases k <;> cases x <;> simp_all [Good, step, rhoB, run]

theorem valid_rhoA : ValidTranslation true S_CA rhoA := by
  constructor
  · intro k q hq
    cases k <;> simp [rhoA, S_CA] at hq ⊢
  · intro k
    exact Or.inl rfl

theorem valid_rhoB : ValidTranslation true S_CB rhoB := by
  constructor
  · intro k q hq
    cases k <;> simp [rhoB, S_CB] at hq ⊢
  · intro k
    exact Or.inl rfl

theorem sufficient_CA : ContractA step obs true S_CA A := by
  refine ⟨rhoA, valid_rhoA, ?_⟩
  exact safe_sound step obs A rhoA Good
    ⟨good_init, good_next_A, good_obs⟩

theorem sufficient_CB : ContractA step obs true S_CB A := by
  refine ⟨rhoB, valid_rhoB, ?_⟩
  exact safe_sound step obs A rhoB Good
    ⟨good_init, good_next_B, good_obs⟩

/-- Every sufficient signature contains `c` and at least one of `a`, `b`. -/
theorem necessary {S : C → Prop}
    (hS : ContractA step obs true S A) :
    c ∈ S ∧ (a ∈ S ∨ b ∈ S) := by
  have hc : c ∈ S := by
    by_contra hnc
    have hno : ¬ ContractA step obs true S A :=
      run_obstruction_sound step obs true S A
        (fun y => y = s0) s0 (by simp [A]) rfl
        (by
          intro y k hy hk
          subst y
          cases k <;> simp_all [step])
        true
        (by intro y hy; subst y; decide)
        [c] (by decide)
    exact hno hS
  have hab : a ∈ S ∨ b ∈ S := by
    by_contra hn
    have ha : a ∉ S := by intro ha; exact hn (Or.inl ha)
    have hb : b ∉ S := by intro hb; exact hn (Or.inr hb)
    have hno : ¬ ContractA step obs true S A :=
      run_obstruction_sound step obs true S A
        (fun y => y = s1 ∨ y = s2) s1 (by simp [A]) (Or.inl rfl)
        (by
          intro y k hy hk
          cases k <;> simp_all [step])
        true
        (by intro y hy; rcases hy with rfl | rfl <;> decide)
        [c, a] (by decide)
    exact hno hS
  exact ⟨hc, hab⟩

theorem insufficient_C : ¬ ContractA step obs true (fun k => k = c) A := by
  intro h
  rcases necessary h with ⟨_, ha | hb⟩
  · exact Bool.noConfusion (ha rfl)
  · exact Bool.noConfusion (hb rfl)

/-- Two incomparable inclusion-minimal sufficient signatures; the
indispensable core is not itself sufficient. -/
theorem minimal_family :
    ContractA step obs true S_CA A ∧
    ContractA step obs true S_CB A ∧
    ¬ ContractA step obs true (fun k => k = c) A ∧
    (∀ S, ContractA step obs true S A →
      (c ∈ S ∧ a ∈ S) ∨ (c ∈ S ∧ b ∈ S)) := by
  refine ⟨sufficient_CA, sufficient_CB, insufficient_C, ?_⟩
  intro S hS
  rcases necessary hS with ⟨hc, ha | hb⟩
  · exact Or.inl ⟨hc, ha⟩
  · exact Or.inr ⟨hc, hb⟩

theorem no_least :
    ¬ ∃ L, Least (ContractA step obs true · A) L := by
  rintro ⟨L, hL, hleast⟩
  have hc := necessary hL
  have hca : Sub L S_CA := hleast S_CA sufficient_CA
  have hcb : Sub L S_CB := hleast S_CB sufficient_CB
  rcases hc.2 with ha | hb
  · have := hcb a ha
    cases this
  · have := hca b hb
    cases this

/-- The same `b` that is an alternative under the goal demand becomes
indispensable under exact-state preservation on all states. -/
theorem exact_b_indispensable {S : C → Prop} (hb : b ∉ S)
    {ρ : C → List C}
    (hvalid : ValidTranslation true S ρ)
    (hexact : ∀ a, True → ∀ w,
      run step w a = run step (tr ρ w) a) :
    False := by
  have hrun : ∀ v, WordIn S v → run step v s4 = s4 := by
    intro v
    induction v with
    | nil => intro _; rfl
    | cons k v ih =>
        intro hv
        have hk : S k := hv k (by simp)
        have hv' : WordIn S v := by
          intro q hq
          exact hv q (by simp [hq])
        have hks : step k s4 = s4 := by
          cases k <;> simp_all [step]
        rw [run, hks]
        exact ih hv'
  have heq := hexact s4 trivial [b]
  have htr : run step (tr ρ [b]) s4 = s4 := by
    simp only [tr, List.append_nil]
    exact hrun (ρ b) (hvalid.1 b)
  rw [htr] at heq
  cases heq

/-- Restricting admitted inputs to `s0` makes `{c}` sufficient. -/
def rhoC : C → List C
  | c => [c] | _ => []

def R0 (x y : St) : Prop := (x = s0 ∧ y = s0) ∨ (x = s3 ∧ y = s3)

theorem sufficient_only_s0 :
    ContractA step obs true (fun k => k = c) (fun x => x = s0) := by
  have hvalid : ValidTranslation true (fun k => k = c) rhoC := by
    constructor
    · intro k q hq
      cases k <;> simp [rhoC] at hq ⊢
    · intro k
      exact Or.inl rfl
  refine ⟨rhoC, hvalid, ?_⟩
  apply safe_sound step obs (fun x => x = s0) rhoC R0
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    subst a
    exact Or.inl ⟨rfl, rfl⟩
  · intro x y k hxy
    cases k <;> rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp_all [R0, step, rhoC, run]
  · intro x y hxy
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- Nonempty identity realization: `kk` realizes `r` when the empty word is
forbidden. -/
namespace Semigroup

inductive K : Type where | k | r deriving DecidableEq
inductive S : Type where | z | o deriving DecidableEq
open K S

def step2 : K → S → S
  | k, z => o | k, o => z
  | r, x => x

def obs2 : S → S := id

def rho2 : K → List K
  | k => [k]
  | r => [k, k]

theorem nonempty_identity :
    ContractA step2 obs2 false (fun k => k = K.k) (fun _ => True) := by
  have hv : ValidTranslation false (fun k => k = K.k) rho2 := by
    constructor
    · intro k q hq
      cases k <;> simp [rho2] at hq ⊢
    · intro k
      cases k <;> simp [rho2, AdmittedWord]
  refine ⟨rho2, hv, ?_⟩
  apply safe_sound step2 obs2 (fun _ => True) rho2 (fun x y => x = y)
  refine ⟨?_, ?_, ?_⟩
  · intro a _
    rfl
  · intro x y k hxy
    subst y
    cases k <;> cases x <;> simp_all [step2, rho2, run]
  · intro x y hxy
    exact congrArg obs2 hxy

theorem nonempty_identity_cannot_be_empty :
    ¬ AdmittedWord false ([] : List K) := by
  intro h
  rcases h with h | h
  · cases h
  · exact h rfl

end Semigroup

end Five

/-!
## Infinite carrier boundary: arbitrary recoding without retraction
-/

namespace IntegerBoundary

inductive C : Type where | p2 | m2 | p1 | m1 deriving DecidableEq
open C

def step : C → Int → Int
  | p2, n => n + 2
  | m2, n => n - 2
  | p1, n => n + 1
  | m1, n => n - 1

def obs (n : Int) : Bool := decide (n = 0)

def S : C → Prop
  | p2 | m2 => True
  | _ => False

def rho : C → List C
  | p2 => [p2, p2]
  | m2 => [m2, m2]
  | p1 => [p2]
  | m1 => [m2]

def I (x y : Int) : Prop := y = 2 * x

theorem sufficient_recoding :
    ContractA step obs true S (fun n => n = 0) := by
  have hv : ValidTranslation true S rho := by
    constructor
    · intro k q hq
      cases k <;> simp [rho, S] at hq ⊢
    · intro k
      exact Or.inl rfl
  refine ⟨rho, hv, ?_⟩
  apply safe_sound step obs (fun n => n = 0) rho I
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    simp [I]
  · intro x y k hxy
    cases k <;> simp_all [I, step, rho, run] <;> omega
  · intro x y hxy
    simp only [obs]
    have hz : x = 0 ↔ y = 0 := by
      dsimp [I] at hxy
      omega
    simp [hz]

/-- Every retained word has an even displacement. -/
theorem retained_even (v : List C) (hv : WordIn S v) :
    ∃ z : Int, ∀ n, run step v n = n + 2 * z := by
  induction v with
  | nil =>
      exact ⟨0, fun n => by simp [run]⟩
  | cons k v ih =>
      have hk : S k := hv k (by simp)
      have hv' : WordIn S v := by
        intro q hq
        exact hv q (by simp [hq])
      rcases ih hv' with ⟨z, hz⟩
      cases k with
      | p2 =>
          refine ⟨z + 1, ?_⟩
          intro n
          simp [run, step, hz]
          omega
      | m2 =>
          refine ⟨z - 1, ?_⟩
          intro n
          simp [run, step, hz]
          omega
      | p1 => exact False.elim hk
      | m1 => exact False.elim hk

/-- No structural retraction can realize `p1`; the translated carrier is the
proper subset of even integers. -/
theorem no_retraction :
    ¬ ContractB step obs true S (fun n => n = 0) := by
  rintro ⟨ρ, hret, hsuff⟩
  have hreal := retraction_realization step obs true S
    (fun n => n = 0) ρ hret hsuff p1 0 (reach_init rfl)
  rcases retained_even (ρ p1) (hret.1.1 p1) with ⟨z, hz⟩
  have h := hreal [m1]
  have hz' := hz 0
  simp [run, step] at hz'
  rw [hz'] at h
  simp [run, step, obs] at h
  omega

end IntegerBoundary

/-!
## Small term-operation and grammar obstructions
-/

namespace BoolTerms

inductive T : Type where
  | zero | one | x | y | neg : T → T | conj : T → T → T | disj : T → T → T
  deriving DecidableEq, Repr

open T

def eval (x y : Bool) : T → Bool
  | zero => false
  | one => true
  | T.x => x
  | T.y => y
  | neg t => !eval x y t
  | conj u v => eval x y u && eval x y v
  | disj u v => eval x y u || eval x y v

theorem deMorgan_or (x y : Bool) :
    eval x y (neg (conj (neg T.x) (neg T.y))) =
      eval x y (disj T.x T.y) := by
  cases x <;> cases y <;> rfl

theorem deMorgan_and (x y : Bool) :
    eval x y (neg (disj (neg T.x) (neg T.y))) =
      eval x y (conj T.x T.y) := by
  cases x <;> cases y <;> rfl

/-- Negation is not definable by constants, projections, conjunction, and
disjunction: all those operations are monotone in the first argument. -/
theorem monotone (t : T) (y : Bool) :
    eval false y t = true → eval true y t = true := by
  induction t generalizing y with
  | zero => intro h; cases h
  | one => intro _; rfl
  | x => intro h; exact h
  | y => intro h; exact h
  | neg t ih =>
      intro h
      simp [eval] at h
  | conj u v ihu ihv =>
      intro h
      simp [eval] at h ⊢
      exact ⟨ihu y h.1, ihv y h.2⟩
  | disj u v ihu ihv =>
      intro h
      simp [eval] at h ⊢
      rcases h with h | h
      · exact Or.inl (ihu y h)
      · exact Or.inr (ihv y h)

theorem negation_obstruction :
    ¬ ∃ t : T, (∀ y, eval false y t = true → eval true y t = true) → False := by
  intro h
  rcases h with ⟨t, ht⟩
  exact ht (fun y => by simp [eval])

/-- All one-variable terms over conjunction, disjunction, and negation are
the identity on the realizable diagonal, but disjunction is not conjunction
on the full Cartesian product. -/
def oneEval (x : Bool) : T → Bool
  | zero => false
  | one => true
  | T.x => x
  | T.y => x
  | neg t => !oneEval x t
  | conj u v => oneEval x u && oneEval x v
  | disj u v => oneEval x u || oneEval x v

/-- Restricted valuations must not be enlarged to the full product. -/
theorem correlated_valuation_obstruction :
    ∃ x y : Bool, x ≠ y ∧ x && y ≠ x || y := by
  exact ⟨false, true, by decide, by decide⟩

/-- Four equal semantic zero operations have four different grammar states. -/
def zero₁ : T := zero
def zero₂ : T := conj T.x zero
def zero₃ : T := conj T.y zero
def zero₄ : T := conj T.x (conj T.y zero)

def usesX : T → Bool
  | T.x => true
  | conj u _ => usesX u
  | disj u _ => usesX u
  | neg u => usesX u
  | _ => false

def usesY : T → Bool
  | T.y => true
  | conj _ v => usesY v
  | disj _ v => usesY v
  | neg u => usesY u
  | _ => false

theorem grammar_state_obstruction :
    (∀ x y, eval x y zero₁ = false) ∧
    (∀ x y, eval x y zero₂ = false) ∧
    (∀ x y, eval x y zero₃ = false) ∧
    (∀ x y, eval x y zero₄ = false) ∧
    (usesX zero₁, usesY zero₁) = (false, false) ∧
    (usesX zero₂, usesY zero₂) = (true, false) ∧
    (usesX zero₃, usesY zero₃) = (false, true) ∧
    (usesX zero₄, usesY zero₄) = (true, true) := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · intro x y; rfl
  · intro x y; simp [zero₂, eval]
  · intro x y; simp [zero₃, eval]
  · intro x y; simp [zero₄, eval]

end BoolTerms

/-!
## Joint demands: incompatible elimination choices
-/

namespace Joint

inductive C : Type where | a | b | c deriving DecidableEq
inductive S : Type where | s0 | s1 | s2 | s3 deriving DecidableEq
open C S

def step : C → S → S
  | a, s0 => s1 | a, s1 => s1 | a, s2 => s3 | a, s3 => s3
  | b, _ => s3
  | c, s0 => s2 | c, s1 => s3 | c, s2 => s2 | c, s3 => s3

def obs₁ : S → Nat
  | s0 | s2 => 0
  | s1 | s3 => 1

def obs₂ : S → Nat
  | s0 | s1 => 0
  | s2 | s3 => 1

def obsJoint : S → Nat
  | s0 => 0 | s1 => 1 | s2 => 2 | s3 => 3

def A : S → Prop
  | s0 => True
  | _ => False

def SA : C → Prop
  | a => True
  | _ => False

def SB : C → Prop
  | b => True
  | _ => False

def SC : C → Prop
  | c => True
  | _ => False

def SAC : C → Prop
  | a | c => True
  | _ => False

def rhoA : C → List C
  | a => [a] | b => [a] | c => []

def rhoB₁ : C → List C
  | a => [b] | b => [b] | c => []

def rhoB₂ : C → List C
  | a => [] | b => [b] | c => [b]

def rhoC : C → List C
  | a => [] | b => [c] | c => [c]

def rhoAC : C → List C
  | a => [a] | b => [c, a] | c => [c]

theorem valid_single (S' : C → Prop) (ρ : C → List C)
    (hsupp : ∀ k, WordIn S' (ρ k)) :
    ValidTranslation true S' ρ :=
  ⟨hsupp, fun _ => Or.inl rfl⟩

theorem sufficient_D1_A : ContractA step obs₁ true SA A := by
  refine ⟨rhoA, valid_single SA rhoA (by intro k q hq; cases k <;> simp [rhoA, SA] at hq ⊢), ?_⟩
  apply safe_sound step obs₁ A rhoA (fun x y => obs₁ x = obs₁ y)
  refine ⟨?_, ?_, ?_⟩
  · intro a _
    rfl
  · intro x y k hxy
    cases k <;> cases x <;> cases y <;> simp_all [step, rhoA, run, obs₁]
  · intro x y h
    exact h

theorem sufficient_D1_B : ContractA step obs₁ true SB A := by
  refine ⟨rhoB₁, valid_single SB rhoB₁ (by intro k q hq; cases k <;> simp [rhoB₁, SB] at hq ⊢), ?_⟩
  apply safe_sound step obs₁ A rhoB₁ (fun x y => obs₁ x = obs₁ y)
  refine ⟨?_, ?_, ?_⟩
  · intro a _
    rfl
  · intro x y k hxy
    cases k <;> cases x <;> cases y <;> simp_all [step, rhoB₁, run, obs₁]
  · intro x y h
    exact h

theorem sufficient_D2_B : ContractA step obs₂ true SB A := by
  refine ⟨rhoB₂, valid_single SB rhoB₂ (by intro k q hq; cases k <;> simp [rhoB₂, SB] at hq ⊢), ?_⟩
  apply safe_sound step obs₂ A rhoB₂ (fun x y => obs₂ x = obs₂ y)
  refine ⟨?_, ?_, ?_⟩
  · intro a _
    rfl
  · intro x y k hxy
    cases k <;> cases x <;> cases y <;> simp_all [step, rhoB₂, run, obs₂]
  · intro x y h
    exact h

theorem sufficient_D2_C : ContractA step obs₂ true SC A := by
  refine ⟨rhoC, valid_single SC rhoC (by intro k q hq; cases k <;> simp [rhoC, SC] at hq ⊢), ?_⟩
  apply safe_sound step obs₂ A rhoC (fun x y => obs₂ x = obs₂ y)
  refine ⟨?_, ?_, ?_⟩
  · intro a _
    rfl
  · intro x y k hxy
    cases k <;> cases x <;> cases y <;> simp_all [step, rhoC, run, obs₂]
  · intro x y h
    exact h

/-- The common individual alternative `{b}` fails jointly. -/
theorem insufficient_joint_B :
    ¬ ContractA step obsJoint true SB A := by
  apply run_obstruction_sound step obsJoint true SB A
    (fun x => x = s0 ∨ x = s3) s0 (by simp [A]) (Or.inl rfl)
  · intro y k hy hk
    cases k <;> simp_all [step]
  · exact 1
  · intro y hy
    rcases hy with rfl | rfl <;> decide
  · exact [a]
  · decide

/-- Choosing the other alternatives gives an exact joint realization. -/
theorem sufficient_joint_AC : ContractA step obsJoint true SAC A := by
  refine ⟨rhoAC, valid_single SAC rhoAC
    (by intro k q hq; cases k <;> simp [rhoAC, SAC] at hq ⊢), ?_⟩
  apply safe_sound step obsJoint A rhoAC (fun x y => x = y)
  refine ⟨?_, ?_, ?_⟩
  · intro a _
    rfl
  · intro x y k hxy
    subst y
    cases k <;> cases x <;> simp_all [step, rhoAC, run]
  · intro x y h
    exact congrArg obsJoint h

end Joint

/-!
## Executable checks and experiments
-/

#eval Five.run Five.step [Five.b, Five.r, Five.c, Five.a] Five.s0
#eval DRE.tr Five.rhoA [Five.b, Five.r, Five.c, Five.a]
#eval BoolTerms.eval true false
  (BoolTerms.neg (BoolTerms.conj (BoolTerms.neg BoolTerms.T.x)
    (BoolTerms.neg BoolTerms.T.y)))
#eval (BoolTerms.usesX BoolTerms.zero₄,
  BoolTerms.usesY BoolTerms.zero₄)
#eval Joint.obsJoint (Joint.run Joint.step [Joint.b] Joint.s0)

/-- A malformed nonempty-word translation is rejected; vacuous demand
preservation cannot manufacture the required syntactic translation. -/
example : ¬ ValidTranslation false (fun _ : Five.C => False) (fun _ => []) := by
  intro h
  have he := h.2 Five.c
  rcases he with hf | hn
  · cases hf
  · exact hn rfl

example {X C O : Type} (step : C → X → X) (obs : X → O)
    (ρ : C → List C) : Suff step obs (fun _ => False) ρ := by
  intro a ha
  exact False.elim ha

#print axioms DRE.safe_sound
#print axioms DRE.run_obstruction_sound
#print axioms DRE.obsEq_step
#print axioms DRE.obsEq_prod_iff
#print axioms DRE.membership_recovery_of_finite_order
#print axioms DRE.fin_inj_finite_order
#print axioms DRE.build_intertwine_of_suff
#print axioms DRE.arbitrary_suff_implies_quotientRealizable
#print axioms DRE.finite_contractA_iff_contractB
#print axioms DRE.qCover_refutes_contractA
#print axioms DRE.exact_term_elimination
#print axioms DRE.dominance_cover_impossibility
#print axioms DRE.affine_downward_dominance
#print axioms DRE.nonErasing_upward_dominance
#print axioms DRE.Evidence.certified_minimal_sound
#print axioms DRE.Five.minimal_family
#print axioms DRE.Five.no_least
#print axioms DRE.IntegerBoundary.sufficient_recoding
#print axioms DRE.IntegerBoundary.no_retraction
#print axioms DRE.Joint.insufficient_joint_B
#print axioms DRE.Joint.sufficient_joint_AC

end DRE
```