/-
DemandRelativeElimination.lean

Compiled in the aggregate `lake build` at the pinned toolchain
(leanprover/lean4:v4.33.0); see CONSOLIDATION_LEDGER.md for the receipt.
The earlier UNCOMPILED header was stale and has been removed.

Trust base: `Init` only (no `Std`, no Mathlib). Uses Lean's standard
classical choice / decidability axioms (`Classical.choice`, `propext`,
`Quot.sound`) where explicitly needed for quotient representatives and
retraction witness selection. No `sorry`, `admit`, new axioms, `unsafe`,
or `native_decide`.

Repairs incorporated over the prior Kimi draft:
  * F01 / F02: Added `BoolTerms.NegFree`, proved `monotone_negFree`,
    and corrected `negation_obstruction`.
  * F03: Fixed reversed observational equality direction in
    `finite_contractA_iff_contractB`.
  * F04 (+ hidden predicate `∈` bugs in `Five`): Replaced all `∈`/`∉`
    on predicates (`C → Prop`, `(Fin q → Fin q) → Prop`) with direct
    predicate application.
  * F05: Fixed `BoolTerms.usesX` and `BoolTerms.usesY` to inspect both
    children of binary constructors.
  * F06 (+ hidden precedence bug): Replaced overstated `oneEval` comment
    with exact `oneEval_and_eq_or` theorem and parenthesized `(x && y) ≠ (x || y)`.
  * F07: Defined `FinQuot.proj` on reachable states
    `(x : X) → Reach step A x → Fin q`, handling empty reachable carriers
    (`q = 0`) uniformly without uninhabited `Fin 0` projections.
  * F08: Fixed `#eval` namespace references (`DRE.run`).
  * F09 + Section 4: Added complete generic executable discovery engine
    (`DRE.Exec`) with constructive exact reachability, partition refinement,
    quotient saturation with retained-word witnesses, independent total
    certificate verifiers, and conservative F1-F6 classification.
  * Section 5: Formalized the compressed monoid-cardinality proof
    (`monoid_surj_implies_quotientRealizable`) alongside the abstract
    periodicity rigidity theorems (`membership_recovery`,
    `closure_inv_of_local_period`, `membership_recovery_of_finite_order`).
  * Additional hidden Lean 4 elaboration bugs fixed: `Evidence` candidate
    coverage invariant (`possible_mem_candidates`), `Five.no_least`
    predicate-vs-list mismatch (`LeastP`), `Five.insufficient_C`,
    `IntegerBoundary.sufficient_recoding` / `no_retraction`,
    `List.eq_nil_of_append_eq_nil_left`, `classical` tactic, and
    `finite_contractA_iff_contractB` tuple projection.
-/
import Init

namespace DRE

/-!
## 1. Words, demands, translations, and certificates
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

/-- Empty syntax and identity semantic effect are kept distinct. -/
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

/-- Contract A: arbitrary demand-preserving compositional recoding. -/
def ContractA (step : C → X → X) (obs : X → O)
    (allowEmpty : Bool) (S : C → Prop) (A : X → Prop) : Prop :=
  ∃ ρ, ValidTranslation allowEmpty S ρ ∧ Suff step obs A ρ

/-- Contract B: demand-preserving structural retraction. -/
def ContractB (step : C → X → X) (obs : X → O)
    (allowEmpty : Bool) (S : C → Prop) (A : X → Prop) : Prop :=
  ∃ ρ, Retraction allowEmpty S ρ ∧ Suff step obs A ρ

/-- Contract C: exact semantic elimination on every state. -/
def ExactElim (step : C → X → X) (allowEmpty : Bool)
    (S : C → Prop) (ρ : C → List C) : Prop :=
  ValidTranslation allowEmpty S ρ ∧
  ∀ k x, step k x = run step (ρ k) x

theorem tr_wordIn {S : C → Prop} {ρ : C → List C}
    (h : ∀ k, WordIn S (ρ k)) :
    ∀ w, WordIn S (tr ρ w) := by
  intro w
  induction w with
  | nil =>
      intro c hc
      cases hc
  | cons k w ih =>
      intro c hc
      rcases List.mem_append.mp hc with hk | hw
      · exact h k c hk
      · exact ih c hw

theorem tr_admittedWord {allowEmpty : Bool} {ρ : C → List C}
    (h : ∀ k, AdmittedWord allowEmpty (ρ k)) :
    ∀ w, AdmittedWord allowEmpty w → AdmittedWord allowEmpty (tr ρ w) := by
  intro w
  induction w with
  | nil => intro hw; exact hw
  | cons k w _ =>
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
          cases hρ : ρ k with
          | nil => exact hk hρ
          | cons c cs =>
              rw [hρ] at heq
              cases heq

theorem tr_fixes {S : C → Prop} {ρ : C → List C}
    (hfix : ∀ s, S s → ρ s = [s]) :
    ∀ w, WordIn S w → tr ρ w = w := by
  intro w
  induction w with
  | nil => intro _; rfl
  | cons k w ih =>
      intro hw
      have hk : S k := hw k (by simp)
      have hw' : WordIn S w := fun q hq => hw q (by simp [hq])
      simp [tr, hfix k hk, ih hw']

theorem retraction_idempotent {allowEmpty : Bool}
    {S : C → Prop} {ρ : C → List C}
    (h : Retraction allowEmpty S ρ) (w : List C) :
    tr ρ (tr ρ w) = tr ρ w :=
  tr_fixes h.2 (tr ρ w) (tr_wordIn h.1.1 w)

theorem contractB_to_contractA
    {step : C → X → X} {obs : X → O} {allowEmpty : Bool}
    {S : C → Prop} {A : X → Prop} :
    ContractB step obs allowEmpty S A → ContractA step obs allowEmpty S A := by
  rintro ⟨ρ, ⟨hvalid, _⟩, hsuff⟩
  exact ⟨ρ, hvalid, hsuff⟩

theorem contractA_upward
    {step : C → X → X} {obs : X → O} {allowEmpty : Bool}
    {S T : C → Prop} {A : X → Prop}
    (hST : ∀ k, S k → T k) :
    ContractA step obs allowEmpty S A → ContractA step obs allowEmpty T A := by
  rintro ⟨ρ, ⟨hsupp, hadm⟩, hsuff⟩
  exact ⟨ρ, ⟨fun k q hq => hST q (hsupp k q hq), hadm⟩, hsuff⟩

theorem exactElim_suff
    (step : C → X → X) (allowEmpty : Bool)
    (S : C → Prop) (ρ : C → List C)
    (h : ExactElim step allowEmpty S ρ) :
    ∀ w x, run step w x = run step (tr ρ w) x := by
  intro w
  induction w with
  | nil => intro _; rfl
  | cons k w ih =>
      intro x
      calc
        run step (k :: w) x = run step w (step k x) := rfl
        _ = run step (tr ρ w) (step k x) := ih _
        _ = run step (tr ρ w) (run step (ρ k) x) := by rw [h.2 k]
        _ = run step (ρ k ++ tr ρ w) x := (run_append step _ _ _).symm
        _ = run step (tr ρ (k :: w)) x := rfl

theorem exactElim_any_suff
    (step : C → X → X) (obs : X → O) (allowEmpty : Bool)
    (S : C → Prop) (A : X → Prop) (ρ : C → List C)
    (h : ExactElim step allowEmpty S ρ) :
    Suff step obs A ρ := by
  intro a _ w
  exact congrArg obs (exactElim_suff step allowEmpty S ρ h w a)

/-- Independent preservation-invariant certificate. -/
structure Safe (step : C → X → X) (obs : X → O)
    (A : X → Prop) (ρ : C → List C) (R : X → X → Prop) : Prop where
  init : ∀ a, A a → R a a
  next : ∀ x y k, R x y → R (step k x) (run step (ρ k) y)
  obs_eq : ∀ x y, R x y → obs x = obs y

theorem safe_sound
    (step : C → X → X) (obs : X → O) (A : X → Prop)
    (ρ : C → List C) (R : X → X → Prop)
    (h : Safe step obs A ρ R) :
    Suff step obs A ρ := by
  have aux : ∀ w x y, R x y →
      obs (run step w x) = obs (run step (tr ρ w) y) := by
    intro w
    induction w with
    | nil => intro x y hxy; exact h.obs_eq x y hxy
    | cons k w ih =>
        intro x y hxy
        have hn := h.next x y k hxy
        calc
          obs (run step (k :: w) x)
              = obs (run step w (step k x)) := rfl
          _ = obs (run step (tr ρ w) (run step (ρ k) y)) := ih _ _ hn
          _ = obs (run step (tr ρ (k :: w)) y) := by simp [tr, run_append]
  intro a ha w
  exact aux w a a (h.init a ha)

/-- Closed retained-language reachability obstruction refuting every Contract A translation. -/
theorem run_obstruction_sound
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
    | nil => intro _; exact hy
    | cons k v ih =>
        intro hv
        exact ih (step k y) (hclosed y k hy (hv k (by simp)))
          (fun q hq => hv q (by simp [hq]))
  rintro ⟨ρ, ⟨hsupp, _⟩, hsuff⟩
  have hR : R (run step (tr ρ w) x) :=
    hrun x hxR (tr ρ w) (tr_wordIn hsupp w)
  have heq := hsuff x hx w
  have hbad : obs (run step (tr ρ w) x) = target := heq ▸ hcounter
  exact hmiss _ hR hbad

/-- Functional projection obstruction. -/
theorem projection_obstruction {Y : Type}
    (F : X → Y) (D : X → O) (D' : Y → O)
    (x y : X) (hF : F x = F y) (hD : D x ≠ D y) :
    ¬ ∀ z, D z = D' (F z) := by
  intro h
  apply hD
  rw [h x, h y, hF]

end Words

/-!
## 2. Reachability, observational congruence, and joint demands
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

def QuotientRealizable (step : C → X → X) (obs : X → O)
    (A : X → Prop) (S : C → Prop) (allowEmpty : Bool) (k : C) : Prop :=
  ∃ w, WordIn S w ∧ AdmittedWord allowEmpty w ∧
    ∀ x, Reach step A x → obsEq step obs (step k x) (run step w x)

/-- Universal sufficient direction (no finiteness required). -/
theorem quotientRealizable_suff
    (step : C → X → X) (obs : X → O) (A : X → Prop)
    (ρ : C → List C)
    (hreal : ∀ k x, Reach step A x →
      obsEq step obs (step k x) (run step (ρ k) x)) :
    Suff step obs A ρ := by
  let R : X → X → Prop := fun x y => Reach step A x ∧ obsEq step obs x y
  have hsafe : Safe step obs A ρ R := by
    refine ⟨?_, ?_, ?_⟩
    · intro a ha; exact ⟨reach_init ha, obsEq_refl step obs a⟩
    · intro x y k hxy
      rcases hxy with ⟨hx, heq⟩
      exact ⟨reach_step hx k,
        obsEq_trans (hreal k x hx) (obsEq_run step obs (ρ k) heq)⟩
    · intro _ _ hxy; exact obsEq_obs hxy.2
  exact safe_sound step obs A ρ R hsafe

/-- Retained-symbol-fixing sufficient translation yields constructor-wise quotient
realization without finiteness. -/
theorem retraction_realization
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
  have hfix : tr ρ (ρ k) = ρ k := tr_fixes hret.2 (ρ k) (hret.1.1 k)
  have htr : tr ρ ((u ++ [k]) ++ v) = tr ρ ((u ++ ρ k) ++ v) := by
    simp [tr_append, tr, hfix]
  have h₁ := hsuff a ha ((u ++ [k]) ++ v)
  have h₂ := hsuff a ha ((u ++ ρ k) ++ v)
  rw [htr] at h₁
  simpa [run_append, run] using h₁.trans h₂.symm

theorem joint_suff_components {O₁ O₂ : Type}
    (step : C → X → X) (obs₁ : X → O₁) (obs₂ : X → O₂)
    (A : X → Prop) (ρ : C → List C)
    (h : Suff step (fun x => (obs₁ x, obs₂ x)) A ρ) :
    Suff step obs₁ A ρ ∧ Suff step obs₂ A ρ :=
  ⟨fun a ha w => congrArg Prod.fst (h a ha w),
   fun a ha w => congrArg Prod.snd (h a ha w)⟩

theorem obsEq_prod_iff {O₁ O₂ : Type}
    (step : C → X → X) (obs₁ : X → O₁) (obs₂ : X → O₂) (x y : X) :
    obsEq step (fun z => (obs₁ z, obs₂ z)) x y ↔
      obsEq step obs₁ x y ∧ obsEq step obs₂ x y := by
  constructor
  · intro h
    exact ⟨fun w => congrArg Prod.fst (h w), fun w => congrArg Prod.snd (h w)⟩
  · rintro ⟨h₁, h₂⟩ w
    exact Prod.ext (h₁ w) (h₂ w)

end Observational

/-!
## 3. Abstract rigidity, finite cardinality, and function-space encoding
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
  | 0 => by rw [Nat.zero_mul]; rfl
  | m + 1 => by
      rw [Nat.succ_mul, iter_add, h, iter_mul_fixed f h m]

/-- R19: Injective map with invariant closure recovers membership. -/
theorem membership_recovery {U : Type} (Φ : U → U) (M : U → Prop)
    (hinj : ∀ u v, Φ u = Φ v → u = v)
    (hpre : ∀ m, M m → ∃ m', M m' ∧ Φ m' = m) :
    ∀ u, M (Φ u) → M u := by
  intro u hu
  rcases hpre (Φ u) hu with ⟨m', hm', heq⟩
  have hum : m' = u := hinj m' u heq
  rwa [← hum]

/-- R21: Locally periodic forward-invariant closure is two-sided invariant. -/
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

/-- R20: Finite-order forward-invariant injective action recovers membership. -/
theorem membership_recovery_of_finite_order {U : Type}
    (Φ : U → U) (M : U → Prop)
    (hinj : ∀ u v, Φ u = Φ v → u = v)
    (hclosed : ∀ m, M m → M (Φ m))
    (hord : ∃ N, N > 0 ∧ ∀ u, iter Φ N u = u) :
    ∀ u, M (Φ u) → M u := by
  rcases hord with ⟨N, hNpos, hN⟩
  exact membership_recovery Φ M hinj
    (closure_inv_of_local_period Φ M hclosed (fun m _ => ⟨N, hNpos, hN m⟩))

def swapFin {n : Nat} (a b x : Fin n) : Fin n :=
  if x = a then b else if x = b then a else x

theorem swapFin_invol {n : Nat} (a b x : Fin n) :
    swapFin a b (swapFin a b x) = x := by
  unfold swapFin
  by_cases h₁ : x = a
  · subst h₁
    by_cases h₂ : b = x
    · subst h₂; simp
    · simp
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
      let emb : Fin n → Fin (n + 1) := fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have val_lt_of_ne_last : ∀ z : Fin (n + 1), z ≠ last → z.val < n := by
        intro z hz
        have hle : z.val ≤ n := Nat.le_of_lt_succ z.isLt
        rcases Nat.eq_or_lt_of_le hle with heq | hlt
        · exact False.elim (hz (Fin.ext heq))
        · exact hlt
      by_cases hy : y = f last
      · exact ⟨last, hy.symm⟩
      · let g : Fin (n + 1) → Fin (n + 1) := fun x => swapFin (f last) last (f x)
        have hglast : g last = last := by simp [g, swapFin]
        have hginj : ∀ x₁ x₂, g x₁ = g x₂ → x₁ = x₂ := fun x₁ x₂ h =>
          hinj x₁ x₂ (swapFin_inj (f last) last h)
        have hgne : ∀ i : Fin n, g (emb i) ≠ last := by
          intro i heq
          have hi := hginj (emb i) last (heq.trans hglast.symm)
          exact (Nat.ne_of_lt i.isLt) (congrArg Fin.val hi)
        let g' : Fin n → Fin n := fun i => ⟨(g (emb i)).val, val_lt_of_ne_last (g (emb i)) (hgne i)⟩
        have hg'inj : ∀ i j, g' i = g' j → i = j := by
          intro i j hij
          have hv : (g' i).val = (g' j).val := congrArg Fin.val hij
          have hge : g (emb i) = g (emb j) := Fin.ext hv
          have hemb : (emb i).val = (emb j).val := congrArg Fin.val (hginj _ _ hge)
          exact Fin.ext hemb
        let y' : Fin (n + 1) := swapFin (f last) last y
        have hy'ne : y' ≠ last := by
          intro heq
          have hya : y = f last := by
            have h' := congrArg (swapFin (f last) last) heq
            rw [swapFin_invol] at h'
            have hswap : swapFin (f last) last last = f last := by
              unfold swapFin
              by_cases h : last = f last
              · rw [if_pos h, ← h]
              · rw [if_neg h, if_pos rfl]
            rw [hswap] at h'
            exact h'
          exact hy hya
        rcases fin_inj_surj g' hg'inj ⟨y'.val, val_lt_of_ne_last y' hy'ne⟩ with ⟨x, hx⟩
        refine ⟨emb x, ?_⟩
        have hgx : (g' x).val = y'.val := congrArg Fin.val hx
        exact swapFin_inj (f last) last (Fin.ext hgx)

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
    rcases hspec z₁ with ⟨h₁, e₁⟩
    rcases hspec z₂ with ⟨h₂, e₂⟩
    have hcongr : ∀ {a b : Fin q} (ha : Y a) (hb : Y b),
        a = b → ψ a ha = ψ b hb := by
      rintro a _ ha hb rfl; rfl
    exact e₁.symm.trans ((hcongr h₁ h₂ heq).trans e₂)
  have hinv_surj : ∀ y, ∃ z, ψinv z = y := fin_inj_surj ψinv hinv_inj
  have hY : ∀ y, Y y := by
    intro y
    rcases hinv_surj y with ⟨z, hz⟩
    rcases hspec z with ⟨hzY, _⟩
    rwa [hz] at hzY
  refine ⟨hY, ψinv, hspec, ?_⟩
  intro y hy
  rcases hinv_surj y with ⟨z, hz⟩
  subst hz
  rcases hspec z with ⟨_, hzeq⟩
  rw [hzeq]

/-- Abstract subset-surjection collapse for any finite-encoded ambient type `U`:
if `A ⊆ B ⊆ U` and `A` surjects onto `B`, then `A = B`. -/
theorem finite_subset_surj_eq {U : Type} {K : Nat}
    (enc : U → Fin K) (henc : ∀ u v, enc u = enc v → u = v)
    (A B : U → Prop) (hAB : ∀ u, A u → B u)
    (Ψ : (u : U) → A u → U)
    (hsurj : ∀ b, B b → ∃ a, ∃ ha : A a, Ψ a ha = b) :
    ∀ b, B b → A b := by
  let Y : Fin K → Prop := fun idx =>
    (∃ u, enc u = idx ∧ A u) ∨ ¬ (∃ u, enc u = idx ∧ B u)
  let φ : (idx : Fin K) → Y idx → Fin K := fun idx hidx =>
    @dite _ (∃ u, enc u = idx ∧ A u) (Classical.propDecidable _)
      (fun hA =>
        let u := Classical.choose hA
        enc (Ψ u (Classical.choose_spec hA).2))
      (fun _ => idx)
  have hφ_surj : ∀ z : Fin K, ∃ idx, ∃ hidx : Y idx, φ idx hidx = z := by
    intro z
    by_cases hB : ∃ b, enc b = z ∧ B b
    · rcases hB with ⟨b, hbz, hbB⟩
      rcases hsurj b hbB with ⟨a, haA, hΨ⟩
      let idx := enc a
      have hAidx : ∃ u, enc u = idx ∧ A u := ⟨a, rfl, haA⟩
      have hYidx : Y idx := Or.inl hAidx
      refine ⟨idx, hYidx, ?_⟩
      dsimp only [φ]
      rw [dif_pos hAidx]
      have hu_eq : Classical.choose hAidx = a :=
        henc _ _ (Classical.choose_spec hAidx).1
      have hΨ_congr : ∀ {u₁ u₂ : U} (h₁ : A u₁) (h₂ : A u₂),
          u₁ = u₂ → Ψ u₁ h₁ = Ψ u₂ h₂ := by
        rintro u₁ u₂ h₁ h₂ rfl; rfl
      have hΨeq : Ψ (Classical.choose hAidx) (Classical.choose_spec hAidx).2 = Ψ a haA :=
        hΨ_congr _ _ hu_eq
      rw [hΨeq, hΨ, hbz]
    · have hYz : Y z := Or.inr hB
      have hnoA : ¬ (∃ u, enc u = z ∧ A u) := by
        rintro ⟨u, huz, huA⟩
        exact hB ⟨u, huz, hAB u huA⟩
      refine ⟨z, hYz, ?_⟩
      dsimp only [φ]
      rw [dif_neg hnoA]
  have hYall : ∀ idx, Y idx := (finite_subset_surj_bijective Y φ hφ_surj).1
  intro b hbB
  rcases hYall (enc b) with ⟨u, huenc, huA⟩ | hnotB
  · have : u = b := henc u b huenc
    rwa [← this]
  · exact False.elim (hnotB ⟨b, rfl, hbB⟩)

/-- Base-`q` injective encoding of `(Fin m → Fin q)` into `Fin (q ^ m)`. -/
def encodeVec {q : Nat} : ∀ {m : Nat}, (Fin m → Fin q) → Fin (q ^ m)
  | 0, _ => ⟨0, by simp⟩
  | m + 1, f =>
      let head := f ⟨0, Nat.zero_lt_succ m⟩
      let tail := encodeVec (fun i : Fin m => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      have hlt : head.val + q * tail.val < q ^ (m + 1) := by
        have h1 : head.val + q * tail.val < q + q * tail.val :=
          Nat.add_lt_add_right head.isLt (q * tail.val)
        have h2 : q + q * tail.val = q * (tail.val + 1) := by
          rw [Nat.mul_succ, Nat.add_comm]
        have h3 : q * (tail.val + 1) ≤ q * q ^ m :=
          Nat.mul_le_mul_left q tail.isLt
        have h4 : q * q ^ m = q ^ (m + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]
        omega
      ⟨head.val + q * tail.val, hlt⟩

theorem add_mul_inj {q a₁ a₂ b₁ b₂ : Nat}
    (ha₁ : a₁ < q) (ha₂ : a₂ < q)
    (heq : a₁ + q * b₁ = a₂ + q * b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hmod₁ : (a₁ + q * b₁) % q = a₁ := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha₁]
  have hmod₂ : (a₂ + q * b₂) % q = a₂ := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha₂]
  have ha : a₁ = a₂ := by
    rw [← hmod₁, ← hmod₂, heq]
  subst ha
  have hmul : q * b₁ = q * b₂ := Nat.add_left_cancel heq
  have hqpos : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) ha₁
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hqpos hmul⟩

theorem encodeVec_inj {q : Nat} : ∀ {m : Nat} {f g : Fin m → Fin q},
    encodeVec f = encodeVec g → f = g
  | 0, _, _, _ => by funext i; exact Fin.elim0 i
  | m + 1, f, g, h => by
      have hval : (encodeVec f).val = (encodeVec g).val := congrArg Fin.val h
      simp only [encodeVec] at hval
      rcases add_mul_inj (f ⟨0, Nat.zero_lt_succ m⟩).isLt
                         (g ⟨0, Nat.zero_lt_succ m⟩).isLt hval with ⟨h0, htail⟩
      have htail_eq :
          (fun i : Fin m => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
          (fun i : Fin m => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) :=
        encodeVec_inj (Fin.ext htail)
      funext i
      cases hi : i.val with
      | zero =>
          have hi0 : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hi
          rw [hi0]
          exact Fin.ext h0
      | succ k =>
          have hk : k < m := by
            have := i.isLt
            omega
          have his : i = ⟨k + 1, Nat.succ_lt_succ hk⟩ := Fin.ext hi
          rw [his]
          exact congrFun htail_eq ⟨k, hk⟩

theorem infinite_closure_boundary :
    ∃ (Φ : Nat → Nat) (M : Nat → Prop),
      (∀ x y, Φ x = Φ y → x = y) ∧
      (∀ m, M m → M (Φ m)) ∧
      (∃ u, M (Φ u) ∧ ¬ M u) := by
  refine ⟨fun n => 2 * n, fun n => n % 2 = 0, ?_, ?_, ?_⟩
  · intro x y h; dsimp only at h; omega
  · intro m hm; dsimp only at hm ⊢; omega
  · exact ⟨1, by decide, by decide⟩

/-!
## 4. Complete finite unary retraction theorem (reachable-domain `FinQuot` + monoid-cardinality compression)
-/

section FiniteUnary

variable {X C O : Type}

/-- F07-repaired finite quotient interface: `proj` is defined only on reachable
states, so empty reachable carriers (`q = 0`) require no uninhabited map `X → Fin 0`. -/
structure FinQuot (step : C → X → X) (obs : X → O)
    (A : X → Prop) (q : Nat) where
  proj : (x : X) → Reach step A x → Fin q
  rep : Fin q → X
  rep_reach : ∀ i, Reach step A (rep i)
  proj_rep : ∀ i, proj (rep i) (rep_reach i) = i
  proj_eq_iff : ∀ x (hx : Reach step A x) y (hy : Reach step A y),
    (proj x hx = proj y hy ↔ obsEq step obs x y)

def qAct {step : C → X → X} {obs : X → O} {A : X → Prop} {q : Nat}
    (Q : FinQuot step obs A q) (k : C) : Fin q → Fin q :=
  fun i => Q.proj (step k (Q.rep i)) (reach_step (Q.rep_reach i) k)

def qRun {step : C → X → X} {obs : X → O} {A : X → Prop} {q : Nat}
    (Q : FinQuot step obs A q) (w : List C) : Fin q → Fin q :=
  fun i => Q.proj (run step w (Q.rep i)) (reach_run (Q.rep_reach i) w)

theorem qRun_proj {step : C → X → X} {obs : X → O} {A : X → Prop} {q : Nat}
    (Q : FinQuot step obs A q) (w : List C) {x : X} (hx : Reach step A x) :
    qRun Q w (Q.proj x hx) = Q.proj (run step w x) (reach_run hx w) := by
  unfold qRun
  have hrep : obsEq step obs (Q.rep (Q.proj x hx)) x :=
    (Q.proj_eq_iff _ (Q.rep_reach _) _ hx).mp (Q.proj_rep _)
  exact (Q.proj_eq_iff _ (reach_run (Q.rep_reach _) w) _ (reach_run hx w)).mpr
    (obsEq_run step obs w hrep)

theorem qRun_append {step : C → X → X} {obs : X → O} {A : X → Prop} {q : Nat}
    (Q : FinQuot step obs A q) (u v : List C) (i : Fin q) :
    qRun Q (u ++ v) i = qRun Q v (qRun Q u i) := by
  unfold qRun
  have heq : run step (u ++ v) (Q.rep i) = run step v (run step u (Q.rep i)) :=
    run_append step u v (Q.rep i)
  have h1 : Q.proj (run step (u ++ v) (Q.rep i)) (reach_run (Q.rep_reach i) (u ++ v)) =
            Q.proj (run step v (run step u (Q.rep i))) (reach_run (reach_run (Q.rep_reach i) u) v) :=
    (Q.proj_eq_iff _ _ _ _).mpr (heq ▸ obsEq_refl step obs _)
  rw [h1]
  exact (qRun_proj Q v (reach_run (Q.rep_reach i) u)).symm

/-- Direct 8-line well-definedness of the monoid surjection `N_ρ ↠ M`
(Section 5 compression: avoids `ψ`, conjugation, and finite-order permutations). -/
theorem qRun_tr_inj_of_suff {step : C → X → X} {obs : X → O}
    {A : X → Prop} {q : Nat}
    (Q : FinQuot step obs A q) (ρ : C → List C)
    (hsuff : Suff step obs A ρ) {w₁ w₂ : List C}
    (heq : qRun Q (tr ρ w₁) = qRun Q (tr ρ w₂)) :
    qRun Q w₁ = qRun Q w₂ := by
  funext i
  rcases Q.rep_reach i with ⟨a, ha, p, hp⟩
  have hobs : obsEq step obs (run step w₁ (Q.rep i)) (run step w₂ (Q.rep i)) := by
    intro u
    have hp1 : run step u (run step w₁ (Q.rep i)) = run step ((p ++ w₁) ++ u) a := by
      rw [← hp, run_append, run_append]
    have hp2 : run step u (run step w₂ (Q.rep i)) = run step ((p ++ w₂) ++ u) a := by
      rw [← hp, run_append, run_append]
    rw [hp1, hp2, hsuff a ha ((p ++ w₁) ++ u), hsuff a ha ((p ++ w₂) ++ u)]
    simp only [tr_append, run_append]
    have hy : Reach step A (run step (tr ρ p) a) := ⟨a, ha, tr ρ p, rfl⟩
    have hqeq : Q.proj (run step (tr ρ w₁) (run step (tr ρ p) a)) (reach_run hy (tr ρ w₁)) =
                Q.proj (run step (tr ρ w₂) (run step (tr ρ p) a)) (reach_run hy (tr ρ w₂)) := by
      rw [← qRun_proj Q (tr ρ w₁) hy, ← qRun_proj Q (tr ρ w₂) hy, heq]
    exact ((Q.proj_eq_iff _ _ _ _).mp hqeq) (tr ρ u)
  exact (Q.proj_eq_iff _ (reach_run (Q.rep_reach i) w₁)
                       _ (reach_run (Q.rep_reach i) w₂)).mpr hobs

/-- Section 5 Compressed Principal Theorem:
`N_ρ ⊆ N ⊆ M ⊆ (Fin q → Fin q)` with `N_ρ ↠ M` forces `N_ρ = N = M`,
immediately realizing every original constructor in `N`. Works for both
`allowEmpty = true` and `allowEmpty = false`, and uniformly for `q = 0`. -/
theorem monoid_surj_implies_quotientRealizable
    {step : C → X → X} {obs : X → O} {A : X → Prop} {q : Nat}
    (Q : FinQuot step obs A q) (allowEmpty : Bool) (S : C → Prop)
    (ρ : C → List C)
    (hvalid : ValidTranslation allowEmpty S ρ)
    (hsuff : Suff step obs A ρ) :
    ∀ k, ∃ w, WordIn S w ∧ AdmittedWord allowEmpty w ∧
      qRun Q w = qAct Q k := by
  let M : (Fin q → Fin q) → Prop := fun f =>
    ∃ w, AdmittedWord allowEmpty w ∧ qRun Q w = f
  let N : (Fin q → Fin q) → Prop := fun f =>
    ∃ v, WordIn S v ∧ AdmittedWord allowEmpty v ∧ qRun Q v = f
  let Nρ : (Fin q → Fin q) → Prop := fun f =>
    ∃ w, AdmittedWord allowEmpty w ∧ qRun Q (tr ρ w) = f
  have hNρ_N : ∀ f, Nρ f → N f := by
    rintro f ⟨w, hwA, rfl⟩
    exact ⟨tr ρ w, tr_wordIn hvalid.1 w, tr_admittedWord hvalid.2 w hwA, rfl⟩
  have hNρ_M : ∀ f, Nρ f → M f := by
    rintro f hf
    rcases hNρ_N f hf with ⟨v, _, hvA, rfl⟩
    exact ⟨v, hvA, rfl⟩
  let Ψ : (f : Fin q → Fin q) → Nρ f → (Fin q → Fin q) := fun _ hf =>
    qRun Q (Classical.choose hf)
  have hΨ_surj : ∀ m, M m → ∃ f, ∃ hf : Nρ f, Ψ f hf = m := by
    rintro m ⟨w, hwA, rfl⟩
    let f := qRun Q (tr ρ w)
    have hf : Nρ f := ⟨w, hwA, rfl⟩
    refine ⟨f, hf, ?_⟩
    dsimp only [Ψ]
    exact qRun_tr_inj_of_suff Q ρ hsuff (Classical.choose_spec hf).2
  have hM_Nρ : ∀ m, M m → Nρ m :=
    finite_subset_surj_eq encodeVec (fun _ _ h => encodeVec_inj h) Nρ M hNρ_M Ψ hΨ_surj
  intro k
  have hkM : M (qAct Q k) := ⟨[k], Or.inr (by simp), rfl⟩
  exact hNρ_N (qAct Q k) (hM_Nρ (qAct Q k) hkM)

/-- Realizability constructs an idempotent structural retraction (no `classical` tactic). -/
theorem quotientRealizable_structural_retraction
    {step : C → X → X} {obs : X → O} {A : X → Prop}
    (allowEmpty : Bool) (S : C → Prop)
    (hreal : ∀ k, ∃ w, WordIn S w ∧ AdmittedWord allowEmpty w ∧
      ∀ x, Reach step A x → obsEq step obs (step k x) (run step w x)) :
    ∃ ρ, Retraction allowEmpty S ρ ∧ Suff step obs A ρ ∧
      (∀ w, tr ρ (tr ρ w) = tr ρ w) := by
  let ρ : C → List C := fun k =>
    @ite _ (S k) (Classical.propDecidable (S k)) [k] (Classical.choose (hreal k))
  have hret : Retraction allowEmpty S ρ := by
    refine ⟨?_, ?_⟩
    · constructor
      · intro k
        dsimp only [ρ]
        by_cases hk : S k
        · rw [if_pos hk]; intro q hq; simp at hq; rwa [hq]
        · rw [if_neg hk]; exact (Classical.choose_spec (hreal k)).1
      · intro k
        dsimp only [ρ]
        by_cases hk : S k
        · rw [if_pos hk]; exact Or.inr (by simp)
        · rw [if_neg hk]; exact (Classical.choose_spec (hreal k)).2.1
    · intro s hs
      dsimp only [ρ]
      rw [if_pos hs]
  have hreal' : ∀ k x, Reach step A x →
      obsEq step obs (step k x) (run step (ρ k) x) := by
    intro k x hx
    dsimp only [ρ]
    by_cases hk : S k
    · rw [if_pos hk]; exact obsEq_refl step obs _
    · rw [if_neg hk]; exact (Classical.choose_spec (hreal k)).2.2 x hx
  exact ⟨ρ, hret, quotientRealizable_suff step obs A ρ hreal',
    retraction_idempotent hret⟩

/-- F03-repaired equivalence: `ContractA ↔ ContractB` for all finite quotients
(including `q = 0` and both `allowEmpty = true / false`). -/
theorem finite_contractA_iff_contractB
    {step : C → X → X} {obs : X → O} {A : X → Prop} {q : Nat}
    (Q : FinQuot step obs A q) (allowEmpty : Bool) (S : C → Prop) :
    ContractA step obs allowEmpty S A ↔
      ContractB step obs allowEmpty S A := by
  constructor
  · rintro ⟨ρ, hvalid, hsuff⟩
    have hreal := monoid_surj_implies_quotientRealizable Q allowEmpty S ρ hvalid hsuff
    have hreal' : ∀ k, ∃ w, WordIn S w ∧ AdmittedWord allowEmpty w ∧
        ∀ x, Reach step A x →
          obsEq step obs (step k x) (run step w x) := by
      intro k
      rcases hreal k with ⟨w, hwS, hwA, hq⟩
      refine ⟨w, hwS, hwA, ?_⟩
      intro x hx
      have hr : Q.proj (step k x) (reach_step hx k) =
                Q.proj (run step w x) (reach_run hx w) := by
        have h1 : Q.proj (step k x) (reach_step hx k) = qRun Q [k] (Q.proj x hx) :=
          (qRun_proj Q [k] hx).symm
        have h2 : qRun Q [k] = qAct Q k := rfl
        rw [h1, h2, ← hq, qRun_proj Q w hx]
      exact (Q.proj_eq_iff _ (reach_step hx k) _ (reach_run hx w)).mp hr
    rcases quotientRealizable_structural_retraction allowEmpty S hreal' with
      ⟨ρ', hret, hsuff', _⟩
    exact ⟨ρ', hret, hsuff'⟩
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
      intro hw _
      have hk : S k := hw k (by simp)
      have hw' : WordIn S w := fun q hq => hw q (by simp [hq])
      cases w with
      | nil => exact hc.has_gen k hk
      | cons j v =>
          exact hc.closed [k] (j :: v) (hc.has_gen k hk) (ih hw' (Or.inr (by simp)))

/-- F04-repaired closed-cover refutation of Contract A (`¬ M (qAct Q k)`). -/
theorem qCover_refutes_contractA {step : C → X → X} {obs : X → O}
    {A : X → Prop} {q : Nat}
    (Q : FinQuot step obs A q) (allowEmpty : Bool) (S : C → Prop)
    (M : (Fin q → Fin q) → Prop)
    (hc : QCover Q allowEmpty S M) (k : C)
    (hmiss : ¬ M (qAct Q k)) :
    ¬ ContractA step obs allowEmpty S A := by
  rintro ⟨ρ, hvalid, hsuff⟩
  rcases monoid_surj_implies_quotientRealizable
    Q allowEmpty S ρ hvalid hsuff k with ⟨w, hwS, hwA, hq⟩
  have hin : M (qRun Q w) := qCover_word hc w hwS hwA
  rw [hq] at hin
  exact hmiss hin

end FiniteUnary

/-!
## 5. Multi-arity terms, exact elimination, and dominance certificates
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
  | var _ => rfl
  | app k args ih =>
      simp only [substTerm, evalTerm]
      congr
      funext i
      exact ih i

def trTerm {ar : C → Nat} {r : Nat}
    (ρ : (k : C) → Term C ar (ar k)) : Term C ar r → Term C ar r
  | Term.var i => Term.var i
  | Term.app k args => substTerm (fun i => trTerm ρ (args i)) (ρ k)

theorem exact_term_elimination {ar : C → Nat} {r : Nat}
    (sem : (k : C) → (Fin (ar k) → X) → X)
    (ρ : (k : C) → Term C ar (ar k))
    (hreal : ∀ k (env : Fin (ar k) → X), evalTerm sem env (ρ k) = sem k env)
    (env : Fin r → X) (t : Term C ar r) :
    evalTerm sem env (trTerm ρ t) = evalTerm sem env t := by
  induction t with
  | var _ => rfl
  | app k args ih =>
      simp only [trTerm, evalTerm]
      rw [eval_substTerm, hreal]
      congr
      funext i
      exact ih i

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
## 6. Grammar-state dominance
-/

def Mask (r : Nat) := Fin r → Bool
def maskLe {r : Nat} (g h : Mask r) : Prop := ∀ i, g i = true → h i = true
def maskUnion {r : Nat} (g h : Mask r) : Mask r := fun i => g i || h i
def maskDisjoint {r : Nat} (g h : Mask r) : Prop := ∀ i, ¬ (g i = true ∧ h i = true)
def maskFull {r : Nat} (g : Mask r) : Prop := ∀ i, g i = true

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

theorem nonErasing_upward_dominance {r : Nat} {g₁ g₂ h : Mask r}
    (hdom : maskLe g₂ g₁) (hf : maskFull (maskUnion g₂ h)) :
    maskFull (maskUnion g₁ h) := by
  intro i
  have hi := hf i
  simp [maskUnion] at hi ⊢
  rcases hi with hi | hi
  · exact Or.inl (hdom i hi)
  · exact Or.inr hi

/-!
## 7. Structural classification and conservative unresolved evidence
-/

section Classification

variable {C : Type}

def Sub (S T : List C) : Prop := ∀ x, x ∈ S → x ∈ T
def Proper (S T : List C) : Prop := Sub S T ∧ ¬ Sub T S

def Least (Good : List C → Prop) (L : List C) : Prop :=
  Good L ∧ ∀ S, Good S → Sub L S

def Minimal (Good : List C → Prop) (L : List C) : Prop :=
  Good L ∧ ∀ S, Good S → Sub S L → Sub L S

/-- Predicate-level inclusion and leastness (used for `S : C → Prop`). -/
def SubP (S T : C → Prop) : Prop := ∀ k, S k → T k
def LeastP (Good : (C → Prop) → Prop) (L : C → Prop) : Prop :=
  Good L ∧ ∀ S, Good S → SubP L S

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
  suff_sub : ∀ S, S ∈ sufficient → S ∈ candidates
  unres_sub : ∀ S, S ∈ unresolved → S ∈ candidates

namespace Evidence

variable (E : Evidence C)

def Possible (S : List C) : Prop := S ∈ E.sufficient ∨ S ∈ E.unresolved

theorem possible_mem_candidates {S : List C} (h : E.Possible S) : S ∈ E.candidates := by
  rcases h with hs | hu
  · exact E.suff_sub S hs
  · exact E.unres_sub S hu

def Completion (F : List C → Prop) : Prop :=
  (∀ S, S ∈ E.sufficient → F S) ∧
  (∀ S, F S → E.Possible S) ∧
  (∀ S, S ∈ E.insufficient → ¬ F S)

def PotentialMinimal (S : List C) : Prop :=
  E.Possible S ∧ ∀ T, T ∈ E.sufficient → ¬ Proper T S

theorem minimal_mem_potentialMinimal {F : List C → Prop}
    (hF : E.Completion F) {M : List C}
    (hM : Minimal F M) : E.PotentialMinimal M := by
  refine ⟨hF.2.1 M hM.1, ?_⟩
  intro T hT hproper
  exact hproper.2 (hM.2 T (hF.1 T hT) hproper.1)

theorem certified_indispensable_sound {F : List C → Prop}
    (hF : E.Completion F) (k : C)
    (hk : ∀ S, E.Possible S → k ∈ S) :
    ∀ S, F S → k ∈ S :=
  fun S hS => hk S (hF.2.1 S hS)

theorem certified_least_sound {F : List C → Prop}
    (hF : E.Completion F) {L : List C}
    (hLsuff : L ∈ E.sufficient)
    (hL : ∀ S, E.Possible S → Sub L S) :
    Least F L :=
  ⟨hF.1 L hLsuff, fun S hS => hL S (hF.2.1 S hS)⟩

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
    have hcand : T ∈ E.candidates := E.possible_mem_candidates (hF.2.1 T hT)
    exact hF.2.2 T (hsmall T hcand hproper) hT

theorem certified_eliminable_from_minimal_sound {F : List C → Prop}
    (hF : E.Completion F) (k : C)
    (hk : ∀ S, E.PotentialMinimal S → k ∉ S) :
    ∀ M, Minimal F M → k ∉ M :=
  fun M hM => hk M (E.minimal_mem_potentialMinimal hF hM)

end Evidence

end Classification

/-!
## 8. Repaired countermodels (Five-state, Integer boundary, Boolean terms, Joint demands)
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
  rcases h with ⟨rfl, _⟩; rfl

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
  · intro k q hq; cases k <;> simp_all [rhoA, S_CA]
  · intro _; exact Or.inl rfl

theorem valid_rhoB : ValidTranslation true S_CB rhoB := by
  constructor
  · intro k q hq; cases k <;> simp_all [rhoB, S_CB]
  · intro _; exact Or.inl rfl

theorem sufficient_CA : ContractA step obs true S_CA A :=
  ⟨rhoA, valid_rhoA, safe_sound step obs A rhoA Good ⟨good_init, good_next_A, good_obs⟩⟩

theorem sufficient_CB : ContractA step obs true S_CB A :=
  ⟨rhoB, valid_rhoB, safe_sound step obs A rhoB Good ⟨good_init, good_next_B, good_obs⟩⟩

theorem necessary {S : C → Prop}
    (hS : ContractA step obs true S A) :
    S c ∧ (S a ∨ S b) := by
  have hc : S c :=
    Classical.byContradiction fun hnc =>
      run_obstruction_sound step obs true S A
        (fun y => y = s0) s0 (by simp [A]) rfl
        (by
          intro y k hy hk
          subst y
          cases k <;> simp [step]
          exact False.elim (hnc hk))
        true (by intro y hy; subst y; decide)
        [c] (by decide) hS
  have hab : S a ∨ S b :=
    Classical.byContradiction fun hn =>
      let ha : ¬ S a := fun ha => hn (Or.inl ha)
      let hb : ¬ S b := fun hb => hn (Or.inr hb)
      run_obstruction_sound step obs true S A
        (fun y => y = s1 ∨ y = s2) s1 (by simp [A]) (Or.inl rfl)
        (by
          intro y k hy hk
          rcases hy with rfl | rfl <;> cases k <;> simp [step]
          · exact False.elim (ha hk)
          · exact False.elim (hb hk))
        true (by intro y hy; rcases hy with rfl | rfl <;> decide)
        [c, a] (by decide) hS
  exact ⟨hc, hab⟩

theorem insufficient_C : ¬ ContractA step obs true (fun k => k = c) A := by
  intro h
  rcases necessary h with ⟨_, ha | hb⟩
  · cases ha
  · cases hb

theorem minimal_family :
    ContractA step obs true S_CA A ∧
    ContractA step obs true S_CB A ∧
    ¬ ContractA step obs true (fun k => k = c) A ∧
    (∀ S, ContractA step obs true S A →
      (S c ∧ S a) ∨ (S c ∧ S b)) := by
  refine ⟨sufficient_CA, sufficient_CB, insufficient_C, ?_⟩
  intro S hS
  rcases necessary hS with ⟨hc, ha | hb⟩
  · exact Or.inl ⟨hc, ha⟩
  · exact Or.inr ⟨hc, hb⟩

theorem no_least :
    ¬ ∃ L, LeastP (fun S => ContractA step obs true S A) L := by
  rintro ⟨L, hL, hleast⟩
  have hc := necessary hL
  have hca : SubP L S_CA := hleast S_CA sufficient_CA
  have hcb : SubP L S_CB := hleast S_CB sufficient_CB
  rcases hc.2 with ha | hb
  · exact False.elim (hcb a ha)
  · exact False.elim (hca b hb)

theorem exact_b_indispensable {S : C → Prop} (hb : ¬ S b)
    {ρ : C → List C}
    (hvalid : ValidTranslation true S ρ)
    (hexact : ∀ a, True → ∀ w, run step w a = run step (tr ρ w) a) :
    False := by
  have hrun : ∀ v, WordIn S v → run step v s4 = s4 := by
    intro v
    induction v with
    | nil => intro _; rfl
    | cons k v ih =>
        intro hv
        have hk : S k := hv k (by simp)
        have hks : step k s4 = s4 := by
          cases k <;> simp [step]
          exact False.elim (hb hk)
        rw [run, hks]
        exact ih (fun q hq => hv q (by simp [hq]))
  have heq := hexact s4 trivial [b]
  have htr : run step (tr ρ [b]) s4 = s4 := by
    change run step (ρ b ++ []) s4 = s4
    rw [List.append_nil]
    exact hrun (ρ b) (hvalid.1 b)
  rw [htr] at heq
  cases heq

def rhoC : C → List C
  | c => [c] | _ => []

def R0 (x y : St) : Prop := (x = s0 ∧ y = s0) ∨ (x = s3 ∧ y = s3)

theorem sufficient_only_s0 :
    ContractA step obs true (fun k => k = c) (fun x => x = s0) := by
  have hvalid : ValidTranslation true (fun k => k = c) rhoC :=
    ⟨fun k q hq => by cases k <;> simp_all [rhoC], fun _ => Or.inl rfl⟩
  refine ⟨rhoC, hvalid, ?_⟩
  apply safe_sound step obs (fun x => x = s0) rhoC R0
  refine ⟨?_, ?_, ?_⟩
  · intro a ha; subst a; exact Or.inl ⟨rfl, rfl⟩
  · intro x y k hxy
    cases k <;> rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp_all [R0, step, rhoC, run]
  · intro x y hxy; rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

namespace Semigroup

inductive K : Type where | k | r deriving DecidableEq
inductive S : Type where | z | o deriving DecidableEq
open K S

def step2 : K → S → S
  | K.k, S.z => S.o | K.k, S.o => S.z | K.r, x => x

def obs2 : S → S := id

def rho2 : K → List K
  | K.k => [K.k] | K.r => [K.k, K.k]

theorem nonempty_identity :
    ContractA step2 obs2 false (fun x => x = K.k) (fun _ => True) := by
  have hv : ValidTranslation false (fun x => x = K.k) rho2 :=
    ⟨fun x q hq => by cases x <;> simp_all [rho2],
     fun x => by cases x <;> simp [rho2, AdmittedWord]⟩
  refine ⟨rho2, hv, ?_⟩
  apply safe_sound step2 obs2 (fun _ => True) rho2 (fun x y => x = y)
  refine ⟨fun _ _ => rfl, ?_, fun _ _ h => congrArg obs2 h⟩
  intro x y k' hxy; subst y
  cases k' <;> cases x <;> simp_all [step2, rho2, run]

theorem nonempty_identity_cannot_be_empty :
    ¬ AdmittedWord false ([] : List K) := by
  rintro (h | h)
  · cases h
  · exact h rfl

end Semigroup

end Five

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
  | p2 => [p2, p2] | m2 => [m2, m2] | p1 => [p2] | m1 => [m2]

def I (x y : Int) : Prop := y = 2 * x

theorem sufficient_recoding :
    ContractA step obs true S (fun n => n = 0) := by
  have hv : ValidTranslation true S rho :=
    ⟨fun k q hq => by cases k <;> simp_all [rho, S], fun _ => Or.inl rfl⟩
  refine ⟨rho, hv, ?_⟩
  apply safe_sound step obs (fun n => n = 0) rho I
  refine ⟨?_, ?_, ?_⟩
  · intro a ha; subst ha; rfl
  · intro x y k hxy; cases k <;> simp_all [I, step, rho, run] <;> omega
  · intro x y hxy
    simp only [obs]
    have hz : x = 0 ↔ y = 0 := by dsimp [I] at hxy; omega
    simp [hz]

theorem retained_even (v : List C) (hv : WordIn S v) :
    ∃ z : Int, ∀ n, run step v n = n + 2 * z := by
  induction v with
  | nil => exact ⟨0, fun n => by simp [run]⟩
  | cons k v ih =>
      have hk : S k := hv k (by simp)
      rcases ih (fun q hq => hv q (by simp [hq])) with ⟨z, hz⟩
      cases k with
      | p2 => exact ⟨z + 1, fun n => by simp [run, step, hz]; omega⟩
      | m2 => exact ⟨z - 1, fun n => by simp [run, step, hz]; omega⟩
      | p1 => exact False.elim hk
      | m1 => exact False.elim hk

theorem no_retraction :
    ¬ ContractB step obs true S (fun n => n = 0) := by
  rintro ⟨ρ, hret, hsuff⟩
  have hreal := retraction_realization step obs true S
    (fun n => n = 0) ρ hret hsuff p1 0 (reach_init rfl)
  rcases retained_even (ρ p1) (hret.1.1 p1) with ⟨z, hz⟩
  have h := hreal [m1]
  have hz' : run step (ρ p1) 0 = 2 * z := by simpa using hz 0
  rw [hz'] at h
  simp only [run, step, obs] at h
  have hzero : 2 * z - 1 = 0 := of_decide_eq_true h.symm
  omega

end IntegerBoundary

/-! F01, F02, F05, F06 repaired Boolean term obstructions. -/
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

/-- F01 repair: explicit negation-free predicate. -/
inductive NegFree : T → Prop where
  | zero : NegFree zero
  | one  : NegFree one
  | x    : NegFree T.x
  | y    : NegFree T.y
  | conj {u v : T} : NegFree u → NegFree v → NegFree (conj u v)
  | disj {u v : T} : NegFree u → NegFree v → NegFree (disj u v)

theorem deMorgan_or (x y : Bool) :
    eval x y (neg (conj (neg T.x) (neg T.y))) = eval x y (disj T.x T.y) := by
  cases x <;> cases y <;> rfl

theorem deMorgan_and (x y : Bool) :
    eval x y (neg (disj (neg T.x) (neg T.y))) = eval x y (conj T.x T.y) := by
  cases x <;> cases y <;> rfl

/-- F01 repaired theorem: every negation-free Boolean term is monotone in `x`. -/
theorem monotone_negFree {t : T} (hnf : NegFree t) (y : Bool) :
    eval false y t = true → eval true y t = true := by
  induction hnf with
  | zero => intro h; cases h
  | one => intro _; rfl
  | x => intro h; cases h
  | y => intro h; exact h
  | conj _ _ ihu ihv =>
      intro h
      simp [eval] at h ⊢
      exact ⟨ihu h.1, ihv h.2⟩
  | disj _ _ ihu ihv =>
      intro h
      simp [eval] at h ⊢
      rcases h with h | h
      · exact Or.inl (ihu h)
      · exact Or.inr (ihv h)

/-- F02 repaired theorem: negation is not definable by any negation-free term. -/
theorem negation_obstruction :
    ¬ ∃ t : T, NegFree t ∧ ∀ x y, eval x y t = !x := by
  rintro ⟨t, hnf, heq⟩
  have hfalse : eval false false t = true := by rw [heq false false]; rfl
  have htrue  : eval true false t = true  := monotone_negFree hnf false hfalse
  rw [heq true false] at htrue
  cases htrue

/-- F06 repaired diagonal countermodel: `AND(x,x) = OR(x,x) = x` on the diagonal,
while `AND` and `OR` differ on the unrestricted product. -/
def oneEval (x : Bool) : T → Bool
  | zero => false
  | one => true
  | T.x => x
  | T.y => x
  | neg t => !oneEval x t
  | conj u v => oneEval x u && oneEval x v
  | disj u v => oneEval x u || oneEval x v

theorem oneEval_and_eq_or (x : Bool) :
    oneEval x (conj T.x T.y) = oneEval x (disj T.x T.y) := by
  cases x <;> rfl

theorem correlated_valuation_obstruction :
    ∃ x y : Bool, x ≠ y ∧ (x && y) ≠ (x || y) :=
  ⟨false, true, by decide, by decide⟩

def zero₁ : T := zero
def zero₂ : T := conj T.x zero
def zero₃ : T := conj T.y zero
def zero₄ : T := conj T.x (conj T.y zero)

/-- F05 repair: inspect BOTH children of binary constructors. -/
def usesX : T → Bool
  | T.x => true
  | conj u v => usesX u || usesX v
  | disj u v => usesX u || usesX v
  | neg u => usesX u
  | _ => false

def usesY : T → Bool
  | T.y => true
  | conj u v => usesY u || usesY v
  | disj u v => usesY u || usesY v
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
  · intro _ _; rfl
  · intro _ _; simp [zero₂, eval]
  · intro _ _; simp [zero₃, eval]
  · intro _ _; simp [zero₄, eval]

end BoolTerms

namespace Joint

inductive C : Type where | a | b | c deriving DecidableEq
inductive S : Type where | s0 | s1 | s2 | s3 deriving DecidableEq
open C S

def step : C → S → S
  | a, s0 => s1 | a, s1 => s1 | a, s2 => s3 | a, s3 => s3
  | b, _ => s3
  | c, s0 => s2 | c, s1 => s3 | c, s2 => s2 | c, s3 => s3

def obs₁ : S → Nat
  | s0 | s2 => 0 | s1 | s3 => 1

def obs₂ : S → Nat
  | s0 | s1 => 0 | s2 | s3 => 1

def obsJoint : S → Nat
  | s0 => 0 | s1 => 1 | s2 => 2 | s3 => 3

def A : S → Prop | s0 => True | _ => False
def SA : C → Prop | a => True | _ => False
def SB : C → Prop | b => True | _ => False
def SC : C → Prop | c => True | _ => False
def SAC : C → Prop | a | c => True | _ => False

def rhoA : C → List C  | a => [a] | b => [a] | c => []
def rhoB₁ : C → List C | a => [b] | b => [b] | c => []
def rhoB₂ : C → List C | a => []  | b => [b] | c => [b]
def rhoC : C → List C  | a => []  | b => [c] | c => [c]
def rhoAC : C → List C | a => [a] | b => [c, a] | c => [c]

theorem valid_single (S' : C → Prop) (ρ : C → List C)
    (hsupp : ∀ k, WordIn S' (ρ k)) :
    ValidTranslation true S' ρ :=
  ⟨hsupp, fun _ => Or.inl rfl⟩

theorem sufficient_D1_A : ContractA step obs₁ true SA A := by
  refine ⟨rhoA, valid_single SA rhoA (by intro k q hq; cases k <;> simp_all [rhoA, SA]), ?_⟩
  apply safe_sound step obs₁ A rhoA (fun x y => obs₁ x = obs₁ y)
  refine ⟨fun _ _ => rfl, ?_, fun _ _ h => h⟩
  intro x y k hxy; cases k <;> cases x <;> cases y <;> simp_all [step, rhoA, run, obs₁]

theorem sufficient_D1_B : ContractA step obs₁ true SB A := by
  refine ⟨rhoB₁, valid_single SB rhoB₁ (by intro k q hq; cases k <;> simp_all [rhoB₁, SB]), ?_⟩
  apply safe_sound step obs₁ A rhoB₁ (fun x y => obs₁ x = obs₁ y)
  refine ⟨fun _ _ => rfl, ?_, fun _ _ h => h⟩
  intro x y k hxy; cases k <;> cases x <;> cases y <;> simp_all [step, rhoB₁, run, obs₁]

theorem sufficient_D2_B : ContractA step obs₂ true SB A := by
  refine ⟨rhoB₂, valid_single SB rhoB₂ (by intro k q hq; cases k <;> simp_all [rhoB₂, SB]), ?_⟩
  apply safe_sound step obs₂ A rhoB₂ (fun x y => obs₂ x = obs₂ y)
  refine ⟨fun _ _ => rfl, ?_, fun _ _ h => h⟩
  intro x y k hxy; cases k <;> cases x <;> cases y <;> simp_all [step, rhoB₂, run, obs₂]

theorem sufficient_D2_C : ContractA step obs₂ true SC A := by
  refine ⟨rhoC, valid_single SC rhoC (by intro k q hq; cases k <;> simp_all [rhoC, SC]), ?_⟩
  apply safe_sound step obs₂ A rhoC (fun x y => obs₂ x = obs₂ y)
  refine ⟨fun _ _ => rfl, ?_, fun _ _ h => h⟩
  intro x y k hxy; cases k <;> cases x <;> cases y <;> simp_all [step, rhoC, run, obs₂]

theorem insufficient_joint_B : ¬ ContractA step obsJoint true SB A := by
  refine run_obstruction_sound step obsJoint true SB A
    (fun x => x = s0 ∨ x = s3) s0 (by simp [A]) (Or.inl rfl)
    ?_ 1 ?_ [a] (by decide)
  · intro y k hy hk
    rcases hy with rfl | rfl <;> cases k <;> simp_all [SB, step]
  · intro y hy; rcases hy with rfl | rfl <;> decide

theorem sufficient_joint_AC : ContractA step obsJoint true SAC A := by
  refine ⟨rhoAC, valid_single SAC rhoAC
    (by
      intro k q hq
      cases k <;> simp [rhoAC] at hq
      · subst hq; trivial
      · rcases hq with rfl | rfl <;> trivial
      · subst hq; trivial), ?_⟩
  apply safe_sound step obsJoint A rhoAC (fun x y => x = y)
  refine ⟨fun _ _ => rfl, ?_, fun _ _ h => congrArg obsJoint h⟩
  intro x y k hxy; subst y
  cases k <;> cases x <;> simp_all [step, rhoAC, run]

end Joint

/-!
## 9. Generic executable quotient discovery & independent verifiers (F09 + Section 4)
-/

namespace Exec

structure IR where
  n : Nat
  ops : List (List Nat)
  admitted : List Nat
  obs : List Nat
  allowEmpty : Bool
  admissible : List (List Nat)
  deriving Repr

def memNat (xs : List Nat) (x : Nat) : Bool := xs.any (· == x)
def subsetNat (S T : List Nat) : Bool := S.all (memNat T)
def sameSig (S T : List Nat) : Bool := subsetNat S T && subsetNat T S
def properSub (S T : List Nat) : Bool := subsetNat S T && !subsetNat T S
def noDupNat (xs : List Nat) : Bool := xs.eraseDups.length == xs.length
def getNat (xs : List Nat) (i : Nat) : Nat := xs.getD i 0

def wellFormed (ir : IR) : Bool :=
  ir.n > 0 &&
  ir.obs.length == ir.n &&
  ir.ops.all (fun op => op.length == ir.n && op.all (· < ir.n)) &&
  ir.admitted.all (· < ir.n) &&
  ir.admissible.all (fun S => noDupNat S && S.all (· < ir.ops.length)) &&
  (let rec noDupSigs : List (List Nat) → Bool
     | [] => true
     | S :: rest => !rest.any (sameSig S) && noDupSigs rest
   noDupSigs ir.admissible)

def insertUniqueNat (xs : List Nat) (x : Nat) : List Nat :=
  if memNat xs x then xs else xs ++ [x]

/-- Constructive exact reachability `Reach_Σ(A)` via fuel-bounded fixpoint. -/
def exactReachAux (ops : List (List Nat)) : Nat → List Nat → List Nat
  | 0, vis => vis
  | f + 1, vis =>
      let next := vis.foldl (fun acc x =>
        ops.foldl (fun acc2 op => insertUniqueNat acc2 (getNat op x)) acc) vis
      if next.length == vis.length then vis else exactReachAux ops f next

def exactReach (ir : IR) : List Nat :=
  let init := ir.admitted.foldl insertUniqueNat []
  exactReachAux ir.ops (ir.n + 1) init

def lookupNat (pm : List (Nat × Nat)) (x : Nat) : Nat :=
  match pm.find? (fun p => p.1 == x) with
  | some p => p.2
  | none => 0

def indexOfList {α : Type} [BEq α] (xs : List α) (a : α) : Nat :=
  let rec go (i : Nat) : List α → Nat
    | [] => i
    | y :: rest => if y == a then i else go (i + 1) rest
  go 0 xs

def insertUnique {α : Type} [BEq α] (xs : List α) (a : α) : List α :=
  if xs.any (· == a) then xs else xs ++ [a]

/-- Constructive finite partition refinement computing the coarsest
observation-respecting congruence on `R`. Returns `(partMap, reps, qSize)`. -/
def refineAux (ops : List (List Nat)) (R : List Nat) :
    Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, part => part
  | f + 1, part =>
      let sigOf (x : Nat) : Nat × List Nat :=
        (lookupNat part x, ops.map (fun op => lookupNat part (getNat op x)))
      let sigs := R.foldl (fun acc x => insertUnique acc (sigOf x)) []
      let newPart := R.map (fun x => (x, indexOfList sigs (sigOf x)))
      if newPart == part then part else refineAux ops R f newPart

def partitionRefine (ir : IR) (R : List Nat) :
    List (Nat × Nat) × List Nat × Nat :=
  match R with
  | [] => ([], [], 0)
  | _ =>
      let obsVals := R.foldl (fun acc x => insertUniqueNat acc (getNat ir.obs x)) []
      let initPart := R.map (fun x => (x, indexOfList obsVals (getNat ir.obs x)))
      let part := refineAux ir.ops R (R.length + 1) initPart
      let qSize := part.foldl (fun acc p => if p.2 + 1 > acc then p.2 + 1 else acc) 0
      let reps := (List.range qSize).map (fun c =>
        match part.find? (fun p => p.2 == c) with
        | some p => p.1
        | none => 0)
      (part, reps, qSize)

def compT (q : Nat) (f g : List Nat) : List Nat :=
  (List.range q).map (fun i => getNat f (getNat g i))

def insertWitness (xs : List (List Nat × List Nat)) (p : List Nat × List Nat) :
    List (List Nat × List Nat) :=
  if xs.any (fun e => e.1 == p.1) then xs else xs ++ [p]

/-- Generic quotient transformation saturation retaining actual `S`-word witnesses. -/
def satAux (q : Nat) (qOps : List (List Nat)) (S : List Nat) :
    Nat → List (List Nat × List Nat) → List (List Nat × List Nat)
  | 0, xs => xs
  | f + 1, xs =>
      let ys := xs.foldl (fun acc p =>
        S.foldl (fun acc2 s =>
          insertWitness acc2 (compT q (qOps.getD s []) p.1, p.2 ++ [s])) acc) xs
      if ys.length == xs.length then xs else satAux q qOps S f ys

def qSaturate (q : Nat) (qOps : List (List Nat)) (S : List Nat) (allowEmpty : Bool) :
    List (List Nat × List Nat) :=
  let init0 := if allowEmpty then [(List.range q, [])] else []
  let init := S.foldl (fun acc s => insertWitness acc (qOps.getD s [], [s])) init0
  satAux q qOps S (q ^ q + 1) init

def runWordNat (ir : IR) (w : List Nat) (x : Nat) : Nat :=
  w.foldl (fun st k => getNat (ir.ops.getD k []) st) x

structure RetractionCert where
  S : List Nat
  rhoW : List (List Nat)
  rel : List (Nat × Nat)
  deriving Repr

structure MissingActionCert where
  S : List Nat
  R : List Nat
  part : List (Nat × Nat)
  qSize : Nat
  M_Q : List (List Nat)
  missingK : Nat
  deriving Repr

/-- Independent verifier for positive structural retraction certificates. -/
def checkRetractionCert (ir : IR) (c : RetractionCert) : Bool :=
  wellFormed ir &&
  noDupNat c.S && c.S.all (· < ir.ops.length) &&
  ir.admissible.any (sameSig c.S) &&
  c.rhoW.length == ir.ops.length &&
  (List.range ir.ops.length).all (fun k =>
    let w := c.rhoW.getD k []
    w.all (fun s => s < ir.ops.length && memNat c.S s) &&
    (ir.allowEmpty || w.length > 0) &&
    (if memNat c.S k then w == [k] else true)) &&
  c.rel.all (fun p => p.1 < ir.n && p.2 < ir.n && getNat ir.obs p.1 == getNat ir.obs p.2) &&
  ir.admitted.all (fun a => c.rel.any (fun p => p.1 == a && p.2 == a)) &&
  c.rel.all (fun p =>
    (List.range ir.ops.length).all (fun k =>
      let nx := getNat (ir.ops.getD k []) p.1
      let ny := runWordNat ir (c.rhoW.getD k []) p.2
      c.rel.any (fun q => q.1 == nx && q.2 == ny)))

def pairDistStep (ops : List (List Nat)) (part : List (Nat × Nat))
    (reps : List Nat) (qSize : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, dist => dist
  | f + 1, dist =>
      let next := (List.range qSize).foldl (fun acc i =>
        (List.range qSize).foldl (fun acc2 j =>
          if i < j && !acc2.any (fun p => p.1 == i && p.2 == j) then
            let sep := ops.any (fun op =>
              let ni := lookupNat part (getNat op (getNat reps i))
              let nj := lookupNat part (getNat op (getNat reps j))
              ni != nj &&
              acc2.any (fun p =>
                (p.1 == (if ni < nj then ni else nj)) &&
                (p.2 == (if ni < nj then nj else ni))))
            if sep then acc2 ++ [(i, j)] else acc2
          else acc2) acc) dist
      if next.length == dist.length then dist else pairDistStep ops part reps qSize f next

/-- Independent total verifier for negative missing-action certificates.
Verifies exact reachability, congruence, coarseness, closed cover, and missing action. -/
def checkMissingActionCert (ir : IR) (c : MissingActionCert) : Bool :=
  wellFormed ir &&
  noDupNat c.S && c.S.all (· < ir.ops.length) &&
  ir.admissible.any (sameSig c.S) &&
  c.missingK < ir.ops.length &&
  c.R.all (· < ir.n) &&
  sameSig c.R (exactReach ir) &&
  if c.qSize == 0 then
    c.R.isEmpty && !ir.allowEmpty && c.S.isEmpty
  else
    !c.R.isEmpty &&
    noDupNat (c.part.map Prod.fst) &&
    sameSig (c.part.map Prod.fst) c.R &&
    c.part.all (fun p => p.2 < c.qSize) &&
    (List.range c.qSize).all (fun q => c.part.any (fun p => p.2 == q)) &&
    -- Congruence and observation consistency
    c.R.all (fun x => c.R.all (fun y =>
      if lookupNat c.part x == lookupNat c.part y then
        getNat ir.obs x == getNat ir.obs y &&
        ir.ops.all (fun op =>
          lookupNat c.part (getNat op x) == lookupNat c.part (getNat op y))
      else true)) &&
    -- Coarseness via pairwise distinguishability BFS on Q x Q
    (let reps := (List.range c.qSize).map (fun q =>
       match c.part.find? (fun p => p.2 == q) with | some p => p.1 | none => 0)
     let initDist := (List.range c.qSize).foldl (fun acc i =>
       (List.range c.qSize).foldl (fun acc2 j =>
         if i < j && getNat ir.obs (getNat reps i) != getNat ir.obs (getNat reps j)
         then acc2 ++ [(i, j)] else acc2) acc) []
     let allDist := pairDistStep ir.ops c.part reps c.qSize (c.qSize * c.qSize + 1) initDist
     let qOps := ir.ops.map (fun op =>
       (List.range c.qSize).map (fun q => lookupNat c.part (getNat op (getNat reps q))))
     allDist.length * 2 == c.qSize * (c.qSize - 1) &&
     c.M_Q.all (fun t => t.length == c.qSize && t.all (· < c.qSize)) &&
     (if ir.allowEmpty then c.M_Q.any (· == List.range c.qSize) else true) &&
     c.S.all (fun s => c.M_Q.any (· == qOps.getD s [])) &&
     c.M_Q.all (fun f => c.M_Q.all (fun g => c.M_Q.any (· == compT c.qSize f g))) &&
     !(c.M_Q.any (· == qOps.getD c.missingK [])))

inductive Outcome where
  | sufficient (S : List Nat) (cert : RetractionCert)
  | insufficient (S : List Nat) (cert : MissingActionCert)
  | unresolved (S : List Nat)
  deriving Repr

def discoverCandidate (ir : IR) (S : List Nat) : Outcome :=
  let R := exactReach ir
  let (part, reps, qSize) := partitionRefine ir R
  if qSize == 0 then
    if ir.allowEmpty then
      let rhoW := (List.range ir.ops.length).map (fun k => if memNat S k then [k] else [])
      let cert : RetractionCert := { S := S, rhoW := rhoW, rel := [] }
      if checkRetractionCert ir cert then Outcome.sufficient S cert else Outcome.unresolved S
    else
      match S with
      | s0 :: _ =>
          let rhoW := (List.range ir.ops.length).map (fun k => if memNat S k then [k] else [s0])
          let cert : RetractionCert := { S := S, rhoW := rhoW, rel := [] }
          if checkRetractionCert ir cert then Outcome.sufficient S cert else Outcome.unresolved S
      | [] =>
          if ir.ops.isEmpty then
            let cert : RetractionCert := { S := S, rhoW := [], rel := [] }
            if checkRetractionCert ir cert then Outcome.sufficient S cert else Outcome.unresolved S
          else
            let cert : MissingActionCert := { S := S, R := [], part := [], qSize := 0, M_Q := [], missingK := 0 }
            if checkMissingActionCert ir cert then Outcome.insufficient S cert else Outcome.unresolved S
  else
    let qOps := ir.ops.map (fun op =>
      (List.range qSize).map (fun q => lookupNat part (getNat op (getNat reps q))))
    let sat := qSaturate qSize qOps S ir.allowEmpty
    let findWit (t : List Nat) : Option (List Nat) :=
      match sat.find? (fun e => e.1 == t) with
      | some e => some e.2
      | none => none
    let firstMissing := (List.range ir.ops.length).find? (fun k =>
      !memNat S k && (findWit (qOps.getD k [])).isNone)
    match firstMissing with
    | some mk =>
        let cert : MissingActionCert :=
          { S := S, R := R, part := part, qSize := qSize,
            M_Q := sat.map Prod.fst, missingK := mk }
        if checkMissingActionCert ir cert then Outcome.insufficient S cert else Outcome.unresolved S
    | none =>
        let rhoW := (List.range ir.ops.length).map (fun k =>
          if memNat S k then [k] else (findWit (qOps.getD k [])).getD [])
        let rel := R.foldl (fun acc x =>
          R.foldl (fun acc2 y =>
            if lookupNat part x == lookupNat part y then acc2 ++ [(x, y)] else acc2) acc) []
        let cert : RetractionCert := { S := S, rhoW := rhoW, rel := rel }
        if checkRetractionCert ir cert then Outcome.sufficient S cert else Outcome.unresolved S

def discover (ir : IR) : List Outcome :=
  ir.admissible.map (discoverCandidate ir)

inductive ConRole where
  | indispensable
  | alternative
  | eliminableFromMinimal
  | absentAllSufficient
  | noSufficientSignature
  | unresolved
  deriving Repr, DecidableEq

inductive ClassifyResult where
  | rejected (reason : String)
  | ok (certifiedMinimal : List (List Nat))
       (potentiallyMinimal : List (List Nat))
       (hasLeast : String)
       (roles : List (Nat × ConRole))
  deriving Repr

/-- F1-F6 repaired conservative classifier: enforces exact candidate coverage,
certificate binding, minimal-absence distinction, and explicit rejection. -/
def classify (ir : IR) (outs : List Outcome) : ClassifyResult :=
  if !wellFormed ir then ClassifyResult.rejected "Malformed IR" else
  let sigOf : Outcome → List Nat
    | Outcome.sufficient S _ => S
    | Outcome.insufficient S _ => S
    | Outcome.unresolved S => S
  let rec validate (seen : List (List Nat)) (cs ci cu : List (List Nat)) :
      List Outcome → Except String (List (List Nat) × List (List Nat) × List (List Nat))
    | [] =>
        if ir.admissible.all (fun S => seen.any (sameSig S))
        then Except.ok (cs, ci, cu)
        else Except.error "Missing admissible outcome"
    | o :: rest =>
        let S := sigOf o
        if !ir.admissible.any (sameSig S) then Except.error "Non-admissible signature"
        else if seen.any (sameSig S) then Except.error "Duplicate outcome"
        else match o with
          | Outcome.sufficient S c =>
              if sameSig S c.S && checkRetractionCert ir c
              then validate (S :: seen) (cs ++ [S]) ci cu rest
              else Except.error "Invalid or unbound retraction certificate"
          | Outcome.insufficient S c =>
              if sameSig S c.S && checkMissingActionCert ir c
              then validate (S :: seen) cs (ci ++ [S]) cu rest
              else Except.error "Invalid or unbound missing-action certificate"
          | Outcome.unresolved S =>
              validate (S :: seen) cs ci (cu ++ [S]) rest
  match validate [] [] [] [] outs with
  | Except.error msg => ClassifyResult.rejected msg
  | Except.ok (cs, _, cu) =>
      let cons := List.range ir.ops.length
      if cs.isEmpty && cu.isEmpty then
        ClassifyResult.ok [] [] "NO" (cons.map (fun k => (k, ConRole.noSufficientSignature)))
      else if cs.isEmpty then
        ClassifyResult.ok [] cu "UNRESOLVED" (cons.map (fun k => (k, ConRole.unresolved)))
      else
        let allPos := cs ++ cu
        let pm := allPos.filter (fun S => !cs.any (fun T => properSub T S))
        let cm := cs.filter (fun S => !allPos.any (fun T => properSub T S))
        let hasLeast :=
          if cs.any (fun S => allPos.all (subsetNat S)) then "YES"
          else if cm.length >= 2 || cu.isEmpty then "NO"
          else "UNRESOLVED"
        let roleOf (k : Nat) : ConRole :=
          if allPos.all (fun S => memNat S k) then ConRole.indispensable
          else if allPos.all (fun S => !memNat S k) then ConRole.absentAllSufficient
          else if pm.all (fun S => !memNat S k) then ConRole.eliminableFromMinimal
          else if cm.any (fun S => memNat S k) && cm.any (fun S => !memNat S k)
          then ConRole.alternative
          else ConRole.unresolved
        ClassifyResult.ok cm pm hasLeast (cons.map (fun k => (k, roleOf k)))

def allSubsets : Nat → List (List Nat)
  | 0 => [[]]
  | m + 1 =>
      let r := allSubsets m
      r ++ r.map (fun S => S ++ [m])

def testFiveD1 : IR :=
  { n := 5,
    ops := [[3,2,2,3,4], [0,1,3,3,4], [0,1,3,3,0], [0,1,2,3,4]],
    admitted := [0, 1],
    obs := [0, 0, 0, 1, 0],
    allowEmpty := true,
    admissible := allSubsets 4 }

def testFiveExact : IR :=
  { testFiveD1 with admitted := [0, 1, 2, 3, 4], obs := [0, 1, 2, 3, 4] }

def testNonDel4 : IR :=
  { n := 4,
    ops := [[1,1,2,3], [0,2,2,3], [0,1,2,3], [0,1,2,3], [0,2,2,0]],
    admitted := [0],
    obs := [0, 0, 1, 0],
    allowEmpty := true,
    admissible := [[0, 1], [0, 4], [0, 1, 2, 3]] }

def testSemigroup : IR :=
  { n := 2, ops := [[1, 0], [0, 1]], admitted := [0, 1], obs := [0, 1],
    allowEmpty := false, admissible := allSubsets 2 }

def testEmptyA : IR :=
  { n := 2, ops := [[1, 1], [0, 1]], admitted := [], obs := [0, 1],
    allowEmpty := false, admissible := allSubsets 2 }

def testJoint : IR :=
  { n := 4, ops := [[1,1,3,3], [3,3,3,3], [2,3,2,3]], admitted := [0],
    obs := [0, 1, 2, 3], allowEmpty := true, admissible := allSubsets 3 }

end Exec

/-!
## 10. Executable checks (F08 repaired) and axiom audit
-/

#eval DRE.run Five.step [Five.C.b, Five.C.r, Five.C.c, Five.C.a] Five.St.s0
#eval DRE.tr Five.rhoA [Five.C.b, Five.C.r, Five.C.c, Five.C.a]
#eval BoolTerms.eval true false
  (BoolTerms.T.neg (BoolTerms.T.conj (BoolTerms.T.neg BoolTerms.T.x)
    (BoolTerms.T.neg BoolTerms.T.y)))
#eval (BoolTerms.usesX BoolTerms.zero₄, BoolTerms.usesY BoolTerms.zero₄)
#eval Joint.obsJoint (DRE.run Joint.step [Joint.C.b] Joint.S.s0)
#eval Exec.classify Exec.testFiveD1 (Exec.discover Exec.testFiveD1)
#eval Exec.classify Exec.testFiveExact (Exec.discover Exec.testFiveExact)
#eval Exec.classify Exec.testNonDel4 (Exec.discover Exec.testNonDel4)
#eval Exec.classify Exec.testSemigroup (Exec.discover Exec.testSemigroup)
#eval Exec.classify Exec.testEmptyA (Exec.discover Exec.testEmptyA)
#eval Exec.classify Exec.testJoint (Exec.discover Exec.testJoint)

example : ¬ ValidTranslation false (fun _ : Five.C => False) (fun _ => []) := by
  intro h
  rcases h.2 Five.C.c with hf | hn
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
#print axioms DRE.finite_subset_surj_eq
#print axioms DRE.encodeVec_inj
#print axioms DRE.qRun_tr_inj_of_suff
#print axioms DRE.monoid_surj_implies_quotientRealizable
#print axioms DRE.quotientRealizable_structural_retraction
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
#print axioms DRE.BoolTerms.monotone_negFree
#print axioms DRE.BoolTerms.negation_obstruction
#print axioms DRE.BoolTerms.oneEval_and_eq_or
#print axioms DRE.Joint.insufficient_joint_B
#print axioms DRE.Joint.sufficient_joint_AC

end DRE
