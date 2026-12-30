set_option autoImplicit false

/-!
# AnomalonV000.InfiniteFixedPoints

AuthorityEffect: None.
Terms: pure Lean core (`Init` only). Zero Mathlib, zero `sorry`, zero `admit`,
zero custom axioms, zero `native_decide`, zero `unsafe`.
Closes `GAP-02` (infinite-carrier fixed points beyond `BitSet n` and `lfpFin`):
1. Knaster–Tarski complete lattice over arbitrary `Set X := X → Prop`:
   `lfpSet`, `gfpSet`, least/greatest fixed-point theorems, and operator monotonicity.
2. Kleene `ω`-iteration (`iterSet`, `omegaLim`, `ScottContinuous`) and `kleene_lfp_eq`.
3. Two exact separation witnesses:
   - `finite_iter_never_stabilizes_nat` (finite iteration never stabilizes on `Nat`,
     while `omegaLim` = `lfpSet` covers all `Nat`),
   - `omega_iter_misses_transfinite_lfp` (monotone non-Scott-continuous operator on
     `Option Nat` where `¬ omegaLim F none` yet `lfpSet F none`).
4. Infinite-carrier grounded AND-OR justification hypergraph (`JustRuleInf X`):
   Scott continuity, `groundedClosureInf_eq_lfp`, monotonicity, and circular exclusion.
-/

namespace AnomalonV000.InfiniteFixedPoints

abbrev Set (X : Type) := X → Prop

def SetSub {X : Type} (A B : Set X) : Prop := ∀ x, A x → B x
def SetEq {X : Type} (A B : Set X) : Prop := ∀ x, A x ↔ B x
def SetMono {X : Type} (F : Set X → Set X) : Prop :=
  ∀ A B, SetSub A B → SetSub (F A) (F B)

def sInter {X : Type} (Fam : Set X → Prop) : Set X :=
  fun x => ∀ A, Fam A → A x

def sUnion {X : Type} (Fam : Set X → Prop) : Set X :=
  fun x => ∃ A, Fam A ∧ A x

/-! ## 1. Knaster–Tarski least and greatest fixed points -/

def lfpSet {X : Type} (F : Set X → Set X) : Set X :=
  sInter (fun A => SetSub (F A) A)

def gfpSet {X : Type} (F : Set X → Set X) : Set X :=
  sUnion (fun A => SetSub A (F A))

theorem lfpSet_least {X : Type} (F : Set X → Set X) (A : Set X)
    (hPre : SetSub (F A) A) : SetSub (lfpSet F) A :=
  fun _ hx => hx A hPre

theorem lfpSet_prefixed {X : Type} (F : Set X → Set X) (hMono : SetMono F) :
    SetSub (F (lfpSet F)) (lfpSet F) := by
  intro x hx A hPre
  exact hPre x (hMono (lfpSet F) A (lfpSet_least F A hPre) x hx)

theorem lfpSet_postfixed {X : Type} (F : Set X → Set X) (hMono : SetMono F) :
    SetSub (lfpSet F) (F (lfpSet F)) := by
  apply lfpSet_least F (F (lfpSet F))
  exact hMono (F (lfpSet F)) (lfpSet F) (lfpSet_prefixed F hMono)

theorem lfpSet_is_fixed {X : Type} (F : Set X → Set X) (hMono : SetMono F) :
    SetEq (F (lfpSet F)) (lfpSet F) :=
  fun x => ⟨lfpSet_prefixed F hMono x, lfpSet_postfixed F hMono x⟩

theorem lfpSet_mono_op {X : Type} {F₁ F₂ : Set X → Set X}
    (hLe : ∀ A, SetSub (F₁ A) (F₂ A)) (hMono₂ : SetMono F₂) :
    SetSub (lfpSet F₁) (lfpSet F₂) := by
  apply lfpSet_least F₁ (lfpSet F₂)
  intro x hx
  exact lfpSet_prefixed F₂ hMono₂ x (hLe (lfpSet F₂) x hx)

theorem gfpSet_greatest {X : Type} (F : Set X → Set X) (A : Set X)
    (hPost : SetSub A (F A)) : SetSub A (gfpSet F) :=
  fun _ hx => ⟨A, hPost, hx⟩

theorem gfpSet_postfixed {X : Type} (F : Set X → Set X) (hMono : SetMono F) :
    SetSub (gfpSet F) (F (gfpSet F)) := by
  rintro x ⟨A, hPost, hxA⟩
  exact hMono A (gfpSet F) (gfpSet_greatest F A hPost) x (hPost x hxA)

theorem gfpSet_prefixed {X : Type} (F : Set X → Set X) (hMono : SetMono F) :
    SetSub (F (gfpSet F)) (gfpSet F) := by
  apply gfpSet_greatest F (F (gfpSet F))
  exact hMono (gfpSet F) (F (gfpSet F)) (gfpSet_postfixed F hMono)

theorem gfpSet_is_fixed {X : Type} (F : Set X → Set X) (hMono : SetMono F) :
    SetEq (F (gfpSet F)) (gfpSet F) :=
  fun x => ⟨gfpSet_prefixed F hMono x, gfpSet_postfixed F hMono x⟩

/-! ## 2. Kleene `ω`-iteration and Scott continuity -/

def iterSet {X : Type} (F : Set X → Set X) : Nat → Set X
  | 0 => fun _ => False
  | k + 1 => F (iterSet F k)

def omegaLim {X : Type} (F : Set X → Set X) : Set X :=
  fun x => ∃ k : Nat, iterSet F k x

def IsChain {X : Type} (C : Nat → Set X) : Prop :=
  ∀ k, SetSub (C k) (C (k + 1))

def ScottContinuous {X : Type} (F : Set X → Set X) : Prop :=
  ∀ C : Nat → Set X, IsChain C →
    SetEq (F (fun x => ∃ k, C k x)) (fun x => ∃ k, F (C k) x)

theorem iterSet_chain {X : Type} (F : Set X → Set X) (hMono : SetMono F) :
    IsChain (iterSet F) := by
  intro k
  induction k with
  | zero => intro _ h; exact False.elim h
  | succ k ih => exact hMono (iterSet F k) (iterSet F (k + 1)) ih

theorem iterSet_sub_lfp {X : Type} (F : Set X → Set X) (hMono : SetMono F) :
    ∀ k, SetSub (iterSet F k) (lfpSet F)
  | 0 => fun _ h => False.elim h
  | k + 1 => fun x hx =>
    lfpSet_prefixed F hMono x (hMono (iterSet F k) (lfpSet F) (iterSet_sub_lfp F hMono k) x hx)

/-- Kleene fixed-point theorem: for any monotone Scott-continuous operator on an
    arbitrary carrier `X`, the `ω`-limit equals the Knaster–Tarski least fixed point. -/
theorem kleene_lfp_eq {X : Type} (F : Set X → Set X)
    (hMono : SetMono F) (hCont : ScottContinuous F) :
    SetEq (omegaLim F) (lfpSet F) := by
  have hPre : SetSub (F (omegaLim F)) (omegaLim F) := by
    intro x hx
    obtain ⟨k, hk⟩ := (hCont (iterSet F) (iterSet_chain F hMono) x).mp hx
    exact ⟨k + 1, hk⟩
  intro x
  constructor
  · rintro ⟨k, hk⟩
    exact iterSet_sub_lfp F hMono k x hk
  · exact lfpSet_least F (omegaLim F) hPre x

/-! ## 3. Exact separation witnesses -/

/-- Operator on `Nat`: adds `0` and increments every present natural number. -/
def natSuccOp (A : Set Nat) : Set Nat :=
  fun n => n = 0 ∨ ∃ m, n = m + 1 ∧ A m

theorem natSuccOp_mono : SetMono natSuccOp := by
  intro A B hAB n hn
  rcases hn with rfl | ⟨m, rfl, hm⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨m, rfl, hAB m hm⟩

theorem iterSet_natSuccOp_iff : ∀ k n : Nat, iterSet natSuccOp k n ↔ n < k
  | 0, n => ⟨fun h => False.elim h, fun h => by omega⟩
  | k + 1, n => by
    constructor
    · intro h
      rcases h with rfl | ⟨m, rfl, hm⟩
      · omega
      · have := (iterSet_natSuccOp_iff k m).mp hm
        omega
    · intro hlt
      cases n with
      | zero => exact Or.inl rfl
      | succ m =>
        exact Or.inr ⟨m, rfl, (iterSet_natSuccOp_iff k m).mpr (by omega)⟩

/-- Separation 1: finite iteration never stabilizes on `Nat`, yet `omegaLim` = `lfpSet`
    contains every natural number. -/
theorem finite_iter_never_stabilizes_nat :
    (∀ k : Nat, ¬ SetEq (iterSet natSuccOp (k + 1)) (iterSet natSuccOp k)) ∧
    (∀ n : Nat, omegaLim natSuccOp n ∧ lfpSet natSuccOp n) := by
  constructor
  · intro k heq
    have hIn : iterSet natSuccOp (k + 1) k := (iterSet_natSuccOp_iff (k + 1) k).mpr (by omega)
    have hOut : ¬ iterSet natSuccOp k k := fun h => by
      have := (iterSet_natSuccOp_iff k k).mp h
      omega
    exact hOut ((heq k).mp hIn)
  · intro n
    have hStep : iterSet natSuccOp (n + 1) n := (iterSet_natSuccOp_iff (n + 1) n).mpr (by omega)
    exact ⟨⟨n + 1, hStep⟩, iterSet_sub_lfp natSuccOp natSuccOp_mono (n + 1) n hStep⟩

/-- Operator on `Option Nat`: adds `some 0`, successors `some (m+1)`, and `none` (`ω`)
    only when ALL `some n` are already present (monotone, NOT Scott-continuous!). -/
def optOmegaOp (A : Set (Option Nat)) : Set (Option Nat)
  | some n => n = 0 ∨ ∃ m, n = m + 1 ∧ A (some m)
  | none => ∀ n : Nat, A (some n)

theorem optOmegaOp_mono : SetMono optOmegaOp := by
  intro A B hAB x hx
  cases x with
  | some n =>
    rcases hx with rfl | ⟨m, rfl, hm⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨m, rfl, hAB (some m) hm⟩
  | none =>
    exact fun n => hAB (some n) (hx n)

theorem iterSet_optOmegaOp_some_iff : ∀ k n : Nat, iterSet optOmegaOp k (some n) ↔ n < k
  | 0, n => ⟨fun h => False.elim h, fun h => by omega⟩
  | k + 1, n => by
    constructor
    · intro h
      rcases h with rfl | ⟨m, rfl, hm⟩
      · omega
      · have := (iterSet_optOmegaOp_some_iff k m).mp hm
        omega
    · intro hlt
      cases n with
      | zero => exact Or.inl rfl
      | succ m =>
        exact Or.inr ⟨m, rfl, (iterSet_optOmegaOp_some_iff k m).mpr (by omega)⟩

theorem iterSet_optOmegaOp_none_false : ∀ k : Nat, ¬ iterSet optOmegaOp k none
  | 0, h => h
  | k + 1, h => by
    have hk : iterSet optOmegaOp k (some k) := h k
    have := (iterSet_optOmegaOp_some_iff k k).mp hk
    omega

/-- Separation 2: for a monotone operator failing Scott continuity, the `ω`-limit
    strictly misses the Knaster–Tarski least fixed point at `none` (`ω`). -/
theorem omega_iter_misses_transfinite_lfp :
    SetMono optOmegaOp ∧
    ¬ omegaLim optOmegaOp none ∧
    lfpSet optOmegaOp none := by
  refine ⟨optOmegaOp_mono, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    exact iterSet_optOmegaOp_none_false k hk
  · intro A hPre
    have hAllSome : ∀ n : Nat, A (some n) := by
      intro n
      induction n with
      | zero => exact hPre (some 0) (Or.inl rfl)
      | succ m ih => exact hPre (some (m + 1)) (Or.inr ⟨m, rfl, ih⟩)
    exact hPre none hAllSome

/-! ## 4. Infinite-carrier grounded AND-OR justification hypergraph (`F451`) -/

structure JustRuleInf (X : Type) where
  premises : List X
  conclusion : X

def justStepInf {X : Type} (grounds : Set X) (rules : List (JustRuleInf X)) (Z : Set X) : Set X :=
  fun c => grounds c ∨ ∃ r ∈ rules, (∀ p ∈ r.premises, Z p) ∧ r.conclusion = c

theorem justStepInf_mono {X : Type} (grounds : Set X) (rules : List (JustRuleInf X)) :
    SetMono (justStepInf grounds rules) := by
  intro A B hAB c hc
  rcases hc with hG | ⟨r, hr, hp, hEq⟩
  · exact Or.inl hG
  · exact Or.inr ⟨r, hr, fun p hpm => hAB p (hp p hpm), hEq⟩

private theorem list_all_in_chain {X : Type} {C : Nat → Set X} (hCh : IsChain C) :
    ∀ (ps : List X), (∀ p ∈ ps, ∃ k, C k p) → ∃ k, ∀ p ∈ ps, C k p
  | [], _ => ⟨0, fun _ h => False.elim (by cases h)⟩
  | p :: rest, hAll => by
    obtain ⟨k1, hk1⟩ := hAll p (List.mem_cons_self ..)
    obtain ⟨k2, hk2⟩ := list_all_in_chain hCh rest (fun q hq => hAll q (List.mem_cons_of_mem _ hq))
    have hMonoIdx : ∀ a b, a ≤ b → SetSub (C a) (C b) := by
      intro a b hab
      induction hab with
      | refl => exact fun _ h => h
      | step _ ih => exact fun x hx => hCh _ x (ih x hx)
    refine ⟨max k1 k2, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hr
    · exact hMonoIdx k1 (max k1 k2) (Nat.le_max_left ..) q hk1
    · exact hMonoIdx k2 (max k1 k2) (Nat.le_max_right ..) q (hk2 q hr)

theorem justStepInf_scottContinuous {X : Type} (grounds : Set X) (rules : List (JustRuleInf X)) :
    ScottContinuous (justStepInf grounds rules) := by
  intro C hCh c
  constructor
  · rintro (hG | ⟨r, hr, hp, hEq⟩)
    · exact ⟨0, Or.inl hG⟩
    · obtain ⟨k, hk⟩ := list_all_in_chain hCh r.premises hp
      exact ⟨k, Or.inr ⟨r, hr, hk, hEq⟩⟩
  · rintro ⟨k, hG | ⟨r, hr, hp, hEq⟩⟩
    · exact Or.inl hG
    · exact Or.inr ⟨r, hr, fun p hpm => ⟨k, hp p hpm⟩, hEq⟩

def groundedClosureInf {X : Type} (grounds : Set X) (rules : List (JustRuleInf X)) : Set X :=
  omegaLim (justStepInf grounds rules)

theorem groundedClosureInf_eq_lfp {X : Type} (grounds : Set X) (rules : List (JustRuleInf X)) :
    SetEq (groundedClosureInf grounds rules) (lfpSet (justStepInf grounds rules)) :=
  kleene_lfp_eq (justStepInf grounds rules)
    (justStepInf_mono grounds rules)
    (justStepInf_scottContinuous grounds rules)

theorem groundedClosureInf_mono {X : Type} {g₁ g₂ : Set X} {r₁ r₂ : List (JustRuleInf X)}
    (hg : SetSub g₁ g₂) (hr : ∀ rule ∈ r₁, rule ∈ r₂) :
    SetSub (groundedClosureInf g₁ r₁) (groundedClosureInf g₂ r₂) := by
  intro x hx
  have h1 := (groundedClosureInf_eq_lfp g₁ r₁ x).mp hx
  have h2 := lfpSet_mono_op (F₁ := justStepInf g₁ r₁) (F₂ := justStepInf g₂ r₂)
    (fun A c hc => by
      rcases hc with hG | ⟨rule, hmem, hp, hEq⟩
      · exact Or.inl (hg c hG)
      · exact Or.inr ⟨rule, hr rule hmem, hp, hEq⟩)
    (justStepInf_mono g₂ r₂) x h1
  exact (groundedClosureInf_eq_lfp g₂ r₂ x).mpr h2

theorem groundedClosureInf_circular_excluded :
    let rules : List (JustRuleInf Nat) :=
      [⟨[0], 1⟩, ⟨[1], 0⟩]
    ∀ x : Nat, ¬ groundedClosureInf (fun _ => False) rules x := by
  dsimp only
  intro x hx
  have hLfp := (groundedClosureInf_eq_lfp (fun _ => False) [⟨[0], 1⟩, ⟨[1], 0⟩] x).mp hx
  refine lfpSet_least _ (fun _ => False) ?_ x hLfp
  rintro c (hF | ⟨r, hr, hp, _⟩)
  · exact hF
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hp 0 (List.mem_cons_self ..)
    · exact hp 1 (List.mem_cons_self ..)

end AnomalonV000.InfiniteFixedPoints
