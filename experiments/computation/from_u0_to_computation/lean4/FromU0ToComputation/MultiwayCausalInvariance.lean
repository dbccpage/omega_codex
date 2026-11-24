/-
Copyright (c) 2026 Omega Codex. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Omega Codex Contributors
-/

set_option autoImplicit false

/-!
# Multiway Systems, Finite Labeled-Path Equivalence, and Confluence

Formalizes labeled-redex multiway rewriting systems (`MultiwaySys`), finite
type-valued labeled paths (`MPath`), and Mazurkiewicz trace / finite-path
equivalence (`HistoryEqv`, the congruence closure of witnessed commuting
independent squares).

Main results (on declared `IndepDiamond` and `Orthogonal` terms, without
assuming global termination):
1. `strip_lemma_history` and `causal_invariance_join_and_history_eqv`: any two
   finite paths from a common state join at a common descendant with
   `HistoryEqv`-equivalent completed paths.
2. `causal_invariance_isConfluent`: multiway confluence on `CanReach`.
3. `causal_invariance_normal_form_and_foliation` and
   `causal_invariance_path_length_le_normal_form`: any two paths reaching normal
   forms end at the same state, are `HistoryEqv`-equivalent, have equal length,
   and have identical label multiplicities; moreover, if some path reaches a
   normal form in `N` steps, every finite path from that state has length `≤ N`.
4. `word_disjoint_diamond` (list-context associativity equalities) and concrete
   bubble-swap systems `swap2Sys` (`Fin 3` offsets `0, 1, 2`) and `swap2NatSys`
   (arbitrary `Nat` offsets) on `List Bool`, satisfying `Orthogonal` and
   `IndepDiamond`.
5. Negative controls: `collideSys` (colliding-redex countermodel exhibiting
   distinct normal forms, `¬ IsConfluent collideSys`, `¬ Orthogonal collideSys`)
   and `seqSys` (`0 --a--> 1 --b--> 2` showing vacuous `Orthogonal` and
   `IndepDiamond` do not imply causal reorderability of sequential events).

Scope fence: this module formalizes finite labeled-path equivalence and
confluence under declared contracts. It does NOT define an event-occurrence
type, a causal dependency DAG, graph isomorphism, or residual-redex position
transport for length-changing rewriting (the token-provenance causal-DAG checks
live in `code/multiway_causal_check.py`).

Anchors in the root estate: `Computation.Rewriting` (`DER-182`),
`WitnessedDifference.LocalToGlobalConfluence` (`DER-89`),
`WitnessedDifference.OmegaOnePaths`, `Computation.R7DisjointInterchange`
(`OWE-350`), and `IMG-02`.

Core Lean 4.33.0 only; zero Mathlib; axioms subset of `[propext, Quot.sound]`.
-/

namespace FromU0ToComputation.MultiwayCausalInvariance

/-- Labeled multiway transition system with deterministic redex application
    and an irreflexive, symmetric independence relation on labels. -/
structure MultiwaySys (S L : Type) where
  apply : L → S → Option S
  indep : L → L → Prop
  indep_symm : ∀ {a b}, indep a b → indep b a
  indep_irrefl : ∀ a, ¬ indep a a

/-- Type-valued multiway path retaining every causal event label and intermediate state. -/
inductive MPath {S L : Type} (M : MultiwaySys S L) : S → S → Type where
  | nil (s : S) : MPath M s s
  | cons {s₁ s₂ s₃ : S} (l : L) (h : M.apply l s₁ = some s₂) (rest : MPath M s₂ s₃) :
      MPath M s₁ s₃

/-- Concatenation of multiway paths. -/
def MPath.append {S L : Type} {M : MultiwaySys S L} {s₁ s₂ s₃ : S} :
    MPath M s₁ s₂ → MPath M s₂ s₃ → MPath M s₁ s₃
  | .nil _, q => q
  | .cons l h rest, q => .cons l h (rest.append q)

/-- Sequence of causal event labels along a path. -/
def MPath.labels {S L : Type} {M : MultiwaySys S L} {s₁ s₂ : S} :
    MPath M s₁ s₂ → List L
  | .nil _ => []
  | .cons l _ rest => l :: rest.labels

/-- Number of rewrite events along a path. -/
def MPath.length {S L : Type} {M : MultiwaySys S L} {s₁ s₂ : S} (p : MPath M s₁ s₂) : Nat :=
  p.labels.length

namespace MPath

theorem append_nil {S L : Type} {M : MultiwaySys S L} {s₁ s₂ : S}
    (p : MPath M s₁ s₂) : p.append (.nil s₂) = p := by
  induction p with
  | nil _ => rfl
  | cons l h rest ih => simp only [MPath.append, ih]

theorem append_assoc {S L : Type} {M : MultiwaySys S L} {s₁ s₂ s₃ s₄ : S}
    (p : MPath M s₁ s₂) (q : MPath M s₂ s₃) (r : MPath M s₃ s₄) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil _ => rfl
  | cons l h rest ih => simp only [MPath.append, ih]

theorem labels_append {S L : Type} {M : MultiwaySys S L} {s₁ s₂ s₃ : S}
    (p : MPath M s₁ s₂) (q : MPath M s₂ s₃) :
    (p.append q).labels = p.labels ++ q.labels := by
  induction p with
  | nil _ => rfl
  | cons l h rest ih => simp only [MPath.append, MPath.labels, List.cons_append, ih]

theorem length_append {S L : Type} {M : MultiwaySys S L} {s₁ s₂ s₃ : S}
    (p : MPath M s₁ s₂) (q : MPath M s₂ s₃) :
    (p.append q).length = p.length + q.length := by
  simp only [MPath.length, MPath.labels_append, List.length_append]

end MPath

/-- Normal form: no labeled redex applies at state `s`. -/
def IsNormalForm {S L : Type} (M : MultiwaySys S L) (s : S) : Prop :=
  ∀ l, M.apply l s = none

/-- Reachability witness on `M`. -/
def CanReach {S L : Type} (M : MultiwaySys S L) (s t : S) : Prop :=
  Nonempty (MPath M s t)

/-- Multiway confluence on `CanReach`. -/
def IsConfluent {S L : Type} (M : MultiwaySys S L) : Prop :=
  ∀ s t₁ t₂, CanReach M s t₁ → CanReach M s t₂ → ∃ u, CanReach M t₁ u ∧ CanReach M t₂ u

/-- Independent-step diamond terms on a `MultiwaySys`. -/
def IndepDiamond {S L : Type} (M : MultiwaySys S L) : Prop :=
  ∀ s a b s₁ s₂, M.apply a s = some s₁ → M.apply b s = some s₂ →
    M.indep a b → ∃ s₃, M.apply b s₁ = some s₃ ∧ M.apply a s₂ = some s₃

/-- Orthogonal redex terms: distinct applicable labels at the same state are independent. -/
def Orthogonal {S L : Type} (M : MultiwaySys S L) : Prop :=
  ∀ s a b s₁ s₂, M.apply a s = some s₁ → M.apply b s = some s₂ → a = b ∨ M.indep a b

/-- Mazurkiewicz trace / causal-history equivalence: congruence closure of swapping
    two consecutive independent steps `a;b` and `b;a` in any path context. -/
inductive HistoryEqv {S L : Type} (M : MultiwaySys S L) :
    {s t : S} → MPath M s t → MPath M s t → Prop where
  | refl {s t : S} (p : MPath M s t) : HistoryEqv M p p
  | symm {s t : S} {p q : MPath M s t} : HistoryEqv M p q → HistoryEqv M q p
  | trans {s t : S} {p q r : MPath M s t} :
      HistoryEqv M p q → HistoryEqv M q r → HistoryEqv M p r
  | cons_cong {s₁ s₂ s₃ : S} (l : L) (h : M.apply l s₁ = some s₂)
      {p q : MPath M s₂ s₃} :
      HistoryEqv M p q → HistoryEqv M (.cons l h p) (.cons l h q)
  | swap {s s₁ s₂ s₃ : S} {a b : L}
      (ha : M.apply a s = some s₁) (hb : M.apply b s = some s₂)
      (hab : M.indep a b)
      (hb' : M.apply b s₁ = some s₃) (ha' : M.apply a s₂ = some s₃)
      {t : S} (tail : MPath M s₃ t) :
      HistoryEqv M (.cons a ha (.cons b hb' tail)) (.cons b hb (.cons a ha' tail))

theorem historyEqv_append_right {S L : Type} {M : MultiwaySys S L} {s₁ s₂ s₃ : S}
    (p : MPath M s₁ s₂) {q₁ q₂ : MPath M s₂ s₃}
    (hq : HistoryEqv M q₁ q₂) : HistoryEqv M (p.append q₁) (p.append q₂) := by
  induction p with
  | nil _ => exact hq
  | cons l h rest ih => exact .cons_cong l h (ih hq)

theorem historyEqv_append_left {S L : Type} {M : MultiwaySys S L} {s₁ s₂ s₃ : S}
    {p₁ p₂ : MPath M s₁ s₂} (hp : HistoryEqv M p₁ p₂) (q : MPath M s₂ s₃) :
    HistoryEqv M (p₁.append q) (p₂.append q) := by
  induction hp with
  | refl p => exact .refl (p.append q)
  | symm _ ih => exact .symm (ih q)
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ q) (ih₂ q)
  | cons_cong l h _ ih => exact .cons_cong l h (ih q)
  | swap ha hb hab hb' ha' tail =>
    simp only [MPath.append]
    exact .swap ha hb hab hb' ha' (tail.append q)

theorem historyEqv_append {S L : Type} {M : MultiwaySys S L} {s₁ s₂ s₃ : S}
    {p₁ p₂ : MPath M s₁ s₂} {q₁ q₂ : MPath M s₂ s₃}
    (hp : HistoryEqv M p₁ p₂) (hq : HistoryEqv M q₁ q₂) :
    HistoryEqv M (p₁.append q₁) (p₂.append q₂) :=
  .trans (historyEqv_append_left hp q₁) (historyEqv_append_right p₂ hq)

theorem historyEqv_length {S L : Type} {M : MultiwaySys S L} {s t : S}
    {p q : MPath M s t} (h : HistoryEqv M p q) : p.length = q.length := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cons_cong _ _ _ ih =>
    simp only [MPath.length, MPath.labels, List.length_cons] at ih ⊢
    omega
  | swap _ _ _ _ _ _ =>
    simp only [MPath.length, MPath.labels, List.length_cons]

/-- Multiplicity of label `x` in a label list. -/
def countLabel {L : Type} [DecidableEq L] (x : L) : List L → Nat
  | [] => 0
  | l :: ls => (if l = x then 1 else 0) + countLabel x ls

theorem historyEqv_label_count {S L : Type} [DecidableEq L] {M : MultiwaySys S L}
    {s t : S} {p q : MPath M s t} (h : HistoryEqv M p q) (x : L) :
    countLabel x p.labels = countLabel x q.labels := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cons_cong l _ _ ih =>
    simp only [MPath.labels, countLabel] at ih ⊢
    omega
  | swap _ _ _ _ _ _ =>
    simp only [MPath.labels, countLabel]
    omega

/-- Termination-free strip lemma: a single step `a` from `s` to `s₁` and any path
    `q` from `s` to `t` join at a common descendant `u` with `HistoryEqv`-equivalent
    completed paths, where the closing step from `t` to `u` has length at most `1`. -/
theorem strip_lemma_history {S L : Type} {M : MultiwaySys S L}
    (hd : IndepDiamond M) (ho : Orthogonal M) :
    ∀ {s s₁ t : S} (a : L) (ha : M.apply a s = some s₁) (q : MPath M s t),
      ∃ (u : S) (q₁ : MPath M s₁ u) (r₂ : MPath M t u),
        r₂.length ≤ 1 ∧ HistoryEqv M (.cons a ha q₁) (q.append r₂)
  | s, s₁, _, a, ha, .nil _ =>
    ⟨s₁, .nil s₁, .cons a ha (.nil s₁),
      by simp [MPath.length, MPath.labels], .refl _⟩
  | s, s₁, t, a, ha, .cons b hb q' => by
    rcases ho s a b s₁ _ ha hb with rfl | hab
    · have hs : s₁ = _ := Option.some.inj (ha.symm.trans hb)
      subst hs
      refine ⟨t, q', .nil t, by simp [MPath.length, MPath.labels], ?_⟩
      rw [MPath.append_nil]
      exact .refl _
    · rcases hd s a b s₁ _ ha hb hab with ⟨s₃, hb', ha'⟩
      rcases strip_lemma_history hd ho a ha' q' with ⟨u, q₁', r₂, hrlen, hEq⟩
      refine ⟨u, .cons b hb' q₁', r₂, hrlen, ?_⟩
      refine .trans (.swap ha hb hab hb' ha' q₁') ?_
      exact .cons_cong b hb hEq

/-- Constructive causal invariance (Church-Rosser join with history equivalence)
    on `IndepDiamond` + `Orthogonal` terms, without requiring termination. -/
theorem causal_invariance_join_and_history_eqv {S L : Type} {M : MultiwaySys S L}
    (hd : IndepDiamond M) (ho : Orthogonal M) :
    ∀ {s t₁ t₂ : S} (p₁ : MPath M s t₁) (p₂ : MPath M s t₂),
      ∃ (u : S) (q₁ : MPath M t₁ u) (q₂ : MPath M t₂ u),
        HistoryEqv M (p₁.append q₁) (p₂.append q₂)
  | s, _, t₂, .nil _, p₂ =>
    ⟨t₂, p₂, .nil t₂, by rw [MPath.append_nil]; exact .refl _⟩
  | s, t₁, t₂, .cons a ha p₁', p₂ => by
    rcases strip_lemma_history hd ho a ha p₂ with ⟨m, p₂', r₂, _, hstrip⟩
    rcases causal_invariance_join_and_history_eqv hd ho p₁' p₂' with ⟨u, q₁, q₂', hjoin⟩
    refine ⟨u, q₁, r₂.append q₂', ?_⟩
    rw [← MPath.append_assoc]
    have h1 : HistoryEqv M (MPath.cons a ha (p₁'.append q₁))
        (MPath.cons a ha (p₂'.append q₂')) :=
      .cons_cong a ha hjoin
    have h2 : HistoryEqv M ((MPath.cons a ha p₂').append q₂') ((p₂.append r₂).append q₂') :=
      historyEqv_append_left hstrip q₂'
    have h3 : (MPath.cons a ha p₂').append q₂' = MPath.cons a ha (p₂'.append q₂') := rfl
    rw [h3] at h2
    exact .trans h1 h2

/-- Multiway confluence corollary on `CanReach`. -/
theorem causal_invariance_isConfluent {S L : Type} {M : MultiwaySys S L}
    (hd : IndepDiamond M) (ho : Orthogonal M) : IsConfluent M := by
  intro s t₁ t₂ ⟨p₁⟩ ⟨p₂⟩
  rcases causal_invariance_join_and_history_eqv hd ho p₁ p₂ with ⟨u, q₁, q₂, _⟩
  exact ⟨u, ⟨q₁⟩, ⟨q₂⟩⟩

/-- Any path starting from a normal form ends at that same normal form. -/
theorem mpath_from_normal_form {S L : Type} {M : MultiwaySys S L} {n u : S}
    (hn : IsNormalForm M n) (p : MPath M n u) :
    ∃ h : n = u, HistoryEqv M (h ▸ MPath.nil n) p := by
  cases p with
  | nil _ => exact ⟨rfl, .refl _⟩
  | cons l hl _ =>
    have hnone := hn l
    rw [hnone] at hl
    cases hl

/-- Normal-form uniqueness and foliation invariance: any two paths from `s`
    to normal forms `n₁` and `n₂` arrive at the same normal form, belong to the
    same `HistoryEqv` class, have equal length, and have equal event counts for
    every label across all foliations. -/
theorem causal_invariance_normal_form_and_foliation {S L : Type} [DecidableEq L]
    {M : MultiwaySys S L} (hd : IndepDiamond M) (ho : Orthogonal M)
    {s n₁ n₂ : S} (p₁ : MPath M s n₁) (p₂ : MPath M s n₂)
    (hn₁ : IsNormalForm M n₁) (hn₂ : IsNormalForm M n₂) :
    (∃ h : n₁ = n₂, HistoryEqv M (h ▸ p₁) p₂) ∧
    p₁.length = p₂.length ∧
    (∀ x : L, countLabel x p₁.labels = countLabel x p₂.labels) := by
  rcases causal_invariance_join_and_history_eqv hd ho p₁ p₂ with ⟨u, q₁, q₂, hEq⟩
  rcases mpath_from_normal_form hn₁ q₁ with ⟨hu₁, hq₁⟩
  rcases mpath_from_normal_form hn₂ q₂ with ⟨hu₂, hq₂⟩
  have h12 : n₁ = n₂ := hu₁.trans hu₂.symm
  subst h12
  subst hu₁
  have hq₁' : HistoryEqv M (MPath.nil n₁) q₁ := hq₁
  have hq₂' : HistoryEqv M (MPath.nil n₁) q₂ := hq₂
  have hp1 : HistoryEqv M p₁ (p₁.append q₁) := by
    have h := historyEqv_append_right p₁ hq₁'
    rwa [MPath.append_nil] at h
  have hp2 : HistoryEqv M (p₂.append q₂) p₂ := by
    have h := historyEqv_append_right p₂ (.symm hq₂')
    rwa [MPath.append_nil] at h
  have hfull : HistoryEqv M p₁ p₂ := .trans hp1 (.trans hEq hp2)
  exact ⟨⟨rfl, hfull⟩, historyEqv_length hfull, fun x => historyEqv_label_count hfull x⟩

/-- Operational length bound: if one finite path `p_nf` from `s` reaches a normal
    form `n` in `p_nf.length` steps, then every finite path `p` from `s` has
    length at most `p_nf.length`. -/
theorem causal_invariance_path_length_le_normal_form {S L : Type}
    {M : MultiwaySys S L} (hd : IndepDiamond M) (ho : Orthogonal M)
    {s n t : S} (p_nf : MPath M s n) (hn : IsNormalForm M n) (p : MPath M s t) :
    p.length ≤ p_nf.length := by
  rcases causal_invariance_join_and_history_eqv hd ho p p_nf with ⟨u, q₁, q₂, hEq⟩
  rcases mpath_from_normal_form hn q₂ with ⟨hu, hq₂⟩
  have hlen := historyEqv_length hEq
  have hq2len : q₂.length = 0 := by
    subst hu
    exact (historyEqv_length hq₂).symm
  rw [MPath.length_append, MPath.length_append, hq2len, Nat.add_zero] at hlen
  exact Nat.le.intro hlen

/-! ## Concrete Word-Rewriting Diamond and Global `swap2Sys` Instantiation -/

/-- General disjoint-subword diamond: rewriting two non-overlapping occurrences
    `l₁ -> r₁` and `l₂ -> r₂` inside `before ++ l₁ ++ gap ++ l₂ ++ after` yields the
    same final word `before ++ r₁ ++ gap ++ r₂ ++ after` in both orders. -/
theorem word_disjoint_diamond {α : Type} (before l₁ r₁ gap l₂ r₂ after : List α) :
    let w₀ := before ++ l₁ ++ gap ++ l₂ ++ after
    let w₁ := before ++ r₁ ++ gap ++ l₂ ++ after
    let w₂ := before ++ l₁ ++ gap ++ r₂ ++ after
    let w₃ := before ++ r₁ ++ gap ++ r₂ ++ after
    w₀ = before ++ (l₁ ++ (gap ++ l₂ ++ after)) ∧
    w₁ = before ++ (r₁ ++ (gap ++ l₂ ++ after)) ∧
    w₁ = (before ++ r₁ ++ gap) ++ (l₂ ++ after) ∧
    w₃ = (before ++ r₁ ++ gap) ++ (r₂ ++ after) ∧
    w₀ = (before ++ l₁ ++ gap) ++ (l₂ ++ after) ∧
    w₂ = (before ++ l₁ ++ gap) ++ (r₂ ++ after) ∧
    w₂ = before ++ (l₁ ++ (gap ++ r₂ ++ after)) ∧
    w₃ = before ++ (r₁ ++ (gap ++ r₂ ++ after)) := by
  simp only [List.append_assoc, and_self]

/-- Apply the swap rule `[false, true] -> [true, false]` at offset `n`. -/
def replaceAt2 : Nat → List Bool → Option (List Bool)
  | 0, false :: true :: rest => some (true :: false :: rest)
  | n + 1, b :: rest => (replaceAt2 n rest).map (b :: ·)
  | _, _ => none

theorem replaceAt2_orthogonal :
    ∀ (n m : Nat) (w w₁ w₂ : List Bool),
      replaceAt2 n w = some w₁ →
      replaceAt2 m w = some w₂ →
      n = m ∨ (n + 1 < m ∨ m + 1 < n)
  | 0, 0, _, _, _, _, _ => Or.inl rfl
  | 0, m + 1, w, w₁, w₂, hn, hm => by
    cases w with
    | nil => simp [replaceAt2] at hn
    | cons b₁ rest₁ =>
      cases b₁ with
      | true => simp [replaceAt2] at hn
      | false =>
        cases rest₁ with
        | nil => simp [replaceAt2] at hn
        | cons b₂ rest₂ =>
          cases b₂ with
          | false => simp [replaceAt2] at hn
          | true =>
            cases m with
            | zero => simp [replaceAt2] at hm
            | succ _ => exact Or.inr (Or.inl (by omega))
  | n + 1, 0, w, w₁, w₂, hn, hm => by
    cases w with
    | nil => simp [replaceAt2] at hm
    | cons b₁ rest₁ =>
      cases b₁ with
      | true => simp [replaceAt2] at hm
      | false =>
        cases rest₁ with
        | nil => simp [replaceAt2] at hm
        | cons b₂ rest₂ =>
          cases b₂ with
          | false => simp [replaceAt2] at hm
          | true =>
            cases n with
            | zero => simp [replaceAt2] at hn
            | succ _ => exact Or.inr (Or.inr (by omega))
  | n + 1, m + 1, w, w₁, w₂, hn, hm => by
    cases w with
    | nil => simp [replaceAt2] at hn
    | cons b rest =>
      simp only [replaceAt2] at hn hm
      cases h1 : replaceAt2 n rest with
      | none => rw [h1] at hn; cases hn
      | some r₁ =>
        cases h2 : replaceAt2 m rest with
        | none => rw [h2] at hm; cases hm
        | some r₂ =>
          rcases replaceAt2_orthogonal n m rest r₁ r₂ h1 h2 with rfl | hlt | hgt
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr (by omega))

theorem replaceAt2_diamond_lt :
    ∀ (n m : Nat) (w w₁ w₂ : List Bool),
      n + 1 < m →
      replaceAt2 n w = some w₁ →
      replaceAt2 m w = some w₂ →
      ∃ w₃, replaceAt2 m w₁ = some w₃ ∧ replaceAt2 n w₂ = some w₃
  | 0, m, w, w₁, w₂, hlt, hn, hm => by
    cases m with
    | zero => omega
    | succ m₁ =>
      cases m₁ with
      | zero => omega
      | succ k =>
        cases w with
        | nil => simp [replaceAt2] at hn
        | cons b₁ rest₁ =>
          cases b₁ with
          | true => simp [replaceAt2] at hn
          | false =>
            cases rest₁ with
            | nil => simp [replaceAt2] at hn
            | cons b₂ rest₂ =>
              cases b₂ with
              | false => simp [replaceAt2] at hn
              | true =>
                simp only [replaceAt2] at hn hm
                injection hn with hw₁
                cases hrec : replaceAt2 k rest₂ with
                | none => rw [hrec] at hm; cases hm
                | some r =>
                  rw [hrec, Option.map_some] at hm
                  injection hm with hw₂
                  refine ⟨true :: false :: r, ?_, ?_⟩
                  · rw [← hw₁]; simp only [replaceAt2, hrec, Option.map_some]
                  · rw [← hw₂]; simp only [replaceAt2]
  | n + 1, m, w, w₁, w₂, hlt, hn, hm => by
    cases m with
    | zero => omega
    | succ m' =>
      cases w with
      | nil => simp [replaceAt2] at hn
      | cons b rest =>
        simp only [replaceAt2] at hn hm
        cases h1 : replaceAt2 n rest with
        | none => rw [h1] at hn; cases hn
        | some r₁ =>
          rw [h1, Option.map_some] at hn
          injection hn with hw₁
          cases h2 : replaceAt2 m' rest with
          | none => rw [h2] at hm; cases hm
          | some r₂ =>
            rw [h2, Option.map_some] at hm
            injection hm with hw₂
            rcases replaceAt2_diamond_lt n m' rest r₁ r₂ (by omega) h1 h2 with ⟨r₃, hr₁, hr₂⟩
            refine ⟨b :: r₃, ?_, ?_⟩
            · rw [← hw₁]; simp only [replaceAt2, hr₁, Option.map_some]
            · rw [← hw₂]; simp only [replaceAt2, hr₂, Option.map_some]

/-- Concrete length-preserving bubble-swap multiway system on `List Bool` with offsets `Fin 3`. -/
def swap2Sys : MultiwaySys (List Bool) (Fin 3) where
  apply i w := replaceAt2 i.val w
  indep i j := i.val + 1 < j.val ∨ j.val + 1 < i.val
  indep_symm := fun h => by
    rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h
  indep_irrefl := fun i h => by
    rcases h with h | h <;> omega

theorem swap2Sys_orthogonal : Orthogonal swap2Sys := by
  intro w a b w₁ w₂ ha hb
  rcases replaceAt2_orthogonal a.val b.val w w₁ w₂ ha hb with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr h

theorem swap2Sys_indepDiamond : IndepDiamond swap2Sys := by
  intro w a b w₁ w₂ ha hb hab
  rcases hab with hlt | hgt
  · exact replaceAt2_diamond_lt a.val b.val w w₁ w₂ hlt ha hb
  · rcases replaceAt2_diamond_lt b.val a.val w w₂ w₁ hgt hb ha with ⟨w₃, hw₂, hw₁⟩
    exact ⟨w₃, hw₁, hw₂⟩

/-- Concrete multiway witness: starting from `[false, true, false, true]`,
    firing offset `0` then `2` vs offset `2` then `0` both reach `[true, false, true, false]`
    with `HistoryEqv`-equivalent histories. -/
theorem swap2_diamond_witness :
    let w₀ : List Bool := [false, true, false, true]
    let w₁ : List Bool := [true, false, false, true]
    let w₂ : List Bool := [false, true, true, false]
    let w₃ : List Bool := [true, false, true, false]
    ∃ (h0 : swap2Sys.apply 0 w₀ = some w₁)
      (h2 : swap2Sys.apply 2 w₀ = some w₂)
      (h2' : swap2Sys.apply 2 w₁ = some w₃)
      (h0' : swap2Sys.apply 0 w₂ = some w₃),
      HistoryEqv swap2Sys
        (.cons 0 h0 (.cons 2 h2' (.nil w₃)))
        (.cons 2 h2 (.cons 0 h0' (.nil w₃))) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  exact HistoryEqv.swap rfl rfl (Or.inl (by decide)) rfl rfl (.nil _)

/-! ## Negative Colliding-Redex Countermodel -/

/-- Two colliding rules on `List Bool`:
    - label `0`: `[false, true]` at offset `0` -> `[false, false]`
    - label `1`: `[true, false]` at offset `1` -> `[true, true]` (dropping prefix bit) -/
def collideApply : Fin 2 → List Bool → Option (List Bool)
  | ⟨0, _⟩, false :: true :: rest => some (false :: false :: rest)
  | ⟨1, _⟩, _ :: true :: false :: rest => some (true :: true :: rest)
  | _, _ => none

def collideSys : MultiwaySys (List Bool) (Fin 2) where
  apply := collideApply
  indep _ _ := False
  indep_symm h := h
  indep_irrefl _ h := h

theorem collide_normal_forms_distinct :
    let w₀ : List Bool := [false, true, false]
    let n₁ : List Bool := [false, false, false]
    let n₂ : List Bool := [true, true]
    CanReach collideSys w₀ n₁ ∧
    CanReach collideSys w₀ n₂ ∧
    IsNormalForm collideSys n₁ ∧
    IsNormalForm collideSys n₂ ∧
    n₁ ≠ n₂ := by
  refine ⟨⟨.cons 0 rfl (.nil _)⟩, ⟨.cons 1 rfl (.nil _)⟩, ?_, ?_, by decide⟩
  · rintro ⟨v, hv⟩
    match v with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => omega
  · rintro ⟨v, hv⟩
    match v with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => omega

theorem non_confluent_colliding_redex_countermodel :
    ¬ IsConfluent collideSys ∧ ¬ Orthogonal collideSys := by
  constructor
  · intro hconf
    rcases collide_normal_forms_distinct with ⟨hr₁, hr₂, hn₁, hn₂, hne⟩
    rcases hconf [false, true, false] [false, false, false] [true, true] hr₁ hr₂ with
      ⟨u, ⟨q₁⟩, ⟨q₂⟩⟩
    rcases mpath_from_normal_form hn₁ q₁ with ⟨hu₁, _⟩
    rcases mpath_from_normal_form hn₂ q₂ with ⟨hu₂, _⟩
    exact hne (hu₁.trans hu₂.symm)
  · intro ho
    have hor := ho [false, true, false] 0 1 [false, false, false] [true, true] rfl rfl
    rcases hor with heq | hind
    · exact absurd heq (by decide)
    · exact hind

/-- Concrete length-preserving bubble-swap multiway system on `List Bool` for
    all arbitrary `Nat` offsets (lifting the `Fin 3` restriction of `swap2Sys`). -/
def swap2NatSys : MultiwaySys (List Bool) Nat where
  apply i w := replaceAt2 i w
  indep i j := i + 1 < j ∨ j + 1 < i
  indep_symm := fun h => by
    rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h
  indep_irrefl := fun i h => by
    rcases h with h | h <;> omega

theorem swap2NatSys_orthogonal : Orthogonal swap2NatSys := by
  intro w a b w₁ w₂ ha hb
  exact replaceAt2_orthogonal a b w w₁ w₂ ha hb

theorem swap2NatSys_indepDiamond : IndepDiamond swap2NatSys := by
  intro w a b w₁ w₂ ha hb hab
  rcases hab with hlt | hgt
  · exact replaceAt2_diamond_lt a b w w₁ w₂ hlt ha hb
  · rcases replaceAt2_diamond_lt b a w w₂ w₁ hgt hb ha with ⟨w₃, hw₂, hw₁⟩
    exact ⟨w₃, hw₁, hw₂⟩

/-- Sequential-enabling countermodel (`0 --false--> 1 --true--> 2`): declaring
    distinct labels independent satisfies `Orthogonal` and `IndepDiamond`
    vacuously (never co-enabled), even though `false` must fire to enable `true`.
    Witnesses that `indep` alone does not enforce causal-order independence. -/
def seqApply : Bool → Fin 3 → Option (Fin 3)
  | false, ⟨0, _⟩ => some ⟨1, by decide⟩
  | true,  ⟨1, _⟩ => some ⟨2, by decide⟩
  | _,     _      => none

def seqSys : MultiwaySys (Fin 3) Bool where
  apply := seqApply
  indep a b := a ≠ b
  indep_symm h := h.symm
  indep_irrefl _ h := h rfl

theorem seqSys_orthogonal : Orthogonal seqSys := by
  intro s a b s₁ s₂ _ _
  cases a <;> cases b
  · exact Or.inl rfl
  · exact Or.inr (fun h => Bool.noConfusion h)
  · exact Or.inr (fun h => Bool.noConfusion h)
  · exact Or.inl rfl

theorem seqSys_indepDiamond : IndepDiamond seqSys := by
  intro s a b s₁ s₂ ha hb hab
  rcases s with ⟨v, hv⟩
  match v with
  | 0 =>
    cases a <;> cases b <;> simp [seqSys, seqApply] at ha hb hab
  | 1 =>
    cases a <;> cases b <;> simp [seqSys, seqApply] at ha hb hab
  | 2 =>
    cases a <;> cases b <;> simp [seqSys, seqApply] at ha hb hab
  | _ + 3 =>
    exact False.elim (Nat.not_lt.2 (Nat.le_add_left 3 _) hv)

theorem seqSys_sequential_enabling :
    seqSys.apply false ⟨0, by decide⟩ = some ⟨1, by decide⟩ ∧
    seqSys.apply true ⟨0, by decide⟩ = none ∧
    seqSys.apply true ⟨1, by decide⟩ = some ⟨2, by decide⟩ := by
  exact ⟨rfl, rfl, rfl⟩

end FromU0ToComputation.MultiwayCausalInvariance
