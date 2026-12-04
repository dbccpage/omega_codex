/-
  PCC packet — Setting D: finite computation.

  Packet: PCC-20260730. Frozen statements:
  research/proof_packets/pcc_projection_congruence_core/001_frozen_formal_statements.md

  D1  `rseq_iff_words`            — Rₙ ⟺ agreement on every word of length ≤ n.
  D2  `rseq_succ_sub`, `rseq_equivalence`, `rseq_stable_ge`,
      `rseq_stable_eq_coreW`      — descending, equivalences, stability is
                                    absorbing and lands on the core.
  D3  `rseq_stabilizes_master`    — stabilization at index ≤ |X| − k₀
                                    (k₀ = number of seed classes);
      `rseq_stab_card_sub_one`    — the proposed bound n ≤ |X| − 1 is CORRECT;
      `rseq_stab_card_sub_two`    — but NOT SHARP: |X| ≥ 2 already forces
                                    index ≤ |X| − 2 (attainment of |X| − 2 is
                                    mechanized in the counterexample module).
  D4  `shortest_witness`,
      `shortest_witness_bound`    — every removed pair has a shortest
                                    distinguishing word, of length = the least
                                    refuting level, ≤ |X| − 1 (word order is a
                                    declared Track-C import: word length is
                                    algorithmic order only, NOT physical time).
  D5  `partitionAt` (+ `rseqDec`) — executable exact partition refinement.
  D6  `partitionAt_sound/complete/reps_*`, `minimal_card` — soundness,
                                    completeness, termination (= D3),
                                    quotient minimality against any adequate
                                    representation.

  Estate anchors: the refinement chain and its stabilization problem are OWNED
  by WD-2 (002_wd2_finite_distinction_carriers_and_history_escape.md §4;
  targets WD2-T2/T3/T4 [OPEN], PL-WDP002-1). This module discharges those
  statement SHAPES at formal scope in a strictly more general seed setting
  (arbitrary equivalence R, not only ker p_K); the WD-2 chain variant
  (Rₙ₊₁ = Rₙ ∩ pre Rₙ, mechanized as `WitnessedDifference.Indistinguishable`)
  is proven pointwise equal to the packet chain by `wdchain_eq_rseq`.
  Upstreaming any WD-2 ledger status change is a separate reviewed act,
  NOT performed by this packet.

  AuthorityEffect: None. Stabilization receipts and partitions are
  diagnostics; they license nothing.
-/
import «004_pcc_adequacy»

namespace PCC

universe u v w uo uy

/-! ## Classical helpers (core-only) -/

theorem not_forall' {α : Sort u} {P : α → Prop} (h : ¬ ∀ x, P x) :
    ∃ x, ¬ P x :=
  Classical.byContradiction fun hne =>
    h (fun x => Classical.byContradiction fun hnx => hne ⟨x, hnx⟩)

/-- Least-witness extraction for `Nat` predicates, hand-rolled (core-only). -/
theorem exists_least {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, m < n → ¬ P m := by
  match h with
  | ⟨n, hn⟩ =>
    have H : ∀ k, (∀ j, j < k → ¬ P j) ∨ (∃ m, P m ∧ ∀ j, j < m → ¬ P j) := by
      intro k
      induction k with
      | zero => exact Or.inl (fun j hj => absurd hj (Nat.not_lt_zero j))
      | succ k ih =>
        cases ih with
        | inl hnone =>
          haveI := Classical.propDecidable (P k)
          by_cases hk : P k
          · exact Or.inr ⟨k, hk, hnone⟩
          · refine Or.inl (fun j hj => ?_)
            haveI := Classical.propDecidable (j < k)
            by_cases hjk : j < k
            · exact hnone j hjk
            · have hjeq : j = k := by omega
              rw [hjeq]; exact hk
        | inr hex => exact Or.inr hex
    cases H (n + 1) with
    | inl hnone => exact absurd hn (hnone n (Nat.lt_succ_self n))
    | inr hex => exact hex

theorem length_pos_of_mem {α : Type u} {a : α} {l : List α} (h : a ∈ l) :
    1 ≤ l.length := by
  cases l with
  | nil => exact absurd h List.not_mem_nil
  | cons b t => simp only [List.length_cons]; omega

/-! ## Pairwise-distinct lists and the deletion counting kernel (core-only) -/

/-- Hand-rolled `Nodup` (recursive, so it destructures without lemma
support). -/
def PairwiseNe {α : Type u} : List α → Prop
  | [] => True
  | a :: l => (∀ b, b ∈ l → a ≠ b) ∧ PairwiseNe l

/-- Remove ONE occurrence of `a`. -/
def del {α : Type u} [DecidableEq α] : List α → α → List α
  | [], _ => []
  | b :: l, a => if b = a then l else b :: del l a

theorem del_length {α : Type u} [DecidableEq α] :
    ∀ (l : List α) (a : α), a ∈ l → (del l a).length + 1 = l.length
  | [], a, ha => absurd ha List.not_mem_nil
  | b :: l, a, ha => by
    by_cases hba : b = a
    · simp only [del]; rw [if_pos hba]; simp only [List.length_cons]
    · simp only [del]; rw [if_neg hba]
      have ha' : a ∈ l := by
        cases ha with
        | head => exact absurd rfl hba
        | tail _ h => exact h
      have hrec := del_length l a ha'
      simp only [List.length_cons]
      omega

theorem mem_del {α : Type u} [DecidableEq α] :
    ∀ (l : List α) (a z : α), z ∈ l → z ≠ a → z ∈ del l a
  | [], _, z, hz, _ => absurd hz List.not_mem_nil
  | b :: l, a, z, hz, hza => by
    by_cases hba : b = a
    · simp only [del]; rw [if_pos hba]
      cases hz with
      | head => exact absurd hba hza
      | tail _ h => exact h
    · simp only [del]; rw [if_neg hba]
      cases hz with
      | head => exact List.mem_cons_self ..
      | tail _ h => exact List.mem_cons_of_mem b (mem_del l a z h hza)

/-- Counting kernel: a pairwise-distinct list injecting into the members of
`M` is no longer than `M`. (`M` need not be duplicate-free.) -/
theorem length_le_of_inj_on {α : Type u} {β : Type w} [DecidableEq β]
    (f : α → β) :
    ∀ (L : List α) (M : List β),
      PairwiseNe L → (∀ a, a ∈ L → f a ∈ M) →
      (∀ a, a ∈ L → ∀ b, b ∈ L → f a = f b → a = b) →
      L.length ≤ M.length
  | [], _, _, _, _ => Nat.zero_le _
  | a :: L, M, hne, hmem, hinj => by
    have hfa : f a ∈ M := hmem a (List.mem_cons_self ..)
    have hlen := del_length M (f a) hfa
    have hrec : L.length ≤ (del M (f a)).length := by
      apply length_le_of_inj_on f L (del M (f a)) hne.2
      · intro b hb
        apply mem_del M (f a) (f b) (hmem b (List.mem_cons_of_mem a hb))
        intro hEq
        have hba : b = a :=
          hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hEq
        exact hne.1 b hb hba.symm
      · intro b hb b' hb' hEq
        exact hinj b (List.mem_cons_of_mem a hb) b'
          (List.mem_cons_of_mem a hb') hEq
    simp only [List.length_cons]
    omega

/-- Strict counting kernel: if additionally some member of `M` is missed,
the inequality is strict. -/
theorem length_lt_of_inj_on_missing {α : Type u} {β : Type w} [DecidableEq β]
    (f : α → β) (L : List α) (M : List β)
    (hne : PairwiseNe L) (hmem : ∀ a, a ∈ L → f a ∈ M)
    (hinj : ∀ a, a ∈ L → ∀ b, b ∈ L → f a = f b → a = b)
    (m₀ : β) (hm₀ : m₀ ∈ M) (hmiss : ∀ a, a ∈ L → f a ≠ m₀) :
    L.length < M.length := by
  have h1 : L.length ≤ (del M m₀).length := by
    apply length_le_of_inj_on f L (del M m₀) hne
    · exact fun a ha => mem_del M m₀ (f a) (hmem a ha) (hmiss a ha)
    · exact hinj
  have h2 := del_length M m₀ hm₀
  omega

/-! ## Canonical representatives of an equivalence over a listing -/

/-- Representative transversal: scan the listing, keep an element iff no kept
element is already related to it. Computable whenever `S` is decidable. -/
def reps {X : Type v} (S : X → X → Prop) [DecidableRel S] : List X → List X
  | [] => []
  | x :: l =>
    if ∃ t ∈ reps S l, S x t then reps S l else x :: reps S l

theorem reps_length_le {X : Type v} (S : X → X → Prop) [DecidableRel S] :
    ∀ l : List X, (reps S l).length ≤ l.length
  | [] => Nat.le_refl 0
  | x :: l => by
    have ih := reps_length_le S l
    by_cases hc : ∃ t ∈ reps S l, S x t
    · simp only [reps]; rw [if_pos hc]
      simp only [List.length_cons]; omega
    · simp only [reps]; rw [if_neg hc]
      simp only [List.length_cons]; omega

theorem reps_subset {X : Type v} (S : X → X → Prop) [DecidableRel S] :
    ∀ (l : List X) (t : X), t ∈ reps S l → t ∈ l
  | [], t, ht => absurd ht (by simp only [reps]; exact List.not_mem_nil)
  | x :: l, t, ht => by
    by_cases hc : ∃ u ∈ reps S l, S x u
    · simp only [reps] at ht; rw [if_pos hc] at ht
      exact List.mem_cons_of_mem x (reps_subset S l t ht)
    · simp only [reps] at ht; rw [if_neg hc] at ht
      cases ht with
      | head => exact List.mem_cons_self ..
      | tail _ ht' => exact List.mem_cons_of_mem x (reps_subset S l t ht')

theorem reps_covers {X : Type v} (S : X → X → Prop) [DecidableRel S]
    (hrefl : ∀ x, S x x) :
    ∀ (l : List X) (x : X), x ∈ l → ∃ t ∈ reps S l, S x t
  | [], x, hx => absurd hx List.not_mem_nil
  | y :: l, x, hx => by
    by_cases hc : ∃ u ∈ reps S l, S y u
    · simp only [reps]; rw [if_pos hc]
      cases hx with
      | head => exact hc
      | tail _ hx' => exact reps_covers S hrefl l x hx'
    · simp only [reps]; rw [if_neg hc]
      cases hx with
      | head => exact ⟨y, List.mem_cons_self .., hrefl y⟩
      | tail _ hx' =>
        match reps_covers S hrefl l x hx' with
        | ⟨t, ht, hst⟩ => exact ⟨t, List.mem_cons_of_mem y ht, hst⟩

theorem reps_related_eq {X : Type v} (S : X → X → Prop) [DecidableRel S]
    (hsymm : ∀ {a b : X}, S a b → S b a) :
    ∀ (l : List X) (a b : X), a ∈ reps S l → b ∈ reps S l → S a b → a = b
  | [], a, _, ha, _, _ =>
    absurd ha (by simp only [reps]; exact List.not_mem_nil)
  | x :: l, a, b, ha, hb, hab => by
    by_cases hc : ∃ u ∈ reps S l, S x u
    · simp only [reps] at ha hb; rw [if_pos hc] at ha hb
      exact reps_related_eq S hsymm l a b ha hb hab
    · simp only [reps] at ha hb; rw [if_neg hc] at ha hb
      cases ha with
      | head =>
        cases hb with
        | head => rfl
        | tail _ hb' => exact absurd ⟨b, hb', hab⟩ hc
      | tail _ ha' =>
        cases hb with
        | head => exact absurd ⟨a, ha', hsymm hab⟩ hc
        | tail _ hb' => exact reps_related_eq S hsymm l a b ha' hb' hab

theorem reps_pairwiseNe {X : Type v} (S : X → X → Prop) [DecidableRel S]
    (hrefl : ∀ x, S x x) :
    ∀ l : List X, PairwiseNe (reps S l)
  | [] => by simp only [reps]; exact True.intro
  | x :: l => by
    have ih := reps_pairwiseNe S hrefl l
    by_cases hc : ∃ u ∈ reps S l, S x u
    · simp only [reps]; rw [if_pos hc]; exact ih
    · simp only [reps]; rw [if_neg hc]
      refine ⟨fun b hb hxb => ?_, ih⟩
      exact hc ⟨b, hb, by rw [hxb]; exact hrefl b⟩

/-- Strict class growth: a properly finer equivalence has strictly more
representatives over a complete listing. This is the WD2-T2 counting engine. -/
theorem reps_length_lt_of_proper {X : Type v} (S T : X → X → Prop)
    [DecidableRel S] [DecidableRel T]
    (hS : Equivalence S) (hT : Equivalence T) (hsub : Sub T S)
    (xs : List X) (hxs : ∀ x, x ∈ xs)
    {a b : X} (hab : S a b) (hnab : ¬ T a b) :
    (reps S xs).length < (reps T xs).length := by
  letI : DecidableEq X := fun x y => Classical.propDecidable _
  have hcov : ∀ x : X, ∃ t ∈ reps T xs, T x t :=
    fun x => reps_covers T hT.refl xs x (hxs x)
  let f : X → X := fun x => Classical.choose (hcov x)
  have hf : ∀ x : X, f x ∈ reps T xs ∧ T x (f x) :=
    fun x => Classical.choose_spec (hcov x)
  have hinj : ∀ r, r ∈ reps S xs → ∀ r', r' ∈ reps S xs →
      f r = f r' → r = r' := by
    intro r hr r' hr' hEq
    have h1 : T r (f r) := (hf r).2
    have h2 : T r' (f r) := by rw [hEq]; exact (hf r').2
    exact reps_related_eq S (fun h => hS.symm h) xs r r' hr hr'
      (hsub _ _ (hT.trans h1 (hT.symm h2)))
  have hmem : ∀ r, r ∈ reps S xs → f r ∈ reps T xs := fun r _ => (hf r).1
  have hne : PairwiseNe (reps S xs) := reps_pairwiseNe S hS.refl xs
  have huv : f a ≠ f b := by
    intro hEq
    apply hnab
    exact hT.trans (hf a).2 (hT.symm (by rw [hEq] at *; exact (hf b).2))
  -- at most one of `f a`, `f b` is hit by `f` on the S-representatives
  haveI := Classical.propDecidable (∀ r, r ∈ reps S xs → f r ≠ f a)
  by_cases hmissA : ∀ r, r ∈ reps S xs → f r ≠ f a
  · exact length_lt_of_inj_on_missing f (reps S xs) (reps T xs) hne hmem hinj
      (f a) (hf a).1 hmissA
  · have hmissB : ∀ r, r ∈ reps S xs → f r ≠ f b := by
      match not_forall' hmissA with
      | ⟨r₁, hr₁⟩ =>
        have hr₁mem : r₁ ∈ reps S xs := by
          haveI := Classical.propDecidable (r₁ ∈ reps S xs)
          by_cases h : r₁ ∈ reps S xs
          · exact h
          · exact absurd (fun hm => absurd hm h) hr₁
        have hr₁eq : f r₁ = f a := by
          haveI := Classical.propDecidable (f r₁ = f a)
          by_cases h : f r₁ = f a
          · exact h
          · exact absurd (fun _ => h) hr₁
        intro r₂ hr₂ hEq2
        -- S-chain: r₁ ~T f a ~T a gives S r₁ a; r₂ ~T f b ~T b gives S r₂ b
        have hTr₁a : T r₁ a := by
          have := (hf r₁).2; rw [hr₁eq] at this
          exact hT.trans this (hT.symm (hf a).2)
        have hTr₂b : T r₂ b := by
          have := (hf r₂).2; rw [hEq2] at this
          exact hT.trans this (hT.symm (hf b).2)
        have hSr₁r₂ : S r₁ r₂ :=
          hS.trans (hsub _ _ hTr₁a)
            (hS.trans hab (hS.symm (hsub _ _ hTr₂b)))
        have : r₁ = r₂ :=
          reps_related_eq S (fun h => hS.symm h) xs r₁ r₂ hr₁mem hr₂ hSr₁r₂
        apply huv
        rw [← hr₁eq, this, hEq2]
    exact length_lt_of_inj_on_missing f (reps S xs) (reps T xs) hne hmem hinj
      (f b) (hf b).1 hmissB

/-! ## Words, runs, and the free-monoid action -/

section Words

variable {X : Type v} {A : Type w}

/-- Execute a word left-to-right (head letter first). -/
def run (δ : X → A → X) : List A → X → X
  | [], x => x
  | a :: word, x => run δ word (δ x a)

theorem run_append (δ : X → A → X) :
    ∀ (u v : List A) (x : X), run δ (u ++ v) x = run δ v (run δ u x)
  | [], _, _ => rfl
  | _ :: u, v, x => run_append δ u v (δ x _)

/-- The free monoid `List A` acting by execution. Multiplication is REVERSED
append so that execution order (head first) satisfies the left-action law;
words in receipts read left-to-right in execution order. Word order and word
length are a declared Track-C import (algorithmic order only, not time). -/
def freeMon (δ : X → A → X) : MAction (List A) X where
  one := []
  mul := fun u v => v ++ u
  one_mul := fun c => List.append_nil c
  mul_one := fun _ => rfl
  mul_assoc := fun a b c => (List.append_assoc c b a).symm
  act := run δ
  act_one := fun _ => rfl
  act_mul := fun c d x => run_append δ d c x

/-- The word-form core: agreement of `R` after every finite word. Pointwise
equal (definitionally) to `core (freeMon δ) R`. -/
def coreW (δ : X → A → X) (R : X → X → Prop) : X → X → Prop :=
  fun x y => ∀ w : List A, R (run δ w x) (run δ w y)

theorem coreW_eq_core_freeMon (δ : X → A → X) (R : X → X → Prop) :
    RelEq (coreW δ R) (core (freeMon δ) R) :=
  fun _ _ => Iff.rfl

/-! ## The refinement sequence -/

/-- `Rseq 0 = R`, `Rseq (n+1) x y ↔ R x y ∧ ∀ a, Rseq n (δ x a) (δ y a)`
(the frozen D-setting definition, verbatim). -/
def Rseq (δ : X → A → X) (R : X → X → Prop) : Nat → X → X → Prop
  | 0 => R
  | n + 1 => fun x y => R x y ∧ ∀ a : A, Rseq δ R n (δ x a) (δ y a)

theorem rseq_sub_seed (δ : X → A → X) (R : X → X → Prop) :
    ∀ n, Sub (Rseq δ R n) R
  | 0 => Sub.refl R
  | _ + 1 => fun _ _ h => h.1

theorem rseq_equivalence (δ : X → A → X) {R : X → X → Prop}
    (hR : Equivalence R) : ∀ n, Equivalence (Rseq δ R n)
  | 0 => hR
  | n + 1 =>
    have ih := rseq_equivalence δ hR n
    ⟨fun x => ⟨hR.refl x, fun _ => ih.refl _⟩,
     fun h => ⟨hR.symm h.1, fun a => ih.symm (h.2 a)⟩,
     fun h₁ h₂ => ⟨hR.trans h₁.1 h₂.1, fun a => ih.trans (h₁.2 a) (h₂.2 a)⟩⟩

/-- **D2 (descending).** -/
theorem rseq_succ_sub (δ : X → A → X) (R : X → X → Prop) :
    ∀ n, Sub (Rseq δ R (n + 1)) (Rseq δ R n)
  | 0 => fun _ _ h => h.1
  | n + 1 => fun _ _ h => ⟨h.1, fun a => rseq_succ_sub δ R n _ _ (h.2 a)⟩

/-- **D1.** `Rₙ` holds iff the pair stays `R`-related after every action word
of length ≤ n. -/
theorem rseq_iff_words (δ : X → A → X) (R : X → X → Prop) :
    ∀ (n : Nat) (x y : X),
      Rseq δ R n x y ↔
        ∀ w : List A, w.length ≤ n → R (run δ w x) (run δ w y) := by
  intro n
  induction n with
  | zero =>
    intro x y
    constructor
    · intro h w hw
      have hnil : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw)
      rw [hnil]; exact h
    · intro h
      exact h [] (Nat.le_refl 0)
  | succ n ih =>
    intro x y
    constructor
    · intro h w hw
      cases w with
      | nil => exact h.1
      | cons a w' =>
        have hw' : w'.length ≤ n := by
          simp only [List.length_cons] at hw; omega
        exact (ih (δ x a) (δ y a)).mp (h.2 a) w' hw'
    · intro h
      refine ⟨h [] (Nat.zero_le _), fun a => (ih (δ x a) (δ y a)).mpr ?_⟩
      intro w hw
      exact h (a :: w) (by simp only [List.length_cons]; omega)

theorem coreW_sub_rseq (δ : X → A → X) (R : X → X → Prop) (n : Nat) :
    Sub (coreW δ R) (Rseq δ R n) :=
  fun x y h => (rseq_iff_words δ R n x y).mpr (fun w _ => h w)

theorem coreW_iff_all_rseq (δ : X → A → X) (R : X → X → Prop) (x y : X) :
    coreW δ R x y ↔ ∀ n, Rseq δ R n x y := by
  constructor
  · exact fun h n => coreW_sub_rseq δ R n x y h
  · intro h w
    exact (rseq_iff_words δ R w.length x y).mp (h w.length) w (Nat.le_refl _)

/-- WD-2 chain variant (`Rₙ₊₁ = Rₙ ∩ pre Rₙ`, the shape mechanized in
`WitnessedDifference.Indistinguishable`). -/
def WDChain (δ : X → A → X) (R : X → X → Prop) : Nat → X → X → Prop
  | 0 => R
  | n + 1 => fun x y =>
      WDChain δ R n x y ∧ ∀ a : A, WDChain δ R n (δ x a) (δ y a)

/-- Estate bridge: the WD-2 chain and the frozen packet chain are pointwise
equal at every level (so results transfer verbatim between the two forms). -/
theorem wdchain_eq_rseq (δ : X → A → X) (R : X → X → Prop) :
    ∀ n, RelEq (WDChain δ R n) (Rseq δ R n)
  | 0 => fun _ _ => Iff.rfl
  | n + 1 => by
    have ih := wdchain_eq_rseq δ R n
    intro x y
    constructor
    · intro h
      exact ⟨rseq_sub_seed δ R n x y ((ih x y).mp h.1),
        fun a => (ih _ _).mp (h.2 a)⟩
    · intro h
      exact ⟨(ih x y).mpr (rseq_succ_sub δ R n x y h),
        fun a => (ih _ _).mpr (h.2 a)⟩

/-! ## Stability is absorbing and lands on the core -/

theorem rseq_stable_add (δ : X → A → X) (R : X → X → Prop) {n : Nat}
    (h : RelEq (Rseq δ R n) (Rseq δ R (n + 1))) :
    ∀ m, RelEq (Rseq δ R n) (Rseq δ R (n + m)) := by
  intro m
  induction m with
  | zero => exact fun _ _ => Iff.rfl
  | succ m ih =>
    intro x y
    constructor
    · intro hxy
      have h1 : Rseq δ R (n + 1) x y := (h x y).mp hxy
      exact ⟨h1.1, fun a => (ih _ _).mp (h1.2 a)⟩
    · intro hxy
      exact (h x y).mpr ⟨hxy.1, fun a => (ih _ _).mpr (hxy.2 a)⟩

theorem rseq_stable_ge (δ : X → A → X) (R : X → X → Prop) {n m : Nat}
    (h : RelEq (Rseq δ R n) (Rseq δ R (n + 1))) (hnm : n ≤ m) :
    RelEq (Rseq δ R n) (Rseq δ R m) := by
  have := rseq_stable_add δ R h (m - n)
  rw [Nat.add_sub_cancel' hnm] at this
  exact this

/-- **D2 (stability lands on the core).** -/
theorem rseq_stable_eq_coreW (δ : X → A → X) (R : X → X → Prop) {n : Nat}
    (h : RelEq (Rseq δ R n) (Rseq δ R (n + 1))) :
    RelEq (Rseq δ R n) (coreW δ R) := by
  intro x y
  constructor
  · intro hxy w
    have hw : Rseq δ R (n + w.length) x y :=
      (rseq_stable_add δ R h w.length x y).mp hxy
    exact (rseq_iff_words δ R (n + w.length) x y).mp hw w (Nat.le_add_left _ _)
  · intro hc
    exact coreW_sub_rseq δ R n x y hc

/-! ## D3 — stabilization bounds -/

/-- **D3 (master bound).** Over any complete listing `xs`, the chain
stabilizes at some index `k` with `k + k₀ ≤ xs.length`, where `k₀` is the
number of seed classes (length of the seed transversal). This is the WD2-T2
bound shape `|S| − |S/R₀|`, proved at formal scope. -/
theorem rseq_stabilizes_master (δ : X → A → X) {R : X → X → Prop}
    [instR : DecidableRel R] (hR : Equivalence R)
    (xs : List X) (hxs : ∀ x, x ∈ xs) (x₀ : X) :
    ∃ k, k + (reps R xs).length ≤ xs.length ∧
      RelEq (Rseq δ R k) (Rseq δ R (k + 1)) := by
  have instDec : ∀ n : Nat, DecidableRel (Rseq δ R n) :=
    fun _ x y => Classical.propDecidable _
  -- class-count at each level, always with the classical instance; the
  -- level-0 count is bridged to the statement's `reps R xs` (which uses the
  -- theorem's own instance) PROPOSITIONALLY by `hg0_eq` below, via
  -- instance-irrelevance of `reps` (if_pos/if_neg do not inspect the
  -- Decidable witness)
  let g : Nat → Nat := fun n => (@reps X (Rseq δ R n) (instDec n) xs).length
  have hg_le : ∀ n, g n ≤ xs.length :=
    fun n => @reps_length_le X (Rseq δ R n) (instDec n) xs
  have hg0_pos : 1 ≤ g 0 := by
    match @reps_covers X (Rseq δ R 0) (instDec 0) hR.refl xs x₀ (hxs x₀) with
    | ⟨t, ht, _⟩ => exact length_pos_of_mem ht
  -- the statement's seed count equals g 0 (instances differ only in the
  -- Decidable argument; both decide the same propositions, so the scans agree)
  have hg0_eq : (reps R xs).length = g 0 := by
    have : ∀ (l : List X) (i₁ i₂ : DecidableRel R),
        (@reps X R i₁ l) = (@reps X R i₂ l) := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons x l ih =>
        intro i₁ i₂
        simp only [reps]
        rw [ih i₁ i₂]
        by_cases hc : ∃ t ∈ @reps X R i₂ l, R x t
        · rw [if_pos hc, if_pos hc]
        · rw [if_neg hc, if_neg hc]
    exact congrArg List.length (this xs instR (instDec 0))
  -- strict growth at every unstable level
  have hstrict : ∀ k, ¬ RelEq (Rseq δ R k) (Rseq δ R (k + 1)) →
      g k < g (k + 1) := by
    intro k hk
    have hpair : ∃ a b, Rseq δ R k a b ∧ ¬ Rseq δ R (k + 1) a b := by
      match not_forall' hk with
      | ⟨x, hx⟩ =>
        match not_forall' hx with
        | ⟨y, hy⟩ =>
          haveI := Classical.propDecidable (Rseq δ R (k + 1) x y)
          by_cases hq : Rseq δ R (k + 1) x y
          · exact absurd
              ⟨fun _ => hq, fun _ => rseq_succ_sub δ R k x y hq⟩ hy
          · haveI := Classical.propDecidable (Rseq δ R k x y)
            by_cases hp : Rseq δ R k x y
            · exact ⟨x, y, hp, hq⟩
            · exact absurd
                ⟨fun h => absurd h hp, fun h => absurd h hq⟩ hy
    match hpair with
    | ⟨a, b, hab, hnab⟩ =>
      exact @reps_length_lt_of_proper X (Rseq δ R k) (Rseq δ R (k + 1))
        (instDec k) (instDec (k + 1))
        (rseq_equivalence δ hR k) (rseq_equivalence δ hR (k + 1))
        (rseq_succ_sub δ R k) xs hxs a b hab hnab
  -- growth accumulates
  have hgrow : ∀ n, (∀ k, k < n → ¬ RelEq (Rseq δ R k) (Rseq δ R (k + 1))) →
      n + g 0 ≤ g n := by
    intro n
    induction n with
    | zero => intro _; omega
    | succ n ih =>
      intro hall
      have h1 : n + g 0 ≤ g n := ih (fun k hk => hall k (by omega))
      have h2 : g n < g (n + 1) := hstrict n (hall n (Nat.lt_succ_self n))
      omega
  -- conclude by contradiction
  apply Classical.byContradiction
  intro hcon
  have hns : ∀ k, k + (reps R xs).length ≤ xs.length →
      ¬ RelEq (Rseq δ R k) (Rseq δ R (k + 1)) :=
    fun k hk hst => hcon ⟨k, hk, hst⟩
  have hN : (xs.length + 1 - g 0) + g 0 ≤ g (xs.length + 1 - g 0) := by
    apply hgrow
    intro k hk
    apply hns
    rw [hg0_eq]
    have := hg_le 0
    omega
  have := hg_le (xs.length + 1 - g 0)
  have := hg0_pos
  omega

/-- **D3 (proposed bound is CORRECT).** `R_{|X|−1}` is already the core:
stabilization occurs no later than index `xs.length − 1`. -/
theorem rseq_stab_card_sub_one (δ : X → A → X) {R : X → X → Prop}
    [DecidableRel R] (hR : Equivalence R)
    (xs : List X) (hxs : ∀ x, x ∈ xs) (x₀ : X) :
    RelEq (Rseq δ R (xs.length - 1)) (coreW δ R) := by
  match rseq_stabilizes_master δ hR xs hxs x₀ with
  | ⟨k, hk, hst⟩ =>
    have hg0_pos : 1 ≤ (reps R xs).length := by
      match reps_covers R hR.refl xs x₀ (hxs x₀) with
      | ⟨t, ht, _⟩ => exact length_pos_of_mem ht
    have hkle : k ≤ xs.length - 1 := by omega
    exact (RelEq.symm' (rseq_stable_ge δ R hst hkle)).trans'
      (rseq_stable_eq_coreW δ R hst)

/-- **D3 (proposed bound is NOT SHARP — replacement).** For `|X| ≥ 2` the
core is already reached at index `|X| − 2`. Hence `|X| − 1` is never attained
on a carrier with at least two states; the sharp uniform bound is
`max(|X| − 2, 0)` (attainment of `|X| − 2` is mechanized in the
counterexample module on the 4-state peeling chain). -/
theorem rseq_stab_card_sub_two (δ : X → A → X) {R : X → X → Prop}
    [DecidableRel R] (hR : Equivalence R)
    (xs : List X) (hxs : ∀ x, x ∈ xs) (h2 : 2 ≤ xs.length) :
    RelEq (Rseq δ R (xs.length - 2)) (coreW δ R) := by
  have hx₀ : ∃ x₀ : X, True := by
    cases xs with
    | nil => simp at h2
    | cons y _ => exact ⟨y, True.intro⟩
  match hx₀ with
  | ⟨x₀, _⟩ =>
    by_cases hg : 2 ≤ (reps R xs).length
    · match rseq_stabilizes_master δ hR xs hxs x₀ with
      | ⟨k, hk, hst⟩ =>
        have hkle : k ≤ xs.length - 2 := by omega
        exact (RelEq.symm' (rseq_stable_ge δ R hst hkle)).trans'
          (rseq_stable_eq_coreW δ R hst)
    · -- ≤ 1 seed class over a complete listing: R is total, stable at 0
      have hg0_pos : 1 ≤ (reps R xs).length := by
        match reps_covers R hR.refl xs x₀ (hxs x₀) with
        | ⟨t, ht, _⟩ => exact length_pos_of_mem ht
      have hone : (reps R xs).length = 1 := by omega
      have hmem1 : ∀ a b : X, a ∈ reps R xs → b ∈ reps R xs → a = b := by
        intro a b ha hb
        cases hrp : reps R xs with
        | nil => rw [hrp] at ha; exact absurd ha List.not_mem_nil
        | cons c t =>
          have : t.length = 0 := by
            rw [hrp] at hone; simp only [List.length_cons] at hone; omega
          have ht0 : t = [] := List.eq_nil_of_length_eq_zero this
          rw [hrp, ht0] at ha hb
          cases ha with
          | head =>
            cases hb with
            | head => rfl
            | tail _ hb' => exact absurd hb' List.not_mem_nil
          | tail _ ha' => exact absurd ha' List.not_mem_nil
      have htot : ∀ x y : X, R x y := by
        intro x y
        match reps_covers R hR.refl xs x (hxs x),
          reps_covers R hR.refl xs y (hxs y) with
        | ⟨t, ht, hxt⟩, ⟨t', ht', hyt'⟩ =>
          have hteq : t = t' := hmem1 t t' ht ht'
          rw [hteq] at hxt
          exact hR.trans hxt (hR.symm hyt')
      have hst0 : RelEq (Rseq δ R 0) (Rseq δ R 1) := by
        intro x y
        constructor
        · intro hxy
          exact ⟨hxy, fun _ => htot _ _⟩
        · intro hxy
          exact hxy.1
      exact (RelEq.symm' (rseq_stable_ge δ R hst0 (Nat.zero_le _))).trans'
        (rseq_stable_eq_coreW δ R hst0)

/-! ## D4 — shortest distinguishing words -/

/-- **D4.** Every pair removed by the core has a concrete SHORTEST
distinguishing word `w`: `w` separates the pair, every strictly shorter word
keeps it `R`-related, and `w.length` is exactly the least refuting level of
the chain. Word length is algorithmic order, not time. -/
theorem shortest_witness (δ : X → A → X) (R : X → X → Prop) (x y : X)
    (h : ¬ coreW δ R x y) :
    ∃ w : List A,
      ¬ R (run δ w x) (run δ w y) ∧
      (∀ v : List A, v.length < w.length → R (run δ v x) (run δ v y)) ∧
      (∀ m, m < w.length → Rseq δ R m x y) ∧
      ¬ Rseq δ R w.length x y := by
  have hex : ∃ w : List A, ¬ R (run δ w x) (run δ w y) := not_forall' h
  have hlev : ∃ n, ¬ Rseq δ R n x y := by
    match hex with
    | ⟨w, hw⟩ =>
      exact ⟨w.length, fun hr =>
        hw ((rseq_iff_words δ R w.length x y).mp hr w (Nat.le_refl _))⟩
  match exists_least hlev with
  | ⟨n₀, hn₀, hmin⟩ =>
    have hword : ∃ w : List A, w.length ≤ n₀ ∧ ¬ R (run δ w x) (run δ w y) := by
      apply Classical.byContradiction
      intro hno
      apply hn₀
      apply (rseq_iff_words δ R n₀ x y).mpr
      intro w hw
      apply Classical.byContradiction
      intro hbad
      exact hno ⟨w, hw, hbad⟩
    match hword with
    | ⟨w, hwlen, hwbad⟩ =>
      have hwlev : ¬ Rseq δ R w.length x y := fun hr =>
        hwbad ((rseq_iff_words δ R w.length x y).mp hr w (Nat.le_refl _))
      have hweq : w.length = n₀ := by
        have : ¬ w.length < n₀ := fun hlt => hmin w.length hlt hwlev
        omega
      refine ⟨w, hwbad, ?_, ?_, hwlev⟩
      · intro v hv
        apply Classical.byContradiction
        intro hvbad
        have hnv : ¬ Rseq δ R v.length x y := fun hr =>
          hvbad ((rseq_iff_words δ R v.length x y).mp hr v (Nat.le_refl _))
        exact hmin v.length (by omega) hnv
      · intro m hm
        exact Classical.byContradiction (hmin m (by omega))

/-- **D4 (bounded).** The shortest distinguishing word has length
≤ `|X| − 1`; see `shortest_witness_bound_sub_two` for the mechanized
`≤ |X| − 2` form once `|X| ≥ 2`. -/
theorem shortest_witness_bound (δ : X → A → X) {R : X → X → Prop}
    [DecidableRel R] (hR : Equivalence R)
    (xs : List X) (hxs : ∀ x, x ∈ xs) (x y : X)
    (h : ¬ coreW δ R x y) :
    ∃ w : List A,
      w.length ≤ xs.length - 1 ∧
      ¬ R (run δ w x) (run δ w y) ∧
      (∀ v : List A, v.length < w.length → R (run δ v x) (run δ v y)) := by
  match shortest_witness δ R x y h with
  | ⟨w, hbad, hshort, hbelow, hlev⟩ =>
    refine ⟨w, ?_, hbad, hshort⟩
    apply Classical.byContradiction
    intro hgt
    have hlt : xs.length - 1 < w.length := by omega
    have hstab : Rseq δ R (xs.length - 1) x y := hbelow _ hlt
    have hcore : coreW δ R x y :=
      (rseq_stab_card_sub_one δ hR xs hxs x x y).mp hstab
    exact h hcore

/-- **D4 (sharpened bound).** Once `|X| ≥ 2`, the shortest distinguishing
word has length ≤ `|X| − 2` (via the sharpened stabilization bound). -/
theorem shortest_witness_bound_sub_two (δ : X → A → X) {R : X → X → Prop}
    [DecidableRel R] (hR : Equivalence R)
    (xs : List X) (hxs : ∀ x, x ∈ xs) (h2 : 2 ≤ xs.length) (x y : X)
    (h : ¬ coreW δ R x y) :
    ∃ w : List A,
      w.length ≤ xs.length - 2 ∧
      ¬ R (run δ w x) (run δ w y) ∧
      (∀ v : List A, v.length < w.length → R (run δ v x) (run δ v y)) := by
  match shortest_witness δ R x y h with
  | ⟨w, hbad, hshort, hbelow, _⟩ =>
    refine ⟨w, ?_, hbad, hshort⟩
    apply Classical.byContradiction
    intro hgt
    have hlt : xs.length - 2 < w.length := by omega
    have hstab : Rseq δ R (xs.length - 2) x y := hbelow _ hlt
    have hcore : coreW δ R x y :=
      (rseq_stab_card_sub_two δ hR xs hxs h2 x y).mp hstab
    exact h hcore

/-! ## D5 — executable partition refinement -/

/-- Decision procedure for `Rseq` over a completely-listed alphabet. -/
@[reducible] def rseqDec (δ : X → A → X) (R : X → X → Prop) [DecidableRel R]
    (as : List A) (has : ∀ a, a ∈ as) :
    ∀ n, DecidableRel (Rseq δ R n)
  | 0, x, y => inferInstanceAs (Decidable (R x y))
  | n + 1, x, y =>
    letI : ∀ a, Decidable (Rseq δ R n (δ x a) (δ y a)) :=
      fun a => rseqDec δ R as has n (δ x a) (δ y a)
    letI : Decidable (∀ a ∈ as, Rseq δ R n (δ x a) (δ y a)) :=
      List.decidableBAll _ as
    decidable_of_iff (R x y ∧ ∀ a ∈ as, Rseq δ R n (δ x a) (δ y a))
      (Iff.intro
        (fun hc => ⟨hc.1, fun a => hc.2 a (has a)⟩)
        (fun hc => ⟨hc.1, fun a _ => hc.2 a⟩))

/-- The full level-`n` class of a representative `r`, in listing order. -/
def classAt (δ : X → A → X) (R : X → X → Prop) [DecidableRel R]
    (as : List A) (has : ∀ a, a ∈ as) (xs : List X) (n : Nat) (r : X) :
    List X :=
  letI := rseqDec δ R as has n
  xs.filter (fun x => decide (Rseq δ R n r x))

/-- The canonical level-`n` representative transversal, in listing order. -/
def repsAt (δ : X → A → X) (R : X → X → Prop) [DecidableRel R]
    (as : List A) (has : ∀ a, a ∈ as) (xs : List X) (n : Nat) : List X :=
  letI := rseqDec δ R as has n
  reps (Rseq δ R n) xs

/-- **D5.** Executable exact partition at refinement level `n`: canonical
representatives, then the full class of each representative, in listing
order. Deterministic; replayed and receipted by the packet's Python mirror. -/
def partitionAt (δ : X → A → X) (R : X → X → Prop) [DecidableRel R]
    (as : List A) (has : ∀ a, a ∈ as) (xs : List X) (n : Nat) :
    List (List X) :=
  (repsAt δ R as has xs n).map (classAt δ R as has xs n)

/-- **D6 (soundness).** Membership in an emitted class is exactly listing
membership plus level-`n` equivalence with the class representative.
(The proof is independent of the particular `Decidable` instance.) -/
theorem classAt_mem (δ : X → A → X) (R : X → X → Prop) [DecidableRel R]
    (as : List A) (has : ∀ a, a ∈ as) (xs : List X) (n : Nat) (r x : X) :
    x ∈ classAt δ R as has xs n r ↔ (x ∈ xs ∧ Rseq δ R n r x) := by
  simp only [classAt]
  letI := rseqDec δ R as has n
  constructor
  · intro hx
    have h1 := List.mem_filter.mp hx
    exact ⟨h1.1, of_decide_eq_true h1.2⟩
  · intro hx
    exact List.mem_filter.mpr ⟨hx.1, decide_eq_true hx.2⟩

/-- **D6 (completeness).** Every listed state lands in some emitted class. -/
theorem partitionAt_complete (δ : X → A → X) (R : X → X → Prop)
    [DecidableRel R] (hR : Equivalence R)
    (as : List A) (has : ∀ a, a ∈ as) (xs : List X) (hxs : ∀ x, x ∈ xs)
    (n : Nat) (x : X) :
    ∃ cls ∈ partitionAt δ R as has xs n, x ∈ cls := by
  have hcov : ∃ r ∈ repsAt δ R as has xs n, Rseq δ R n x r := by
    simp only [repsAt]
    letI := rseqDec δ R as has n
    exact reps_covers (Rseq δ R n) (rseq_equivalence δ hR n).refl xs x (hxs x)
  match hcov with
  | ⟨r, hr, hxr⟩ =>
    refine ⟨classAt δ R as has xs n r, List.mem_map.mpr ⟨r, hr, rfl⟩, ?_⟩
    exact (classAt_mem δ R as has xs n r x).mpr
      ⟨hxs x, (rseq_equivalence δ hR n).symm hxr⟩

/-- Transport a pointwise-bounded check over a complete listing to full
`RelEq` (used to promote finite `decide` receipts to stability facts). -/
theorem relEq_of_ball {X' : Type v} {S T : X' → X' → Prop}
    (xs : List X') (hxs : ∀ x, x ∈ xs)
    (h : ∀ x ∈ xs, ∀ y ∈ xs, (S x y ↔ T x y)) : RelEq S T :=
  fun x y => h x (hxs x) y (hxs y)

/-! ## D6 — quotient minimality against any adequate representation -/

/-- **D6 (minimality) / B5 (finite form).** The number of behavioral classes
(`B_o = coreW` classes, counted by the canonical transversal over a complete
listing) is at most the state count of ANY adequate surjective representation
with a completely-listed carrier. -/
theorem minimal_card {O' : Type uo} {Y' : Type uy}
    (δ : X → A → X) (o : X → O') (p : X → Y')
    (_hp : Surj p) (had : Adequate (freeMon δ) o p)
    [DecidableRel (bo (freeMon δ) o)]
    (xs : List X) (_hxs : ∀ x, x ∈ xs)
    (ys : List Y') (hys : ∀ b, b ∈ ys) :
    (reps (bo (freeMon δ) o) xs).length ≤ ys.length := by
  letI : DecidableEq Y' := fun a b => Classical.propDecidable _
  apply length_le_of_inj_on p (reps (bo (freeMon δ) o) xs) ys
  · exact reps_pairwiseNe _ (bo_equivalence _ o).refl xs
  · exact fun a _ => hys (p a)
  · intro a ha b hb hEq
    exact reps_related_eq _ (fun h => (bo_equivalence (freeMon δ) o).symm h)
      xs a b ha hb (adequate_ker_sub_bo (freeMon δ) o had a b hEq)

end Words
end PCC
