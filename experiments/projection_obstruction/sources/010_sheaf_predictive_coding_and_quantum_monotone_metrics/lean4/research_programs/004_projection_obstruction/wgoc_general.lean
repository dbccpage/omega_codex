/-
  WGOC packet — round-3 general-scope closures.

  Packet: WGOC-20260730. Frozen statements:
  research/proof_packets/wgoc_witness_observer_convergence/001_frozen_formal_statements.md

  This module closes obligations that rounds 1–2 left OPEN or mechanized only
  at a single carrier. Each section states what it closes and against which
  ledger row.

    §A  W5c-c  — the number of STRICT transitions along an ACTUAL fold run is
                 bounded by `|X| − k₀`. Round 2 recorded this as `[OPEN]`,
                 noting that W5a bounds a chain strict at EVERY index while a
                 fold is not such a chain (W4d makes a repeated probe a no-op).
                 The gap is closed here by counting only the strict indices.
    §C  NGd    — the no-go is proved for ANY carrier containing three distinct
                 elements, not just `Fin 3`; and the two-element boundary is
                 likewise generalized. Together these make the `|X| ≥ 3` scope
                 a theorem rather than a census observation.
    §D  NGg    — "the outcome type does not select the observer" is proved at
                 general scope: any carrier with three distinct elements and
                 any outcome type with two distinct values.

  AuthorityEffect: None. Closing an obligation is evidence, not a license.
-/
import «004_wgoc_nogo»

namespace WGOC

open PCC

universe u v w uI

variable {C : Type u} {X : Type v} {I : Type uI} {O : I → Type w}

/-! ## §A — W5c-c: the strict-transition budget of an actual fold run -/

/-- `reps` depends on the relation only up to pointwise equality. Needed
because two levels of a fold can be pointwise equal while carrying different
decidability instances. -/
theorem reps_congr (S T : X → X → Prop) [DecidableRel S] [DecidableRel T]
    (h : RelEq S T) : ∀ l : List X, reps S l = reps T l
  | [] => rfl
  | x :: l => by
    have ih := reps_congr S T h l
    by_cases hc : ∃ t ∈ reps S l, S x t
    · have hc' : ∃ t ∈ reps T l, T x t := by
        match hc with
        | ⟨t, ht, hst⟩ => exact ⟨t, ih ▸ ht, (h x t).mp hst⟩
      simp only [reps]
      rw [if_pos hc, if_pos hc']
      exact ih
    · have hc' : ¬ ∃ t ∈ reps T l, T x t := by
        intro hcc
        match hcc with
        | ⟨t, ht, htt⟩ => exact hc ⟨t, ih ▸ ht, (h x t).mpr htt⟩
      simp only [reps]
      rw [if_neg hc, if_neg hc']
      rw [ih]

/-- **Non-strict counterpart of PCC's `reps_length_lt_of_proper`.** A finer
equivalence has at least as many representatives — no strictness required.
This is the lemma the fold needs, because a fold step may legitimately change
nothing (W4d: re-admitting a probe is a no-op). -/
theorem reps_length_le_of_sub (S T : X → X → Prop)
    [DecidableRel S] [DecidableRel T]
    (hS : Equivalence S) (hT : Equivalence T) (hsub : Sub T S)
    (xs : List X) (hxs : ∀ x : X, x ∈ xs) :
    (reps S xs).length ≤ (reps T xs).length := by
  letI : DecidableEq X := fun x y => Classical.propDecidable _
  have hcov : ∀ x : X, ∃ t ∈ reps T xs, T x t :=
    fun x => reps_covers T hT.refl xs x (hxs x)
  let f : X → X := fun x => Classical.choose (hcov x)
  have hf : ∀ x : X, f x ∈ reps T xs ∧ T x (f x) :=
    fun x => Classical.choose_spec (hcov x)
  have hinj : ∀ r, r ∈ reps S xs → ∀ r', r' ∈ reps S xs →
      f r = f r' → r = r' := by
    intro r hr r' hr' hEq2
    have h1 : T r (f r) := (hf r).2
    have h2 : T r' (f r) := by rw [hEq2]; exact (hf r').2
    exact reps_related_eq S (fun h => hS.symm h) xs r r' hr hr'
      (hsub _ _ (hT.trans h1 (hT.symm h2)))
  exact length_le_of_inj_on f (reps S xs) (reps T xs)
    (reps_pairwiseNe S hS.refl xs) (fun r _ => (hf r).1) hinj

/-- Representative count is monotone along a descending chain, over a range.
No step is required to be strict. -/
theorem reps_mono_range (E : Nat → X → X → Prop)
    [inst : ∀ j, DecidableRel (E j)] (hEq : ∀ j, Equivalence (E j))
    (xs : List X) (hxs : ∀ x : X, x ∈ xs) :
    ∀ (a b : Nat), a ≤ b → (∀ j, a ≤ j → j < b → Sub (E (j + 1)) (E j)) →
      (reps (E a) xs).length ≤ (reps (E b) xs).length := by
  intro a b
  induction b with
  | zero =>
    intro hab _
    have ha : a = 0 := Nat.le_zero.mp hab
    rw [ha]
    exact Nat.le_refl _
  | succ k ih =>
    intro hab hsub
    by_cases h : a ≤ k
    · have h1 := ih h (fun j hj hjk => hsub j hj (Nat.lt_succ_of_lt hjk))
      have h2 : (reps (E k) xs).length ≤ (reps (E (k + 1)) xs).length :=
        reps_length_le_of_sub (E k) (E (k + 1)) (hEq k) (hEq (k + 1))
          (hsub k h (Nat.lt_succ_self k)) xs hxs
      omega
    · have ha : a = k + 1 := by omega
      rw [ha]
      exact Nat.le_refl _

/-- **W5c-c (abstract form).** Let `E` be a descending chain of equivalences
over a complete listing, and let `g` enumerate `m` STRICTLY INCREASING indices
below `n` at each of which the chain properly refines. Then

    `m + k₀ ≤ #reps(E n)`.

Only the enumerated indices are required to be strict — every other step may
change nothing. This is exactly what W5a could not say. -/
theorem strict_enum_bound (E : Nat → X → X → Prop)
    [inst : ∀ j, DecidableRel (E j)] (hEq : ∀ j, Equivalence (E j))
    (xs : List X) (hxs : ∀ x : X, x ∈ xs) :
    ∀ (m n : Nat) (g : Nat → Nat),
      (∀ j, j < n → Sub (E (j + 1)) (E j)) →
      (∀ i, i < m → g i < n) →
      (∀ i j, i < j → j < m → g i < g j) →
      (∀ i, i < m → ∃ a b, E (g i) a b ∧ ¬ E (g i + 1) a b) →
      m + (reps (E 0) xs).length ≤ (reps (E n) xs).length := by
  intro m
  induction m with
  | zero =>
    intro n g hsub _ _ _
    have := reps_mono_range E hEq xs hxs 0 n (Nat.zero_le n)
      (fun j _ hjn => hsub j hjn)
    omega
  | succ k ih =>
    intro n g hsub hlt hinc hstr
    have hgk : g k < n := hlt k (Nat.lt_succ_self k)
    have hIH := ih (g k) g
      (fun j hj => hsub j (Nat.lt_trans hj hgk))
      (fun i hik => hinc i k hik (Nat.lt_succ_self k))
      (fun i j hij hjk => hinc i j hij (Nat.lt_succ_of_lt hjk))
      (fun i hik => hstr i (Nat.lt_succ_of_lt hik))
    have hjump : (reps (E (g k)) xs).length < (reps (E (g k + 1)) xs).length := by
      match hstr k (Nat.lt_succ_self k) with
      | ⟨a, b, hab, hnab⟩ =>
        exact reps_length_lt_of_proper (E (g k)) (E (g k + 1)) (hEq (g k))
          (hEq (g k + 1)) (hsub (g k) hgk) xs hxs hab hnab
    have htail := reps_mono_range E hEq xs hxs (g k + 1) n hgk
      (fun j _ hjn => hsub j hjn)
    omega

/-- **W5c-c (carrier form).** The same bound against the listing length —
`|X|` for a duplicate-free listing. -/
theorem strict_enum_le_card (E : Nat → X → X → Prop)
    [inst : ∀ j, DecidableRel (E j)] (hEq : ∀ j, Equivalence (E j))
    (xs : List X) (hxs : ∀ x : X, x ∈ xs)
    (m n : Nat) (g : Nat → Nat)
    (hsub : ∀ j, j < n → Sub (E (j + 1)) (E j))
    (hlt : ∀ i, i < m → g i < n)
    (hinc : ∀ i j, i < j → j < m → g i < g j)
    (hstr : ∀ i, i < m → ∃ a b, E (g i) a b ∧ ¬ E (g i + 1) a b) :
    m + (reps (E 0) xs).length ≤ xs.length :=
  Nat.le_trans (strict_enum_bound E hEq xs hxs m n g hsub hlt hinc hstr)
    (reps_length_le (E n) xs)

/-! ### The actual fold run -/

/-- The `j`-th stage of a fold: the update folded over the first `j` admitted
probes. This is the `Nat`-reindexing of the `List`-indexed run that round 2
recorded as missing. -/
def foldChain (M : MAction C X) (d : (i : I) → X → O i) (E : X → X → Prop)
    (l : List I) (j : Nat) : X → X → Prop :=
  updateFold M d E (l.take j)

@[simp] theorem foldChain_zero (M : MAction C X) (d : (i : I) → X → O i)
    (E : X → X → Prop) (l : List I) : foldChain M d E l 0 = E :=
  rfl

/-- Folding preserves equivalence. -/
theorem updateFold_equivalence (M : MAction C X) (d : (i : I) → X → O i) :
    ∀ (l : List I) (E : X → X → Prop), Equivalence E →
      Equivalence (updateFold M d E l)
  | [], _, hE => hE
  | i :: l, E, hE =>
    updateFold_equivalence M d l (witnessUpdate M (d i) E)
      (witnessUpdate_equivalence M (d i) hE)

theorem foldChain_equivalence (M : MAction C X) (d : (i : I) → X → O i)
    {E : X → X → Prop} (hE : Equivalence E) (l : List I) (j : Nat) :
    Equivalence (foldChain M d E l j) :=
  updateFold_equivalence M d (l.take j) E hE

/-- A longer prefix contains everything a shorter one does. -/
theorem mem_take_mono (i : I) :
    ∀ (l : List I) (j : Nat), i ∈ l.take j → i ∈ l.take (j + 1) := by
  intro l
  induction l with
  | nil => intro j h; rw [List.take_nil] at h; exact absurd h List.not_mem_nil
  | cons a t ih =>
    intro j h
    cases j with
    | zero => exact absurd h (by simp)
    | succ k =>
      simp only [List.take_succ_cons] at h ⊢
      cases h with
      | head => exact List.mem_cons_self ..
      | tail _ h' => exact List.mem_cons_of_mem a (ih k h')

/-- The fold chain descends: each admitted probe can only refine. -/
theorem foldChain_sub (M : MAction C X) (d : (i : I) → X → O i)
    {E : X → X → Prop} (hE : Invariant M E) (l : List I) (j : Nat) :
    Sub (foldChain M d E l (j + 1)) (foldChain M d E l j) := by
  intro x y h
  have h1 := (updateFold_eq_foldNF M d (l.take (j + 1)) E hE x y).mp h
  refine (updateFold_eq_foldNF M d (l.take j) E hE x y).mpr ⟨h1.1, ?_⟩
  exact fun i hi => h1.2 i (mem_take_mono i l j hi)

/-- **W5c-c — CLOSED.** For an actual fold run from an invariant equivalence
seed over an admitted probe list `l`, the number of STRICT transitions is
bounded by `|X| − k₀`, stated subtraction-free against the listing length.

This is the row round 2 typed `[OPEN]`. The two obligations it named are
discharged here: strict-subsequence extraction (the enumeration `g` names only
the strict stages, and every other stage is permitted to be a no-op) and
`Nat`-reindexing of the `List`-indexed run (`foldChain`). -/
theorem fold_strict_steps_bound (M : MAction C X) (d : (i : I) → X → O i)
    {E : X → X → Prop} (hEinv : Invariant M E) (hEeq : Equivalence E)
    (xs : List X) (hxs : ∀ x : X, x ∈ xs) (l : List I)
    [instC : ∀ j : Nat, DecidableRel (foldChain M d E l j)]
    (m n : Nat) (g : Nat → Nat)
    (hlt : ∀ i, i < m → g i < n)
    (hinc : ∀ i j, i < j → j < m → g i < g j)
    (hstr : ∀ i, i < m → ∃ a b, foldChain M d E l (g i) a b ∧
      ¬ foldChain M d E l (g i + 1) a b) :
    m + (reps (foldChain M d E l 0) xs).length ≤ xs.length :=
  strict_enum_le_card (foldChain M d E l)
    (fun j => foldChain_equivalence M d hEeq l j) xs hxs m n g
    (fun j _ => foldChain_sub M d hEinv l j) hlt hinc hstr

/-! ## §C — NGd at general scope

Round 2 recorded NGd as mechanized at `Fin 3` only, with the `Fin2..Fin6`
census as computational evidence rather than proof. This section replaces the
census with a theorem, and proves something stronger than "`Fin n` for
`n ≥ 3`": the no-go holds for ANY carrier containing three distinct elements.
The two-element boundary is generalized the same way, so the dichotomy is
sharp and carrier-independent.
-/

namespace GeneralNoGo

/-- The bare separation constraint at an arbitrary carrier and named pair: an
equivalence that merely refuses to relate `a` and `b`. -/
def SepPair {X : Type v} (a b : X) (E : X → X → Prop) : Prop :=
  Equivalence E ∧ ¬ E a b

/-- The equivalence relating exactly `u` and `v` off the diagonal. -/
def pairRel {X : Type v} (u v : X) : X → X → Prop :=
  fun x y => x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)

theorem pairRel_equivalence {X : Type v} (u v : X) :
    Equivalence (pairRel u v) := by
  refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
  · intro x y h
    match h with
    | Or.inl hxy => exact Or.inl hxy.symm
    | Or.inr (Or.inl ⟨hx, hy⟩) => exact Or.inr (Or.inr ⟨hy, hx⟩)
    | Or.inr (Or.inr ⟨hx, hy⟩) => exact Or.inr (Or.inl ⟨hy, hx⟩)
  · intro x y z hxy hyz
    match hxy with
    | Or.inl hxy => rw [hxy]; exact hyz
    | Or.inr (Or.inl ⟨hx, hy⟩) =>
      match hyz with
      | Or.inl hyz => exact Or.inr (Or.inl ⟨hx, hyz ▸ hy⟩)
      | Or.inr (Or.inl ⟨hy', hz⟩) =>
        exact Or.inl (by rw [hx, ← hy', hy, hz])
      | Or.inr (Or.inr ⟨_, hz⟩) => exact Or.inl (by rw [hx, hz])
    | Or.inr (Or.inr ⟨hx, hy⟩) =>
      match hyz with
      | Or.inl hyz => exact Or.inr (Or.inr ⟨hx, hyz ▸ hy⟩)
      | Or.inr (Or.inl ⟨_, hz⟩) => exact Or.inl (by rw [hx, hz])
      | Or.inr (Or.inr ⟨hy', hz⟩) =>
        exact Or.inl (by rw [hx, ← hy', hy, hz])

theorem pairRel_pair {X : Type v} (u v : X) : pairRel u v u v :=
  Or.inr (Or.inl ⟨rfl, rfl⟩)

theorem pairRel_not_pair {X : Type v} {u v a b : X}
    (hab : a ≠ b) (h1 : ¬ (a = u ∧ b = v)) (h2 : ¬ (a = v ∧ b = u)) :
    ¬ pairRel u v a b := by
  intro h
  match h with
  | Or.inl hx => exact hab hx
  | Or.inr (Or.inl hx) => exact h1 hx
  | Or.inr (Or.inr hx) => exact h2 hx

/-- **NGd, GENERAL CARRIER.** On any carrier containing three distinct
elements `a`, `b`, `c`, the bare constraint "do not relate `a` and `b`" has NO
greatest solution.

Proof: `pairRel a c` and `pairRel b c` are both solutions (each relates one
off-diagonal pair, and neither is `{a, b}`). A greatest `G` would contain
both, hence relate `a ∼ c` and `c ∼ b`, hence `a ∼ b` by transitivity —
contradicting `SepPair a b G`.

Strictly generalizes the round-1 `Fin 3` statement: no finiteness, no
decidability, no `Fin`. -/
theorem no_greatest_of_three {X : Type v} (a b c : X)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ ∃ G : X → X → Prop, SepPair a b G ∧ ∀ F, SepPair a b F → Sub F G := by
  intro h
  match h with
  | ⟨G, hG, hmax⟩ =>
    have hP : SepPair a b (pairRel a c) :=
      ⟨pairRel_equivalence a c,
       pairRel_not_pair hab (fun hx => hbc hx.2) (fun hx => hac hx.1)⟩
    have hQ : SepPair a b (pairRel b c) :=
      ⟨pairRel_equivalence b c,
       pairRel_not_pair hab (fun hx => hab hx.1) (fun hx => hac hx.1)⟩
    have hGac : G a c := hmax _ hP a c (pairRel_pair a c)
    have hGcb : G c b :=
      hmax _ hQ c b ((pairRel_equivalence b c).symm (pairRel_pair b c))
    exact hG.2 (hG.1.trans hGac hGcb)

/-- **NGd for `Fin n`, every `n ≥ 3`.** The census rows `Fin3..Fin6` in the
round-2 annex are now instances of a theorem, not evidence for one. -/
theorem no_greatest_fin (n : Nat) (hn : 3 ≤ n) :
    ¬ ∃ G : Fin n → Fin n → Prop,
        SepPair (⟨0, by omega⟩ : Fin n) (⟨1, by omega⟩ : Fin n) G ∧
        ∀ F, SepPair (⟨0, by omega⟩ : Fin n) (⟨1, by omega⟩ : Fin n) F →
          Sub F G :=
  no_greatest_of_three _ _ (⟨2, by omega⟩ : Fin n)
    (fun h => by simpa using congrArg Fin.val h)
    (fun h => by simpa using congrArg Fin.val h)
    (fun h => by simpa using congrArg Fin.val h)

/-- **The two-element boundary, GENERAL CARRIER.** When every state is `a` or
`b`, the bare constraint DOES have a greatest solution — equality. So the
no-go genuinely begins at three states; it is not a universal law about bare
difference. Generalizes `Fin2Boundary` off `Fin 2`. -/
theorem exists_greatest_of_two {X : Type v} (a b : X)
    (h2 : ∀ x : X, x = a ∨ x = b) (hab : a ≠ b) :
    ∃ G : X → X → Prop, SepPair a b G ∧ ∀ F, SepPair a b F → Sub F G := by
  refine ⟨fun x y => x = y, ⟨⟨fun _ => rfl, Eq.symm, Eq.trans⟩, hab⟩, ?_⟩
  intro F hF x y hxy
  match h2 x, h2 y with
  | Or.inl hx, Or.inl hy => rw [hx, hy]
  | Or.inl hx, Or.inr hy =>
    exact absurd (by rw [← hx, ← hy]; exact hxy) hF.2
  | Or.inr hx, Or.inl hy =>
    exact absurd (hF.1.symm (by rw [← hy, ← hx]; exact hxy)) hF.2
  | Or.inr hx, Or.inr hy => rw [hx, hy]

/-- The dichotomy in one statement: two states ⇒ a greatest solution exists;
three distinct states ⇒ none does. -/
theorem bare_difference_dichotomy {X : Type v} (a b : X) (hab : a ≠ b) :
    ((∀ x : X, x = a ∨ x = b) →
      ∃ G : X → X → Prop, SepPair a b G ∧ ∀ F, SepPair a b F → Sub F G) ∧
    (∀ c : X, a ≠ c → b ≠ c →
      ¬ ∃ G : X → X → Prop, SepPair a b G ∧ ∀ F, SepPair a b F → Sub F G) :=
  ⟨fun h2 => exists_greatest_of_two a b h2 hab,
   fun c hac hbc => no_greatest_of_three a b c hab hac hbc⟩

end GeneralNoGo

/-! ## §D — NGg at general scope

Round 2 established at `Fin 3` that the outcome TYPE does not select the
observer. Here that is proved for an arbitrary carrier with three distinct
states and an arbitrary outcome type with two distinct values.
-/

namespace GeneralNGg

variable {X : Type v} {O' : Type w}

/-- Probe reporting `hi` at `b` and `lo` elsewhere — so it places `c` with
`a`. -/
def probeB [DecidableEq X] (b : X) (lo hi : O') : X → O' :=
  fun x => if x = b then hi else lo

/-- Probe reporting `hi` at `a` and `lo` elsewhere — so it places `c` with
`b`. -/
def probeA [DecidableEq X] (a : X) (lo hi : O') : X → O' :=
  fun x => if x = a then hi else lo

/-- **NGg, GENERAL SCOPE.** Any carrier with three distinct states, any
outcome type with two distinct values. The probes `probeB` and `probeA` have
the SAME outcome type and BOTH separate the named pair `(a, b)` — yet the
observers they induce are incomparable.

So the outcome type selects nothing, and neither does the separated pair.
What selects the observer is the total assignment: `probeB` gives `c` the
value it gives `a`, while `probeA` gives `c` the value it gives `b`. The bare
constraint says nothing about `c`, and that free placement is the entire
difference between the two observers. -/
theorem outcome_type_does_not_select_general [DecidableEq X]
    (a b c : X) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (lo hi : O') (hlohi : lo ≠ hi) :
    (probeB b lo hi a ≠ probeB b lo hi b) ∧
    (probeA a lo hi a ≠ probeA a lo hi b) ∧
    (probeB b lo hi c = probeB b lo hi a) ∧
    (probeA a lo hi c = probeA a lo hi b) ∧
    ¬ Sub (kerF (probeB b lo hi)) (kerF (probeA a lo hi)) ∧
    ¬ Sub (kerF (probeA a lo hi)) (kerF (probeB b lo hi)) ∧
    ¬ RelEq (kerF (probeB b lo hi)) (kerF (probeA a lo hi)) := by
  have hba : b ≠ a := fun h => hab h.symm
  have hca : c ≠ a := fun h => hac h.symm
  have hcb : c ≠ b := fun h => hbc h.symm
  have hBa : probeB b lo hi a = lo := by simp [probeB, hab]
  have hBb : probeB b lo hi b = hi := by simp [probeB]
  have hBc : probeB b lo hi c = lo := by simp [probeB, hcb]
  have hAa : probeA a lo hi a = hi := by simp [probeA]
  have hAb : probeA a lo hi b = lo := by simp [probeA, hba]
  have hAc : probeA a lo hi c = lo := by simp [probeA, hca]
  refine ⟨by rw [hBa, hBb]; exact hlohi,
          by rw [hAa, hAb]; exact fun h => hlohi h.symm,
          by rw [hBc, hBa], by rw [hAc, hAb], ?_, ?_, ?_⟩
  · intro hsub
    have h1 : probeA a lo hi a = probeA a lo hi c :=
      hsub a c (by show probeB b lo hi a = probeB b lo hi c; rw [hBa, hBc])
    rw [hAa, hAc] at h1
    exact hlohi h1.symm
  · intro hsub
    have h1 : probeB b lo hi b = probeB b lo hi c :=
      hsub b c (by show probeA a lo hi b = probeA a lo hi c; rw [hAb, hAc])
    rw [hBb, hBc] at h1
    exact hlohi h1.symm
  · intro heq
    have hac' : kerF (probeB b lo hi) a c := by
      show probeB b lo hi a = probeB b lo hi c
      rw [hBa, hBc]
    have h1 : probeA a lo hi a = probeA a lo hi c := (heq a c).mp hac'
    rw [hAa, hAc] at h1
    exact hlohi h1.symm

end GeneralNGg

/-! ## §B — W5b sharpness at every carrier size

Round 2 recorded attainment of the `|X| − k₀` bound as mechanized only at
`|X| = 3` (ledger FC5, open for `|X| ≥ 4`). Here the peeling family is built
for every `m`, so the bound is attained at every carrier size.

The family is `E j x y :↔ x = y ∨ (j ≤ x.val ∧ j ≤ y.val)`: level `j` has
peeled off states `0, …, j-1` as singletons and keeps the rest merged. `E 0`
is total (one class) and `E (m-1)` is equality, with a strict step at every
index between.
-/

namespace GeneralSharp

/-- Canonical complete listing of `Fin m`. -/
def finList : (m : Nat) → List (Fin m)
  | 0 => []
  | m + 1 => ⟨0, Nat.succ_pos m⟩ :: (finList m).map Fin.succ

theorem finList_length : ∀ m : Nat, (finList m).length = m
  | 0 => rfl
  | m + 1 => by
    simp only [finList, List.length_cons, List.length_map]
    rw [finList_length m]

theorem finList_complete : ∀ (m : Nat) (x : Fin m), x ∈ finList m
  | 0, x => absurd x.isLt (Nat.not_lt_zero _)
  | m + 1, ⟨0, _⟩ => List.mem_cons_self ..
  | m + 1, ⟨k + 1, hk⟩ => by
    refine List.mem_cons_of_mem _ ?_
    have hmem : (⟨k, Nat.lt_of_succ_lt_succ hk⟩ : Fin m) ∈ finList m :=
      finList_complete m _
    have : Fin.succ (⟨k, Nat.lt_of_succ_lt_succ hk⟩ : Fin m) ∈
        (finList m).map Fin.succ := List.mem_map_of_mem hmem
    exact this

/-- The peeling chain on `Fin m`. -/
def peel (m : Nat) (j : Nat) : Fin m → Fin m → Prop :=
  fun x y => x = y ∨ (j ≤ x.val ∧ j ≤ y.val)

instance (m j : Nat) : DecidableRel (peel m j) := by
  intro x y
  unfold peel
  exact inferInstance

theorem peel_equivalence (m j : Nat) : Equivalence (peel m j) := by
  refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
  · intro x y h
    match h with
    | Or.inl hxy => exact Or.inl hxy.symm
    | Or.inr ⟨hx, hy⟩ => exact Or.inr ⟨hy, hx⟩
  · intro x y z hxy hyz
    match hxy, hyz with
    | Or.inl hxy, _ => rw [hxy]; exact hyz
    | Or.inr ⟨hx, _⟩, Or.inl hyz => exact Or.inr ⟨hx, hyz ▸ ‹j ≤ y.val›⟩
    | Or.inr ⟨hx, _⟩, Or.inr ⟨_, hz⟩ => exact Or.inr ⟨hx, hz⟩

/-- `E 0` is the total relation. -/
theorem peel_zero (m : Nat) : RelEq (peel m 0) (topRel : Fin m → Fin m → Prop) :=
  fun _ _ => ⟨fun _ => True.intro,
    fun _ => Or.inr ⟨Nat.zero_le _, Nat.zero_le _⟩⟩

/-- The chain descends. -/
theorem peel_sub (m j : Nat) : Sub (peel m (j + 1)) (peel m j) := by
  intro x y h
  match h with
  | Or.inl hxy => exact Or.inl hxy
  | Or.inr ⟨hx, hy⟩ =>
    exact Or.inr ⟨Nat.le_of_succ_le hx, Nat.le_of_succ_le hy⟩

/-- Every step below `m - 1` is strict: level `j` still merges `j` with
`j + 1`, level `j + 1` does not. -/
theorem peel_strict (m j : Nat) (hj : j + 1 < m) :
    ∃ a b, peel m j a b ∧ ¬ peel m (j + 1) a b := by
  refine ⟨⟨j, Nat.lt_of_succ_lt hj⟩, ⟨j + 1, hj⟩, Or.inr ⟨Nat.le_refl _,
    Nat.le_succ j⟩, ?_⟩
  intro h
  match h with
  | Or.inl hxy =>
    -- `Fin.val ⟨k, _⟩` is definitionally `k`; ascribe so `omega` sees it
    have hv : (j : Nat) = j + 1 := congrArg Fin.val hxy
    omega
  | Or.inr ⟨hx, _⟩ =>
    have hx' : j + 1 ≤ j := hx
    omega

/-- **W5b, EVERY carrier size.** On `Fin m` with `m ≥ 1` the peeling chain
performs `m - 1` strict refinements from a one-class seed over the complete
listing of length `m`, so

    `(m - 1) + k₀ = m = length (finList m)`

and the W5a bound is ATTAINED. Round 2 had this only at `m = 3`; ledger row
FC5 is therefore closed for every `m`. -/
theorem bound_attained_general (m : Nat) (hm : 1 ≤ m) :
    (reps (peel m 0) (finList m)).length = 1 ∧
    (finList m).length = m ∧
    (∀ j, j < m - 1 → Sub (peel m (j + 1)) (peel m j)) ∧
    (∀ j, j < m - 1 → ∃ a b, peel m j a b ∧ ¬ peel m (j + 1) a b) ∧
    (m - 1) + (reps (peel m 0) (finList m)).length = (finList m).length := by
  have hk0 : (reps (peel m 0) (finList m)).length = 1 := by
    letI : DecidableRel (topRel : Fin m → Fin m → Prop) :=
      fun _ _ => inferInstanceAs (Decidable True)
    rw [reps_congr (peel m 0) topRel (peel_zero m) (finList m)]
    exact topRel_reps_length (finList m) (finList_complete m)
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hm⟩
  refine ⟨hk0, finList_length m, fun j _ => peel_sub m j,
    fun j hj => peel_strict m j (by omega), ?_⟩
  rw [hk0, finList_length m]
  omega

/-- Consistency with W5a: the exhibited chain satisfies the bound it
attains. -/
theorem bound_attained_consistent (m : Nat) (hm : 1 ≤ m) :
    (m - 1) + (reps (peel m 0) (finList m)).length ≤ (finList m).length :=
  strict_chain_bound (peel m) (peel_equivalence m) (finList m)
    (finList_complete m) (m - 1) (fun j _ => peel_sub m j)
    (fun j hj => peel_strict m j (by omega))

end GeneralSharp

end WGOC
