/-
  DtaReconstruction.lean

  The DTA addendum to the tensor-geometry experiment: a finite
  determinedness theorem for candidate reconstruction rules, the
  fixed-width message bound for exact demand recovery inside one
  fiber, and the finite examples that separate the three notions the
  DTA/WSC-style work conflates (recovery of observed data, the next
  demanded output, identity of the generating rule).

  REUSE, stated before any claim. The general theorems behind this
  file already exist in the canonical Aleph development and are NOT
  reproved here under new names:

  * `Aleph.Discovery.FiberDescent.factors_iff_fiberConstant`
    (`fm/lean/Aleph/0.2.3.1.3.FiberDescent.lean`): a demand factors
    through a report iff it is constant on the report's fibers,
    under `[Nonempty Q]`; the exact boundary without that hypothesis
    is `Aleph.Discovery.FiberWidth.
    factors_iff_recoverable_and_nonempty_of_nonempty_report`
    (`fm/lean/Aleph/0.2.1.3.1.FiberWidth.lean`), and the
    choice-free realized-image form is
    `Aleph.Obstruction.realized_fiber_decode_iff`
    (`fm/lean/Aleph/0.0.0.0.3.Obstruction.lean`).
  * `Aleph.Discovery.FiberWidth.exists_side_fin_recoverable_iff`,
    `exists_side_binary_recoverable_iff` and `binary_width_minimal`
    (same file): a side record into `Fin k` (resp. `Fin (2^b)`)
    repairs a report iff `k` (resp. `2^b`) is at least the maximum
    number of distinct demand values in a fiber, with sufficiency
    by explicit within-fiber indexing (`idxOf`).

  What this file adds is the DTA instantiation and its finite
  witnesses, in this package's standalone style (compare
  `FiniteObstruction.lean`, which likewise proves the finite
  obstruction core without importing the aggregate): candidate
  rules are functions, the training observation is the list of a
  rule's values on the training inputs, the compatible class of an
  observation is its fiber, and the decoder is demanded only on
  attained observations (an `Option`-valued decoder), so no choice
  and no default value is needed. The total-decoder form is stated
  separately, with the default value supplied explicitly as data
  (the canonical version takes it from `[Nonempty Q]` by choice;
  see `determined_total_decoder`). The counting lemma
  (`attained_length_le`) is the list form of the necessity half of
  the canonical width theorem, proved here constructively because
  core's `List.Nodup.length_le_of_subset` routes through
  `Classical.choice`, which this package's axiom audit excludes.

  Lean 4 core only: no Mathlib, no `sorry` / `admit` / `axiom` /
  `native_decide`. AuthorityEffect: None.
-/

/-! ## 0. List helpers (constructive; core's versions carry choice) -/

/-- Filtering preserves `Nodup`. Proved by induction: core's
    ready-made route to the counting results below
    (`List.Nodup.length_le_of_subset`) depends on
    `Classical.choice`. -/
theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons a t ih =>
    intro h
    rw [List.nodup_cons] at h
    rw [List.filter_cons]
    cases hp : p a with
    | false => exact ih h.2
    | true =>
      simp only [↓reduceIte, List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      intro hmem
      exact h.1 ((List.mem_filter.mp hmem).1)

/-- The two halves of a Boolean split exhaust the list. -/
theorem length_filter_add_not {α : Type} (p : α → Bool) :
    ∀ (l : List α),
      (l.filter p).length + (l.filter (fun a => !(p a))).length
        = l.length := by
  intro l
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.filter_cons, List.filter_cons]
    cases hp : p a <;>
      simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false,
        ↓reduceIte, List.length_cons] <;> omega

/-- A duplicate-free list all of whose elements are equal has at
    most one element. -/
theorem length_le_one_of_all_eq {Q : Type} (c : Q) :
    ∀ {l : List Q}, l.Nodup → (∀ v ∈ l, v = c) → l.length ≤ 1 := by
  intro l
  cases l with
  | nil => intro _ _; exact Nat.zero_le _
  | cons a t =>
    cases t with
    | nil => intro _ _; exact Nat.le_refl 1
    | cons b u =>
      intro hnod hall
      exfalso
      rw [List.nodup_cons] at hnod
      apply hnod.1
      have ha : a = c := hall a (List.mem_cons_self)
      have hb : b = c := hall b (List.mem_cons_of_mem a (List.mem_cons_self))
      rw [ha, ← hb]
      exact List.mem_cons_self

/-! ## 1. The counting lemma (necessity half of the message bound)

If every value of a duplicate-free list is attained by a decoder
`dec : Fin k → Option Q`, the list has at most `k` elements. This
is the finite pigeonhole in decoder form; the proof is the
top-value split: values attained at the top code either are the
single top value or are attained below it. -/

theorem attained_length_le {Q : Type} [DecidableEq Q] :
    ∀ (k : Nat) (dec : Fin k → Option Q) (l : List Q),
      l.Nodup → (∀ v ∈ l, ∃ m, dec m = some v) → l.length ≤ k := by
  intro k
  induction k with
  | zero =>
    intro dec l _ hatt
    cases l with
    | nil => exact Nat.zero_le _
    | cons v _ =>
      obtain ⟨m, -⟩ := hatt v (List.mem_cons_self)
      exact absurd m.isLt (Nat.not_lt_zero _)
  | succ k ih =>
    intro dec l hnod hatt
    cases hdec : dec ⟨k, Nat.lt_succ_self k⟩ with
    | none =>
      -- No value is attained at the top code; drop to `Fin k`.
      have hle : l.length ≤ k :=
        ih (fun j => dec (Fin.castSucc j)) l hnod (by
          intro v hv
          obtain ⟨m, hm⟩ := hatt v hv
          have hmtop : m ≠ ⟨k, Nat.lt_succ_self k⟩ := by
            intro e
            rw [e, hdec] at hm
            cases hm
          have hval : m.val < k := by
            have hlt := m.isLt
            have hne : m.val ≠ k := fun e => hmtop (Fin.ext e)
            omega
          refine ⟨⟨m.val, hval⟩, ?_⟩
          have hcast : Fin.castSucc ⟨m.val, hval⟩ = m := Fin.ext rfl
          rw [hcast]
          exact hm)
      omega
    | some t₀ =>
      -- Split the list at the top value `t₀`.
      let p : Q → Bool := fun v => decide (v = t₀)
      have hp : ∀ v, p v = decide (v = t₀) := fun v => rfl
      have hsplit := length_filter_add_not p l
      have htop_le : (l.filter p).length ≤ 1 := by
        apply length_le_one_of_all_eq t₀ (nodup_filter p hnod)
        intro v hv
        have hv2 := (List.mem_filter.mp hv).2
        rw [hp v] at hv2
        exact of_decide_eq_true hv2
      have hrest_le : (l.filter (fun v => !(p v))).length ≤ k := by
        apply ih (fun j => dec (Fin.castSucc j)) _
          (nodup_filter _ hnod)
        intro v hv
        have hvne : v ≠ t₀ := by
          have hv2 := (List.mem_filter.mp hv).2
          rw [hp v] at hv2
          have hv3 : decide (v = t₀) = false := by
            cases h4 : decide (v = t₀) with
            | true => rw [h4] at hv2; cases hv2
            | false => rfl
          exact decide_eq_false_iff_not.mp hv3
        obtain ⟨m, hm⟩ := hatt v (List.mem_filter.mp hv).1
        have hmtop : m ≠ ⟨k, Nat.lt_succ_self k⟩ := by
          intro e
          rw [e, hdec] at hm
          exact hvne (Option.some.inj hm).symm
        have hval : m.val < k := by
          have hlt := m.isLt
          have hne : m.val ≠ k := fun e => hmtop (Fin.ext e)
          omega
        refine ⟨⟨m.val, hval⟩, ?_⟩
        have hcast : Fin.castSucc ⟨m.val, hval⟩ = m := Fin.ext rfl
        rw [hcast]
        exact hm
      omega

/-! ## 2. Explicit finite indexing (sufficiency half)

`idxOf` is the position of the first occurrence; the decoder is
list lookup at that position. (The canonical development's
sufficiency construction is the same device:
`Aleph.Discovery.FiberWidth.idxOf`.) -/

/-- Position of the first occurrence of `a` in `l` (`0` if absent). -/
def idxOf {Q : Type} [DecidableEq Q] (a : Q) : List Q → Nat
  | [] => 0
  | b :: t => if a = b then 0 else idxOf a t + 1

theorem idxOf_lt_length {Q : Type} [DecidableEq Q] {a : Q} :
    ∀ {l : List Q}, a ∈ l → idxOf a l < l.length := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons b t ih =>
    intro h
    by_cases hab : a = b
    · simp [idxOf, hab]
    · have ht : a ∈ t := by
        cases List.mem_cons.mp h with
        | inl he => exact absurd he hab
        | inr ht => exact ht
      simp only [idxOf, hab, ↓reduceIte, List.length_cons]
      exact Nat.succ_lt_succ (ih ht)

theorem getElem?_idxOf {Q : Type} [DecidableEq Q] {a : Q} :
    ∀ {l : List Q}, a ∈ l → l[idxOf a l]? = some a := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons b t ih =>
    intro h
    by_cases hab : a = b
    · simp [idxOf, hab]
    · have ht : a ∈ t := by
        cases List.mem_cons.mp h with
        | inl he => exact absurd he hab
        | inr ht => exact ht
      simp only [idxOf, hab, ↓reduceIte]
      rw [List.getElem?_cons_succ]
      exact ih ht

/-! ## 3. First representatives of a fiber's demand values

For a list `rs` of rules and a demand `need`, `firstReps` keeps the
first rule attaining each demand value. Its `need`-image is the
list of distinct demanded values: duplicate-free, and covering
every value attained in `rs`. -/

/-- First representatives, with the values already seen carried
    along. Structural recursion on the rule list. -/
def firstRepsAux {R Q : Type} [DecidableEq Q] (need : R → Q)
    (seen : List Q) : List R → List R
  | [] => []
  | r :: t =>
    if need r ∈ seen then firstRepsAux need seen t
    else r :: firstRepsAux need (need r :: seen) t

/-- First representatives of the demand values of `rs`. -/
def firstReps {R Q : Type} [DecidableEq Q] (need : R → Q)
    (rs : List R) : List R :=
  firstRepsAux need [] rs

/-- The distinct demanded values of `rs`, in first-attainment
    order. `fiberWidth` is their number: the `W` of the bound. -/
def fiberVals {R Q : Type} [DecidableEq Q] (need : R → Q)
    (rs : List R) : List Q :=
  (firstReps need rs).map need

theorem firstRepsAux_sub {R Q : Type} [DecidableEq Q]
    (need : R → Q) :
    ∀ (seen : List Q) (rs : List R),
      ∀ x ∈ firstRepsAux need seen rs, x ∈ rs := by
  intro seen rs
  induction rs generalizing seen with
  | nil => intro x hx; exact absurd hx (by simp [firstRepsAux])
  | cons r t ih =>
    intro x hx
    by_cases hmem : need r ∈ seen
    · simp only [firstRepsAux, hmem, ↓reduceIte] at hx
      exact List.mem_cons_of_mem r (ih seen x hx)
    · simp only [firstRepsAux, hmem, ↓reduceIte] at hx
      cases List.mem_cons.mp hx with
      | inl he => rw [he]; exact List.mem_cons_self
      | inr ht => exact List.mem_cons_of_mem r (ih _ x ht)

theorem firstRepsAux_mem_map {R Q : Type} [DecidableEq Q]
    (need : R → Q) :
    ∀ (seen : List Q) (rs : List R) (v : Q),
      v ∈ (firstRepsAux need seen rs).map need →
        v ∉ seen ∧ ∃ r ∈ rs, need r = v := by
  intro seen rs
  induction rs generalizing seen with
  | nil => intro v hv; exact absurd hv (by simp [firstRepsAux])
  | cons r t ih =>
    intro v hv
    by_cases hmem : need r ∈ seen
    · simp only [firstRepsAux, hmem, ↓reduceIte] at hv
      obtain ⟨hns, r', hr', hnr'⟩ := ih seen v hv
      exact ⟨hns, r', List.mem_cons_of_mem r hr', hnr'⟩
    · simp only [firstRepsAux, hmem, ↓reduceIte, List.map_cons] at hv
      cases List.mem_cons.mp hv with
      | inl he =>
        refine ⟨?_, r, List.mem_cons_self, he.symm⟩
        intro h
        apply hmem
        rw [← he]
        exact h
      | inr ht =>
        obtain ⟨hns, r', hr', hnr'⟩ := ih (need r :: seen) v ht
        refine ⟨?_, r', List.mem_cons_of_mem r hr', hnr'⟩
        intro h
        exact hns (List.mem_cons_of_mem (need r) h)

theorem firstRepsAux_nodup_map {R Q : Type} [DecidableEq Q]
    (need : R → Q) :
    ∀ (seen : List Q) (rs : List R),
      ((firstRepsAux need seen rs).map need).Nodup := by
  intro seen rs
  induction rs generalizing seen with
  | nil => exact List.nodup_nil
  | cons r t ih =>
    by_cases hmem : need r ∈ seen
    · simp only [firstRepsAux, hmem, ↓reduceIte]
      exact ih seen
    · simp only [firstRepsAux, hmem, ↓reduceIte, List.map_cons,
        List.nodup_cons]
      refine ⟨?_, ih (need r :: seen)⟩
      intro hmem2
      obtain ⟨hns, -⟩ := firstRepsAux_mem_map need (need r :: seen) t
        (need r) hmem2
      exact hns (List.mem_cons_self)

theorem firstRepsAux_cover {R Q : Type} [DecidableEq Q]
    (need : R → Q) :
    ∀ (seen : List Q) (rs : List R) (r : R), r ∈ rs →
      need r ∈ seen ∨
        need r ∈ (firstRepsAux need seen rs).map need := by
  intro seen rs
  induction rs generalizing seen with
  | nil => intro r hr; cases hr
  | cons a t ih =>
    intro r hr
    cases List.mem_cons.mp hr with
    | inl he =>
      by_cases hmem : need a ∈ seen
      · left
        rw [he]
        exact hmem
      · right
        rw [he]
        simp only [firstRepsAux, hmem, ↓reduceIte]
        exact List.mem_cons_self
    | inr ht =>
      by_cases hmem : need a ∈ seen
      · simp only [firstRepsAux, hmem, ↓reduceIte]
        exact ih seen r ht
      · simp only [firstRepsAux, hmem, ↓reduceIte, List.map_cons]
        cases ih (need a :: seen) r ht with
        | inl h =>
          cases List.mem_cons.mp h with
          | inl he2 =>
            exact Or.inr (List.mem_cons.mpr (Or.inl he2))
          | inr ht2 => exact Or.inl ht2
        | inr h =>
          exact Or.inr (List.mem_cons.mpr (Or.inr h))

/-- The fiber's value list is duplicate-free. -/
theorem fiberVals_nodup {R Q : Type} [DecidableEq Q]
    (need : R → Q) (rs : List R) : (fiberVals need rs).Nodup :=
  firstRepsAux_nodup_map need [] rs

/-- Every demanded value attained in `rs` is in the fiber's value
    list. -/
theorem need_mem_fiberVals {R Q : Type} [DecidableEq Q]
    (need : R → Q) {rs : List R} {r : R} (hr : r ∈ rs) :
    need r ∈ fiberVals need rs := by
  cases firstRepsAux_cover need [] rs r hr with
  | inl h => cases h
  | inr h => exact h

/-! ## 4. The message bound inside one fiber

`rs` is one fiber: a list of rules sharing one training
observation (compatibility is §5's relation; the bound itself only
needs the shared observation through the correctness hypothesis).
A *message scheme* is `msg : R → Fin k` with a decoder
`dec : Fin k → Option Q` recovering the demanded value of every
rule in the fiber. The codebooks — the value list `fiberVals` on
the sufficiency side, the pair `(msg, dec)` itself on the
necessity side — are separate data, charged separately in the
paper; they are not part of the `k`. -/

/-- Necessity: any correct message scheme for the fiber has
    `k ≥ W`, where `W` is the number of distinct demanded values
    in the fiber. Equivalently, a fixed-width message of `b` bits
    (`k = 2^b`) requires `W ≤ 2^b`. This is the counting half of
    the canonical `exists_side_fin_recoverable_iff`, in decoder
    form. -/
theorem message_necessary {R Q : Type} [DecidableEq Q]
    (need : R → Q) (rs : List R) {k : Nat}
    (msg : R → Fin k) (dec : Fin k → Option Q)
    (hcor : ∀ r ∈ rs, dec (msg r) = some (need r)) :
    (fiberVals need rs).length ≤ k := by
  apply attained_length_le k dec (fiberVals need rs)
    (fiberVals_nodup need rs)
  intro v hv
  obtain ⟨-, r, hr, hnr⟩ :=
    firstRepsAux_mem_map need [] rs v hv
  exact ⟨msg r, by rw [hcor r hr, hnr]⟩

/-- The index message: the position of a rule's demanded value in
    the fiber's value list, or `0` for rules whose value is not in
    the list (in particular, off the fiber). -/
def idxMsg {R Q : Type} [DecidableEq Q] (need : R → Q)
    (rs : List R) {k : Nat}
    (hk : (fiberVals need rs).length ≤ k) (hk0 : 0 < k)
    (r : R) : Fin k :=
  if h : need r ∈ fiberVals need rs then
    ⟨idxOf (need r) (fiberVals need rs),
      Nat.lt_of_lt_of_le (idxOf_lt_length h) hk⟩
  else ⟨0, hk0⟩

theorem idxMsg_val {R Q : Type} [DecidableEq Q] (need : R → Q)
    (rs : List R) {k : Nat}
    (hk : (fiberVals need rs).length ≤ k) (hk0 : 0 < k) {r : R}
    (hmem : need r ∈ fiberVals need rs) :
    (idxMsg need rs hk hk0 r).val
      = idxOf (need r) (fiberVals need rs) := by
  have h : idxMsg need rs hk hk0 r
      = ⟨idxOf (need r) (fiberVals need rs),
          Nat.lt_of_lt_of_le (idxOf_lt_length hmem) hk⟩ := by
    simp only [idxMsg, hmem, ↓reduceDIte]
  rw [h]

/-- Sufficiency, by explicit finite indexing: if `W ≤ k`, the
    scheme `msg r = idxOf (need r) (fiberVals)` with decoder
    `dec j = fiberVals[j]?` is correct on the whole fiber. The
    codebook is the value list `fiberVals` itself; constructing or
    discovering it is charged separately (it is a scan of the
    fiber), not inside `k`. The hypothesis `0 < k` is the matched
    nonemptiness the total-function form needs (a message type
    `Fin 0` has no values at all); the bits form below discharges
    it since `2^b ≥ 1`. -/
theorem message_sufficient {R Q : Type} [DecidableEq Q]
    (need : R → Q) (rs : List R) {k : Nat}
    (hk : (fiberVals need rs).length ≤ k) (hk0 : 0 < k) :
    ∃ (msg : R → Fin k) (dec : Fin k → Option Q),
      ∀ r ∈ rs, dec (msg r) = some (need r) := by
  refine ⟨idxMsg need rs hk hk0,
    fun j => (fiberVals need rs)[j.val]?, ?_⟩
  intro r hr
  have hmem : need r ∈ fiberVals need rs :=
    need_mem_fiberVals need hr
  dsimp only
  rw [idxMsg_val need rs hk hk0 hmem]
  exact getElem?_idxOf hmem

/-- Positivity of `2^b`, proved standalone: proving it inline
    inside `message_bits_iff` would make the induction tactic
    revert the fiber hypotheses into its motive and drag
    `Classical.choice` (via `omega` on the compound goal) into
    the axiom audit. -/
theorem two_pow_pos (b : Nat) : 0 < 2 ^ b := by
  induction b with
  | zero => exact Nat.one_pos
  | succ b ih => rw [Nat.pow_succ]; omega

/-- The bound in bits: a `b`-bit fixed-width message recovers the
    fiber's demanded values iff `W ≤ 2^b`. (The minimal such `b`
    is `⌈log₂ W⌉` for `W ≥ 2`, `0` for `W ≤ 1`: the canonical
    form is `Aleph.Discovery.FiberWidth.binary_width_minimal`.)
    The hypothesis `1 ≤ W` is the addendum's "at least one case":
    an empty fiber attains no values and the bound is vacuous
    there. -/
theorem message_bits_iff {R Q : Type} [DecidableEq Q]
    (need : R → Q) (rs : List R) (b : Nat) :
    (∃ (msg : R → Fin (2 ^ b)) (dec : Fin (2 ^ b) → Option Q),
      ∀ r ∈ rs, dec (msg r) = some (need r))
      ↔ (fiberVals need rs).length ≤ 2 ^ b := by
  constructor
  · rintro ⟨msg, dec, hcor⟩
    exact message_necessary need rs msg dec hcor
  · intro hk
    exact message_sufficient need rs hk (two_pow_pos b)

/-! ## 5. Determinedness for candidate reconstruction rules

A *rule* is a function `In → Out`. The *training observation* of a
rule is the list of its values on the training inputs. The
*compatible class* of an attained observation is the fiber of
`obs train` over it. The *demand* at a new input `x` is the value
`r x`.

The demanded answer is *determined* when a decoder defined on
attained observations recovers it for every compatible rule. The
decoder's domain is exactly the attained observations (an
`Option`-valued decoder, `none` off the domain); no choice
assumption is made. Compare the canonical total-decoder form
(`factors_iff_fiberConstant`), whose decoder is total and which
therefore needs a default demand value for unattained
observations. -/

/-- The training observation of a rule: its values on the training
    inputs, in order. -/
def obs {In Out : Type} (train : List In) (r : In → Out) :
    List Out :=
  train.map r

/-- The demand at `x` is constant on every compatible class:
    any two rules in the family with the same training observation
    give the same demanded value. This is fiber constancy of the
    demand over the observation, restricted to the family — the
    DTA form of `FiberConstant`. -/
def DemandConstant {In Out : Type} (rules : List (In → Out))
    (train : List In) (x : In) : Prop :=
  ∀ r₁ ∈ rules, ∀ r₂ ∈ rules,
    obs train r₁ = obs train r₂ → r₁ x = r₂ x

/-- Determinedness: some decoder on attained observations
    recovers the demanded value of every rule in the family. -/
def Determined {In Out : Type} [DecidableEq Out]
    (rules : List (In → Out)) (train : List In) (x : In) : Prop :=
  ∃ d : List Out → Option Out,
    ∀ r ∈ rules, d (obs train r) = some (r x)

/-- The first-match decoder: the demanded value of the first rule
    in the family whose training observation matches. Evaluating
    it is a scan of the family — that scan is the separator's
    evaluation cost, charged as discovery in the paper, and it is
    exactly what the fiber-constancy *witness* does not provide
    (see §6). -/
def decodeFirst {In Out : Type} [DecidableEq Out]
    (train : List In) (x : In) :
    List (In → Out) → List Out → Option Out
  | [], _ => none
  | r :: t, o =>
    if obs train r = o then some (r x) else decodeFirst train x t o

theorem decodeFirst_correct {In Out : Type} [DecidableEq Out]
    {rules : List (In → Out)} {train : List In} {x : In}
    (hconst : DemandConstant rules train x) :
    ∀ r ∈ rules,
      decodeFirst train x rules (obs train r) = some (r x) := by
  induction rules with
  | nil => intro r hr; cases hr
  | cons a t ih =>
    intro r hr
    have hconst_t : DemandConstant t train x := by
      intro r₁ hr₁ r₂ hr₂ h
      exact hconst r₁ (List.mem_cons_of_mem a hr₁)
        r₂ (List.mem_cons_of_mem a hr₂) h
    rw [decodeFirst]
    cases hr with
    | head _ =>
      simp only [↓reduceIte]
    | tail _ hr' =>
      by_cases hmatch : obs train a = obs train r
      · have hval : a x = r x := hconst a (List.mem_cons_self) r
          (List.mem_cons_of_mem a hr') hmatch
        simp only [hval, hmatch, ↓reduceIte]
      · simp only [hmatch, ↓reduceIte]
        exact ih hconst_t r hr'

/-- **The determinedness theorem (DTA form).** The demanded answer
    at `x` is determined by the training observation precisely
    when it is constant over every compatible class of the family.
    Decoder domain: attained observations only. Choice: none.
    This is the instantiation, for rule families and list
    observations, of the canonical fiber-constancy criterion
    (`Aleph.Discovery.FiberDescent.factors_iff_fiberConstant` in
    total-decoder form; `Aleph.Obstruction.
    realized_fiber_decode_iff` in realized form). -/
theorem determined_iff {In Out : Type} [DecidableEq Out]
    (rules : List (In → Out)) (train : List In) (x : In) :
    Determined rules train x ↔ DemandConstant rules train x := by
  constructor
  · rintro ⟨d, hd⟩ r₁ hr₁ r₂ hr₂ hobs
    have h1 := hd r₁ hr₁
    have h2 := hd r₂ hr₂
    rw [hobs] at h1
    rw [h1] at h2
    exact Option.some.inj h2
  · intro hconst
    exact ⟨decodeFirst train x rules,
      fun r hr => decodeFirst_correct hconst r hr⟩

/-- Total-decoder form: with a default value `default` supplied
    explicitly as data (for unattained observations), fiber
    constancy also gives a total decoder, and conversely. The
    canonical theorem takes the default from `[Nonempty Q]` via
    `Classical.choose`; here it is a hypothesis, so no choice
    appears. -/
theorem determined_total_decoder {In Out : Type} [DecidableEq Out]
    (rules : List (In → Out)) (train : List In) (x : In)
    (default : Out) :
    (∃ d : List Out → Out, ∀ r ∈ rules, d (obs train r) = r x)
      ↔ DemandConstant rules train x := by
  constructor
  · rintro ⟨d, hd⟩ r₁ hr₁ r₂ hr₂ hobs
    have h1 := hd r₁ hr₁
    have h2 := hd r₂ hr₂
    rw [hobs] at h1
    rw [h1] at h2
    exact h2
  · intro hconst
    refine ⟨fun o => (decodeFirst train x rules o).getD default,
      ?_⟩
    intro r hr
    show (decodeFirst train x rules (obs train r)).getD default
      = r x
    rw [decodeFirst_correct hconst r hr]
    rfl

/-! ## 6. The three notions, separated

(i) Recovery of the observed data is always possible: the demand
"repeat the training observation" factors through the observation
by the identity. (ii) The next demanded output is the content of
§5. (iii) Identity of the generating rule is strictly stronger
than (ii): §6.2. -/

/-- (i) The observed data itself is always recoverable from the
    observation. This triviality is what frozen-match replay
    establishes, and it is not (ii) or (iii). -/
theorem observed_data_recoverable {In Out : Type}
    (rules : List (In → Out)) (train : List In) :
    ∃ d : List Out → Option (List Out),
      ∀ r ∈ rules, d (obs train r) = some (obs train r) :=
  ⟨fun o => some o, fun _r _ => rfl⟩

/-- (ii) fails in general: two rules can agree on every training
    row and disagree on one new input. Here `id` and `fun _ =>
    false` agree on the training row `false` and disagree at the
    new input `true`; the demanded answer at `true` is not
    determined, and no decoder exists. Smallest form: one training
    row, two rules, two values. -/
theorem two_rules_agree_train_disagree_new :
    obs [false] (id : Bool → Bool)
      = obs [false] (fun _ => false)
    ∧ ¬ DemandConstant [id, fun _ => false] [false] true
    ∧ ¬ Determined [id, fun _ => false] [false] true := by
  refine ⟨rfl, ?_, ?_⟩
  · intro h
    have h2 := h id (by simp) (fun _ => false) (by simp) rfl
    cases h2
  · rw [determined_iff]
    intro h
    have h2 := h id (by simp) (fun _ => false) (by simp) rfl
    cases h2

/-- (iii) versus (ii): the demanded answer can be determined
    while the generating rule is not identified. Rules `rA` and
    `rB` on `Fin 4` agree on the training inputs `0, 1` and on the
    demanded input `2`, and differ at `3`. The demand at `2` is
    constant on the (single) compatible class; the rules
    themselves are distinct members of that class. -/
def ruleA : Fin 4 → Bool := fun i =>
  match i.val with
  | 0 => true
  | 1 => false
  | 2 => true
  | _ => false

/-- The second rule: as `ruleA` except at input `3`. -/
def ruleB : Fin 4 → Bool := fun i =>
  match i.val with
  | 0 => true
  | 1 => false
  | 2 => true
  | _ => true

theorem demand_determined_rule_not_identified :
    DemandConstant [ruleA, ruleB] [0, 1] 2
    ∧ obs [0, 1] ruleA = obs [0, 1] ruleB
    ∧ ruleA ≠ ruleB := by
  refine ⟨?_, rfl, ?_⟩
  · intro r₁ hr₁ r₂ hr₂ _
    simp only [List.mem_cons] at hr₁ hr₂
    rcases hr₁ with rfl | rfl | hnil
    · rcases hr₂ with rfl | rfl | hnil2
      · rfl
      · rfl
      · cases hnil2
    · rcases hr₂ with rfl | rfl | hnil2
      · rfl
      · rfl
      · cases hnil2
    · cases hnil
  · intro e
    have h := congrFun e 3
    cases h

/-- The witness alone is not a separator: a fiber-constancy
    witness for a *fine* observation does not yield a decoder for
    a *coarser* one. The rules `sA`, `sB` agree at input `0` and
    differ at input `1`. With training `[0, 1]` the demand at `1`
    is determined (the full observation separates the rules);
    with the coarsened training `[0]` it is not — although the
    rules, the demand, and the §5 witness for the fine observation
    are all already in hand. Any separator for the coarse
    observation would have to decide the reconstruction problem
    for it; none exists. This is a finite statement about two
    observations, not a complexity lower bound. -/
def ruleC : Fin 2 → Bool := fun i =>
  match i.val with
  | 0 => true
  | _ => false

/-- The second rule: as `ruleC` except at input `1`. -/
def ruleD : Fin 2 → Bool := fun _ => true

theorem witness_not_separator_for_coarser_observation :
    Determined [ruleC, ruleD] [0, 1] 1
    ∧ ¬ Determined [ruleC, ruleD] [0] 1 := by
  constructor
  · rw [determined_iff]
    intro r₁ hr₁ r₂ hr₂ hobs
    simp only [List.mem_cons] at hr₁ hr₂
    rcases hr₁ with rfl | rfl | hnil
    · rcases hr₂ with rfl | rfl | hnil2
      · rfl
      · exact absurd hobs (by decide)
      · cases hnil2
    · rcases hr₂ with rfl | rfl | hnil2
      · exact absurd hobs (by decide)
      · rfl
      · cases hnil2
    · cases hnil
  · rw [determined_iff]
    intro h
    have h2 := h ruleC (by simp) ruleD (by simp) rfl
    cases h2

/-! ## Axiom audit (output recorded in `../docs/verification.md`) -/

#print axioms attained_length_le
#print axioms message_necessary
#print axioms message_sufficient
#print axioms message_bits_iff
#print axioms determined_iff
#print axioms determined_total_decoder
#print axioms observed_data_recoverable
#print axioms two_rules_agree_train_disagree_new
#print axioms demand_determined_rule_not_identified
#print axioms witness_not_separator_for_coarser_observation
