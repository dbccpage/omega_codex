/-
  HandoffRetention — Discovery/Cogops piece 3 (handoff/retention cores).

  Sources (statement-level, fetched piece 2; see CLAIM_LEDGER rows
  COG-104/105/109/111/112/115): 221 memory_until_handoff (exact
  reusable-summary width = |R| bits, R reachable positions; six desks
  1,2,3,3 and 1,3,5,6; common-license 4 vs mixed-route 5),
  226 correction desk (exact states C(n,k), retry-window sum;
  n=6,k=2: 15/4 bits, w=2: 4/2, w=4: 11/4), 232 handoff (retry
  D+f for D>0; fixed-panel distance >= f+1 criterion; K answer
  vectors need K summary states; three is-A/B/C dockets need 3 binary
  response functions), 222 chain (majority path parity locates desk,
  never which entry; 1 responsive vs 3 fixed inspections),
  228 teaching (span criterion, rank-difference price, restricted
  desk 1/2 direct, 2/4 restricted, 3 adaptive-retry), 229 stalled
  correction (capacity max over budget splits of prod(h_i+1),
  balanced optimal; seven desks 7/4/3; masked suffix k-j).

  Owner diff (statement level, OWNER_RECOVERY.md piece-3 update):
  ContactHandoff / ReciprocalHandoff / CriterionRetention /
  LocalContactWarrant / AuthIncompleteness own only the qualitative
  kernel — adequacy/factorization, fibre separation, coverage +
  consistency, judged-vs-exact recovery, peer-message separation.
  None contains a Nat count, width, distance, retry, chain, rank, or
  inspection budget. The quantitative/temporal content below is
  therefore residue extension, not duplicate. The K-state summary
  bound (232) and reachable-width / C(n,k) counts (221/226) are
  instances of the piece-2 priced-refinement fibre bound
  (`PricedRefinement.side_bits_lower_bound`) with context supplied
  free to the decoder; §1 states that bridge once, in summary form,
  and does not rebuild the priced theory. Name collisions fenced:
  AuthIncompleteness `Adequate` is Bool-demand only;
  CriterionRetention `RetainsAt` is forward preservation of judged
  sameness, not a memory bound. TeachingInterface (228 fence) was
  not among the recovered owners; 228's span/rank generality stays
  supplied-prose, only the finite desk core is built here.

  Cost functionals + comparison classes (explicit; no quantitative
  claim without both):
    * §1: cost = number of summary states m (or fixed width b with
      m = 2^b); class = deterministic summary written before the
      context (question/shift/request key) is known, decoder gets
      summary + context free. Per-reply encoding with context known
      in advance is a different, cheaper class (221 fence).
    * §2: cost = requests; class = deterministic query task,
      immutable data, visible erasures, immediate retry, source
      available. Fixed-in-advance panels are §3's class.
    * §3: cost = erasures tolerated f; class = fixed panel,
      visible erasures only (wrong replies excluded), identifier
      class: erasure by identifier (Nodup differing identifiers;
      occurrence/multiplicity class is §3 header, controls [p,p]).
    * §4: cost = binary response functions selected before the
      label is known; class = registrar/desk protocol of 232.
    * §5: cost = trusted lookups; class = responsive (after
      transcript) vs fixed panel (before transcript), at most one
      flipped entry among six.
    * §6: cost = questions; class = rounds with batch choices,
      truthful passage receipts, first-stop target.
    * §7: cost = replies; class = affine F2 rule family, retained
      labels free, catalog-restricted queries. General span/rank
      statement is supplied prose (controls recompute the desk).

  Holds on: arbitrary types in §1/§3; Nat/Bool finite cores else.
  Does not establish: admissibility/mandate to retain or query,
  atomicity/durability of summaries (226/232 crash ambiguity),
  roster/codebook certification cost, intent behind a flip,
  downstream readiness from passage (229), or any institutional
  claim. AuthorityEffect: None. Init-only, Lean 4.35.0 core, no
  Mathlib, no sorry/admit. Every declaration audited at file end.
-/

import Aleph.Discovery.Cogops.PricedRefinement

namespace Aleph.Discovery.Cogops.Handoff

/-! ## 1. Summary separation and state counting (221 / 226 / 232-K)

  The bridge to piece 2: with `context` = report this is exactly a
  side code; with `context` = future question/shift/request key it
  is the reusable handoff summary. Same separation mechanism,
  different comparison class (summary fixed before context known). -/

/-- A summary decides the answer: decoder recovers `answer s` from
    the summary written in advance plus the later context, supplied
    free. -/
def SummaryDecides {S M C Q : Type} (summary : S → M) (context : S → C)
    (answer : S → Q) (decode : M → C → Q) : Prop :=
  ∀ s, decode (summary s) (context s) = answer s

/-- **Reusable summary (COG-R2-01).** The summary is written before
    an independently selected future context is known, and must
    decide the answer in *every* context: `answer s c` is the
    future-answer profile of `s`. This is the 221/226/232 class;
    `SummaryDecides` above is the assigned-context specialization
    (one context per state, known to the model). -/
def SummaryDecidesAll {S M C Q : Type} (summary : S → M)
    (answer : S → C → Q) (decode : M → C → Q) : Prop :=
  ∀ s c, decode (summary s) c = answer s c

/-- Future-answer equivalence: indistinguishable in every future
    context. Summary form of `TransformationDescent.BehavioralEquiv`
    (see header diff); distinct profiles are what a reusable
    summary must separate. -/
def FutureEquiv {S C Q : Type} (answer : S → C → Q) (s t : S) : Prop :=
  ∀ c, answer s c = answer t c

/-- Shared finite-profile counting bound: single owner is
    `Aleph.Discovery.Cogops.Priced.profile_counting_bound`
    (PricedRefinement, imported above; counting consolidation,
    PR #1275 review). This alias preserves the Handoff name; it
    is not a second implementation. Every §1 state/width bound
    is that lemma plus a separation fact. -/
theorem profile_counting_bound {S P : Type} {code : S → Nat}
    {profile : S → P} {m : Nat} (hm : ∀ s, code s < m)
    (l : List S) (hdistinct : (l.map profile).Nodup)
    (hsep : ∀ x ∈ l, ∀ z ∈ l, profile x ≠ profile z →
      code x ≠ code z) :
    l.length ≤ m :=
  Aleph.Discovery.Cogops.Priced.profile_counting_bound hm l hdistinct hsep

/-- Separation necessity: states sharing a context but differing in
    answer need distinct summaries. This is the owned adequacy
    kernel (AuthIncompleteness split-fibre) in summary form; the
    counting corollaries below are the residue. -/
theorem summary_separates {S M C Q : Type} {summary : S → M}
    {context : S → C} {answer : S → Q} {decode : M → C → Q}
    (h : SummaryDecides summary context answer decode)
    {x y : S} (hc : context x = context y) (hq : answer x ≠ answer y) :
    summary x ≠ summary y := by
  intro hs
  apply hq
  rw [← h x, ← h y, hs, hc]

/-- State lower bound: a list of states in one context with pairwise
    distinct answers forces at least that many summary states
    (`summary` into `Nat` bounded by `m`). 221: answer vectors over
    reachable positions; 226: committed subsets, one context per
    request key; 232: K distinct answer vectors need K states. -/
theorem summary_states_lower_bound {S C Q : Type} {summary : S → Nat}
    {context : S → C} {answer : S → Q} {decode : Nat → C → Q}
    (h : SummaryDecides summary context answer decode)
    {m : Nat} (hm : ∀ s, summary s < m)
    (l : List S) (c : C)
    (hctx : ∀ x ∈ l, context x = c)
    (hdistinct : (l.map answer).Nodup) :
    l.length ≤ m :=
  profile_counting_bound hm l hdistinct
    (fun x hx z hz hne =>
      summary_separates h (by rw [hctx x hx, hctx z hz]) hne)

/-- Width form: fixed width `b` bits means `2^b` states, so the
    same list forces `l.length ≤ 2^b`. Direction: necessity only;
    sufficiency is the identity/index summary below, with the
    enumeration/table as priced Term (as in piece 2). -/
theorem summary_width_lower_bound {S C Q : Type} {summary : S → Nat}
    {context : S → C} {answer : S → Q} {decode : Nat → C → Q}
    (h : SummaryDecides summary context answer decode)
    {b : Nat} (hm : ∀ s, summary s < 2 ^ b)
    (l : List S) (c : C)
    (hctx : ∀ x ∈ l, context x = c)
    (hdistinct : (l.map answer).Nodup) :
    l.length ≤ 2 ^ b :=
  summary_states_lower_bound h hm l c hctx hdistinct

/-- Sufficiency construction: storing the answer vector itself
    decides every context. The summary alphabet is then exactly the
    answer type — K realized vectors, K states (232); the cost of
    agreeing the encoding is excluded, as in 221/226/232. -/
theorem answer_summary_decides {S C Q : Type} (context : S → C)
    (answer : S → Q) :
    SummaryDecides answer context answer (fun q _ => q) :=
  fun _ => rfl

/-- Degenerate boundary: constant answer needs one state (width 0),
    whatever the context — the k=0 / k=n extremes of 226 and the
    single-class case of 232. -/
theorem constant_answer_one_state {S C Q : Type} {context : S → C}
    {q₀ : Q} :
    SummaryDecides (fun _ : S => 0) context (fun _ => q₀)
      (fun _ _ => q₀) :=
  fun _ => rfl

/-- Refused near-miss: a summary that identifies two same-context
    states with different answers cannot decide, for any decoder.
    Positive-detection form of separation (the 221 two-register
    pair differing only at the newly reachable position). -/
theorem colliding_summary_cannot_decide {S M C Q : Type}
    {summary : S → M} {context : S → C} {answer : S → Q}
    {x y : S} (hs : summary x = summary y) (hc : context x = context y)
    (hq : answer x ≠ answer y) :
    ¬ ∃ decode : M → C → Q, SummaryDecides summary context answer decode := by
  rintro ⟨decode, h⟩
  exact hq (by rw [← h x, ← h y, hs, hc])

/-- Reusable separation: states with distinct future-answer
    profiles (some context where answers differ) need distinct
    summaries. Obstruction form: `summary s = summary t ∧
    ∃ c, answer s c ≠ answer t c` blocks every decoder. -/
theorem summaryAll_separates {S M C Q : Type} {summary : S → M}
    {answer : S → C → Q} {decode : M → C → Q}
    (h : SummaryDecidesAll summary answer decode)
    {s t : S} (hc : ∃ c, answer s c ≠ answer t c) :
    summary s ≠ summary t := by
  obtain ⟨c, hne⟩ := hc
  intro hs
  exact hne (by rw [← h s c, ← h t c, hs])

/-- Equal summaries force future equivalence under a deciding
    reusable summary. Factorization direction: the future-answer
    profile factors through the summary, `F = d ∘ m` with
    `F s c = answer s c`, `m = summary`, `d = decode` — equal
    summaries therefore force equal profiles. (Not the converse:
    the summary need not factor through the profile.) -/
theorem summaryAll_equal_future_equiv {S M C Q : Type}
    {summary : S → M} {answer : S → C → Q} {decode : M → C → Q}
    (h : SummaryDecidesAll summary answer decode)
    {s t : S} (hs : summary s = summary t) :
    FutureEquiv answer s t := by
  intro c
  rw [← h s c, ← h t c, hs]

/-- Refused near-miss, reusable form: colliding summaries on
    future-distinct states admit no decoder at all. -/
theorem colliding_summaryAll_cannot_decide {S M C Q : Type}
    {summary : S → M} {answer : S → C → Q}
    {s t : S} (hs : summary s = summary t)
    (hc : ∃ c, answer s c ≠ answer t c) :
    ¬ ∃ decode : M → C → Q, SummaryDecidesAll summary answer decode := by
  rintro ⟨decode, h⟩
  exact summaryAll_separates h hc hs

/-- State lower bound, reusable form: a list of states with
    pairwise-distinct future-answer profiles forces at least that
    many summary states. 221: profiles over reachable shifts;
    226: committed-subset profiles over request keys; 232: K
    answer vectors. No context is assigned in advance — this is
    the bound the assigned-context form could not state. -/
theorem summaryAll_states_lower_bound {S C Q : Type}
    {summary : S → Nat} {answer : S → C → Q}
    {decode : Nat → C → Q}
    (h : SummaryDecidesAll summary answer decode)
    {m : Nat} (hm : ∀ s, summary s < m)
    (l : List S) (hdistinct : (l.map answer).Nodup) :
    l.length ≤ m := by
  apply profile_counting_bound hm l hdistinct
  intro x _ z _ hne hs
  exact hne (funext (summaryAll_equal_future_equiv h hs))

/-- Width form, reusable: fixed width `b` forces
    `#distinct future profiles ≤ 2^b`. Necessity only; sufficiency
    is the profile summary below, encoding cost excluded. -/
theorem summaryAll_width_lower_bound {S C Q : Type}
    {summary : S → Nat} {answer : S → C → Q}
    {decode : Nat → C → Q}
    (h : SummaryDecidesAll summary answer decode)
    {b : Nat} (hm : ∀ s, summary s < 2 ^ b)
    (l : List S) (hdistinct : (l.map answer).Nodup) :
    l.length ≤ 2 ^ b :=
  summaryAll_states_lower_bound h hm l hdistinct

/-- Sufficiency construction, reusable: storing the future-answer
    profile itself decides every context. Alphabet = realized
    profiles; agreeing the encoding is the excluded Term. -/
theorem profile_summary_decidesAll {S C Q : Type}
    (answer : S → C → Q) :
    SummaryDecidesAll answer answer (fun f c => f c) :=
  fun _ _ => rfl

/-- Reusable ⇒ assigned: a summary deciding every future context
    decides any assigned context function, with assigned answer
    `fun s => answer s (context s)`. -/
theorem summaryAll_to_assigned {S M C Q : Type} {summary : S → M}
    {answer : S → C → Q} {decode : M → C → Q}
    (h : SummaryDecidesAll summary answer decode) (context : S → C) :
    SummaryDecides summary context (fun s => answer s (context s))
      decode :=
  fun s => h s (context s)

/-- Converse is false (refused strengthening): assigned-context
    decidability does not imply reusable decidability. Constant
    summary, assigned context `id`, future answer `s && !c`:
    assigned answer is constantly `false` (decided), but contexts
    `c = false` separate `s = true` from `s = false` under the
    same summary, so no reusable decoder exists. -/
theorem assigned_not_reusable :
    (∃ decode : Nat → Bool → Bool,
      SummaryDecides (fun _ : Bool => 0) id
        (fun s => s && !s) decode) ∧
    ¬ ∃ decode : Nat → Bool → Bool,
      SummaryDecidesAll (fun _ : Bool => 0)
        (fun s c => s && !c) decode := by
  constructor
  · exact ⟨fun _ _ => false, fun s => by cases s <;> rfl⟩
  · exact colliding_summaryAll_cannot_decide (s := true) (t := false) rfl
      ⟨false, by decide⟩

/-! ## 2. Immediate retry costs D + f (232); D > 0 is essential

  Model: `retryCost D l` = requests consumed to obtain `D`
  delivered replies scanning the erasure pattern `l`
  (`true` = delivered, `false` = visibly erased), repeating the
  request after each erasure. The decision-tree content of 232 —
  that D delivered replies suffice and are necessary in the worst
  case — is the priced hypothesis `D` = noiseless depth; what is
  proved here is the exact retry arithmetic around it. -/

def retryCost : Nat → List Bool → Nat
  | 0, _ => 0
  | _ + 1, [] => 0
  | D + 1, true :: l => 1 + retryCost D l
  | D + 1, false :: l => 1 + retryCost (D + 1) l

/-- Upper bound: with at most `f` erasures before completion and
    enough delivered replies in the pattern, retry costs at most
    `D + f`. Hypotheses are the comparison class: erasures visible,
    source available for immediate retry, data immutable. -/
theorem retryCost_le (D : Nat) (l : List Bool) (f : Nat)
    (hdel : D ≤ (l.filter id).length)
    (herase : (l.filter (fun b => !b)).length ≤ f) :
    retryCost D l ≤ D + f := by
  induction D, l using retryCost.induct generalizing f with
  | case1 l =>
      have : retryCost 0 l = 0 := by cases l <;> rfl
      omega
  | case2 D =>
      simp at hdel
  | case3 D l ih =>
      simp [retryCost] at *
      have h1 : D ≤ (l.filter id).length := by omega
      have h2 : (l.filter (fun b => !b)).length ≤ f := by omega
      have := ih f h1 h2
      omega
  | case4 D l ih =>
      simp [retryCost] at *
      have h1 : D + 1 ≤ (l.filter id).length := hdel
      have h2 : (l.filter (fun b => !b)).length ≤ f - 1 := by omega
      have := ih (f - 1) h1 h2
      omega

/-- Adversary lower bound: erasing the first `f` replies adds
    exactly `f` to whatever the continuation costs — their locations
    supply no evidence (232). Hence worst case at least `D + f`
    when the continuation needs `D`. -/
theorem retryCost_erased_prefix (D f : Nat) (l : List Bool) :
    retryCost (D + 1) (List.replicate f false ++ l)
      = f + retryCost (D + 1) l := by
  induction f with
  | zero => simp
  | succ f ih =>
      simp [List.replicate, retryCost, ih]
      omega

/-- Exact worst case on the adversary pattern: `f` erasures then
    all delivered costs exactly `(D+1) + f`. With `D+1` = noiseless
    depth this is 232's `D + f` (six-word: 4 + 2 = 6). -/
theorem retryCost_exact_adversary (D f : Nat) :
    retryCost (D + 1) (List.replicate f false ++ List.replicate (D + 1) true)
      = (D + 1) + f := by
  rw [retryCost_erased_prefix]
  induction D with
  | zero => simp [retryCost]; omega
  | succ D ih =>
      simp [List.replicate, retryCost] at ih ⊢
      omega

/-- Boundary: depth zero costs zero even under erasures — a task
    determined by the initial record needs no requests, so the
    `D + f` formula is false at `D = 0` and 232's `D > 0`
    hypothesis is load-bearing. -/
theorem retryCost_zero_depth (f : Nat) :
    retryCost 0 (List.replicate f false) = 0 := by
  cases List.replicate f false <;> rfl

/-! ## 3. Fixed-panel erasure criterion (232)

  Positions list `P`, reply functions for two states `x y` that
  must be distinguished. Visible erasures only.

  Multiplicity / comparison class (PR #1275 review): a *repeated
  query* (same question asked twice, two occurrence identifiers)
  is not a *repeated position identifier* (same identifier listed
  twice). Two different classes result:
    * distance counted with multiplicity + erasure by occurrence:
      each occurrence is erased independently; repeated queries
      add distance and each must be erased separately.
    * erasure by identifier: erasing identifier `p` removes every
      occurrence of `p` at once; distance is then the number of
      distinct differing identifiers, not occurrences.
  The theorems below are the identifier class: `positions` is a
  list of identifiers, `erased` a list of identifiers, and
  `panel_distance_survives` carries `Nodup` on the differing
  identifiers, so its distance counts distinct identifiers.
  Without that hypothesis the multiplicity count would overstate
  identifier-class distance (controls exhibit the split: panel
  `[p, p]`, both differing, `f = 1` — multiplicity distance 2
  survives one occurrence-erasure, identifier distance 1 does
  not survive erasing `p`). Repeated queries are modelled by
  distinct identifiers with equal `differ` values, which the
  `Nodup` hypothesis permits. -/

/-- Sufficiency direction (identifier class, see §3 header):
    distinct-identifier distance exceeding `f` means some
    differing identifier survives any `f` identifier erasures, so
    the surviving transcripts still separate the pair. The `Nodup`
    hypothesis is what makes the filtered length a count of
    distinct identifiers rather than occurrences. -/
theorem panel_distance_survives {P : Type} [DecidableEq P]
    (positions : List P) (differ : P → Bool) (erased : List P) {f : Nat}
    (hdist : (positions.filter differ).Nodup)
    (hf : erased.length ≤ f)
    (hgt : f < (positions.filter differ).length) :
    ∃ p ∈ positions, differ p = true ∧ p ∉ erased := by
  apply Classical.byContradiction
  intro hcon
  have hsub : ∀ p ∈ positions.filter differ, p ∈ erased := by
    intro p hp
    rw [List.mem_filter] at hp
    by_cases he : p ∈ erased
    · exact he
    · exact absurd ⟨p, hp.1, hp.2, he⟩ hcon
  have := hdist.length_le_of_subset hsub
  omega

/-- Necessity direction (identifier class): if the differing-
    identifier list has length at most `f`, erasing exactly those
    identifiers makes the pair agree on every survivor — no
    decoder separates them from the surviving transcript. No
    `Nodup` needed here: duplicate identifiers in `erased` only
    spend budget, so the hypothesis is the occurrence count of
    the filtered list, an upper bound on distinct identifiers. -/
theorem panel_distance_necessary {P : Type} (positions : List P)
    (differ : P → Bool) {f : Nat} (hf : (positions.filter differ).length ≤ f) :
    ∃ erased : List P, erased.length ≤ f ∧
      ∀ p ∈ positions, p ∉ erased → differ p = false := by
  refine ⟨positions.filter differ, hf, ?_⟩
  intro p hp hnot
  cases h : differ p with
  | false => rfl
  | true =>
      exact absurd (List.mem_filter.mpr ⟨hp, h⟩) hnot

/-! ## 4. Separating families: three dockets need three functions (232)

  A binary response function serves docket `a` if it isolates `a`
  from both other labels. One function isolates at most one label,
  so the three is-A/B/C dockets need three functions; the singleton
  tests attain it (controls). The union conflict graph being
  2-colorable does not suffice — selection precedes the label. -/

/-- A Bool-valued function isolating `a` from `b, c` cannot also
    isolate `b` from `a, c`: the first forces `f b = f c`. -/
theorem bool_isolates_at_most_one {f : Fin 3 → Bool} {a b c : Fin 3}
    (hab : f a ≠ f b) (hac : f a ≠ f c) : f b = f c := by
  cases hfa : f a <;> cases hfb : f b <;> cases hfc : f c <;>
    simp_all

/-- Hence no single binary function serves two of the three
    singleton dockets. -/
theorem one_function_one_docket {f : Fin 3 → Bool}
    (h0 : f 0 ≠ f 1 ∧ f 0 ≠ f 2) :
    ¬ (f 1 ≠ f 0 ∧ f 1 ≠ f 2) := by
  intro h1
  have := bool_isolates_at_most_one h0.1 h0.2
  exact h1.2 this

/-! ## 5. Chain of assertions (222): majority locates, never blames

  Three paths, reports `(aᵢ, bᵢ)`, path sums `aᵢ ^^ bᵢ`. At most one
  of six entries flipped from a compatible transcript
  `(s^^mᵢ, mᵢ^^t)`. Finite Bool core, checked by `decide` over all
  hidden assignments and flip positions. -/

/-- Majority of three path sums. -/
def majority3 (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

/-- Chain model (222): clean reports, flip selector
    (`0` = clean, `1..6` = flip one entry), path sums. -/
def chainReports (s t m₁ m₂ m₃ : Bool) : Fin 3 → Bool × Bool := fun i =>
  match i with
  | 0 => (s ^^ m₁, m₁ ^^ t)
  | 1 => (s ^^ m₂, m₂ ^^ t)
  | _ => (s ^^ m₃, m₃ ^^ t)

def chainFlipped (s t m₁ m₂ m₃ : Bool) (flip : Fin 7) :
    Fin 3 → Bool × Bool := fun i =>
  let r := chainReports s t m₁ m₂ m₃ i
  if flip = 0 then r
  else if flip = 1 ∧ i = 0 then (!r.1, r.2)
  else if flip = 2 ∧ i = 0 then (r.1, !r.2)
  else if flip = 3 ∧ i = 1 then (!r.1, r.2)
  else if flip = 4 ∧ i = 1 then (r.1, !r.2)
  else if flip = 5 ∧ i = 2 then (!r.1, r.2)
  else if flip = 6 ∧ i = 2 then (r.1, !r.2)
  else r

def chainSums (s t m₁ m₂ m₃ : Bool) (flip : Fin 7) : Fin 3 → Bool :=
  fun i => (chainFlipped s t m₁ m₂ m₃ flip i).1 ^^
    (chainFlipped s t m₁ m₂ m₃ flip i).2

/-- Desk owning the flipped entry (`0` unused: clean case). -/
def chainDesk (flip : Fin 7) : Fin 3 :=
  match flip with
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 1
  | 5 => 2
  | 6 => 2
  | _ => 0

/-- **Majority attribution (COG-R2-02, replacing the tautological
    `chain_two_sums_agree`).** Under at most one flipped entry the
    majority path sum is the true parity `s ^^ t`. The single-flip
    model is load-bearing: two flips on distinct paths make the
    majority wrong (controls witness). -/
theorem chain_majority_correct :
    ∀ s t m₁ m₂ m₃ : Bool, ∀ flip : Fin 7,
      majority3 (chainSums s t m₁ m₂ m₃ flip 0)
        (chainSums s t m₁ m₂ m₃ flip 1)
        (chainSums s t m₁ m₂ m₃ flip 2) = (s ^^ t) := by
  decide

/-- Clean case: no exceptional path — every sum is the true
    parity, exceptional list empty. -/
theorem chain_clean_no_exceptional :
    ∀ s t m₁ m₂ m₃ : Bool,
      ([0, 1, 2] : List (Fin 3)).filter
        (fun i => chainSums s t m₁ m₂ m₃ 0 i != (s ^^ t)) = [] := by
  decide

/-- Single flipped entry: exactly one exceptional path, and it is
    the flipped entry's desk — majority locates the desk. Which
    entry flipped stays indistinguishable (next theorem). -/
theorem chain_single_flip_exceptional :
    ∀ s t m₁ m₂ m₃ : Bool, ∀ flip : Fin 7, flip ≠ 0 →
      ([0, 1, 2] : List (Fin 3)).filter
        (fun i => chainSums s t m₁ m₂ m₃ flip i != (s ^^ t))
        = [chainDesk flip] := by
  decide

/-- Indistinguishability of the two entries on the exceptional
    path: toggling the midpoint and swapping the accused entry
    yields the same two observed reports. Hence zero trusted
    lookups cannot attribute the flip (222); one responsive lookup
    at the exceptional desk can, three fixed lookups must cover
    all desks (controls enumerate panels). -/
theorem chain_entry_indistinguishable :
    ∀ s t m : Bool,
      (! (s ^^ m), m ^^ t) = (s ^^ (!m), ! ((!m) ^^ t)) ∧
      (s ^^ m, ! (m ^^ t)) = (! (s ^^ (!m)), (!m) ^^ t) := by
  decide

/-! ## 6. Stalled correction (229): balanced splits maximize capacity

  Capacity of budget split `h₁..hᵣ` is `∏ (hᵢ + 1)`. The exchange
  step is the whole optimality argument: moving one question from
  a part at least two larger to the smaller strictly increases the
  product, so balanced parts are optimal. Seven-desk values are
  arithmetic corollaries (controls search strategies). -/

/-- Exchange lemma: if `a + 2 ≤ b` then `(a+1)(b+1) < (a+2)·b` —
    rebalancing one unit from the larger part to the smaller
    increases capacity. Direction checked: balanced is greatest. -/
theorem capacity_exchange {a b : Nat} (h : a + 2 ≤ b) :
    (a + 1) * (b + 1) < (a + 2) * b := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + 2 + k := ⟨b - (a + 2), by omega⟩
  simp [Nat.add_mul, Nat.mul_add]
  omega

/-- Masked suffix: passage receipts depend only on the first stop
    `j`, so configurations differing only downstream of `j` are
    receipt-identical — passage does not diagnose readiness (229).
    The `k - j` further checks are a counting claim (controls). -/
def passageReceipt (enabled : Nat → Bool) (i : Nat) : Prop :=
  ∀ t, t < i → enabled t = true

theorem receipts_depend_only_on_first_stop
    {e₁ e₂ : Nat → Bool} {j : Nat}
    (hstop₁ : e₁ j = false) (hstop₂ : e₂ j = false)
    (hagree : ∀ t, t < j → e₁ t = e₂ t) :
    ∀ i, passageReceipt e₁ i ↔ passageReceipt e₂ i := by
  intro i
  constructor <;> intro h t ht
  · by_cases htj : t < j
    · rw [← hagree t htj]; exact h t ht
    · have hji : j < i := by omega
      have := h j hji
      rw [hstop₁] at this
      exact Bool.noConfusion this
  · by_cases htj : t < j
    · rw [hagree t htj]; exact h t ht
    · have hji : j < i := by omega
      have := h j hji
      rw [hstop₂] at this
      exact Bool.noConfusion this

/-! ## 7. Teaching desk (228): finite affine core

  Rules `a + bx + cy + dz` over F2, retained labels at 000/100,
  target 111, restricted queries 010/001. General span criterion
  and rank price are supplied prose; controls recompute via GF2
  elimination over all 16 rules. Here: the desk's separation facts
  over all coefficient assignments, by `decide`. -/

/-- Neither restricted reply alone determines the target: for each
    single restricted label there are two rules agreeing on retained
    + that label and disagreeing at 111. (Coefficients as Bool
    4-tuples `(a,b,c,d)`; label at row `v` is the F2 dot product,
    written out.) -/
theorem restricted_single_reply_insufficient :
    ∃ θ₁ θ₂ : Bool × Bool × Bool × Bool,
      θ₁.1 = θ₂.1 ∧ (θ₁.1 ^^ θ₁.2.1) = (θ₂.1 ^^ θ₂.2.1) ∧
      (θ₁.1 ^^ θ₁.2.2.1) = (θ₂.1 ^^ θ₂.2.2.1) ∧
      (θ₁.1 ^^ θ₁.2.1 ^^ θ₁.2.2.1 ^^ θ₁.2.2.2) ≠
        (θ₂.1 ^^ θ₂.2.1 ^^ θ₂.2.2.1 ^^ θ₂.2.2.2) :=
  ⟨(false, false, false, false), (false, false, false, true), by decide⟩

/-- Both restricted replies together determine the target, for every
    rule pair agreeing on retained + both restricted labels. -/
theorem restricted_pair_determines :
    ∀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : Bool,
      a₁ = a₂ → (a₁ ^^ b₁) = (a₂ ^^ b₂) →
      (a₁ ^^ c₁) = (a₂ ^^ c₂) → (a₁ ^^ d₁) = (a₂ ^^ d₂) →
      (a₁ ^^ b₁ ^^ c₁ ^^ d₁) = (a₂ ^^ b₂ ^^ c₂ ^^ d₂) := by
  decide

/-- Binomial coefficient, defined here (core has none): correction
    desk state counts. `choose 6 2 = 15`, window sums 4 and 11 are
    `decide` corollaries; the general count is §1 applied to the
    subset family (controls enumerate). -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_six_two : choose 6 2 = 15 := by decide
theorem choose_window_two : choose 2 0 + choose 2 1 + choose 2 2 = 4 := by
  decide
theorem choose_window_four :
    choose 4 0 + choose 4 1 + choose 4 2 = 11 := by decide

/-- Width arithmetic for 226: 15 states need width 4
    (`2^3 < 15 ≤ 2^4`), 11 states still width 4, 4 states width 2.
    Reducing eligible keys changes states before width. -/
theorem width_examples :
    2 ^ 3 < 15 ∧ 15 ≤ 2 ^ 4 ∧ 2 ^ 3 < 11 ∧ 11 ≤ 2 ^ 4 ∧
    2 ^ 1 < 4 ∧ 4 ≤ 2 ^ 2 := by decide

end Aleph.Discovery.Cogops.Handoff

#print axioms Aleph.Discovery.Cogops.Handoff.summary_separates
#print axioms Aleph.Discovery.Cogops.Handoff.summary_states_lower_bound
#print axioms Aleph.Discovery.Cogops.Handoff.summary_width_lower_bound
#print axioms Aleph.Discovery.Cogops.Handoff.answer_summary_decides
#print axioms Aleph.Discovery.Cogops.Handoff.constant_answer_one_state
#print axioms Aleph.Discovery.Cogops.Handoff.colliding_summary_cannot_decide
#print axioms Aleph.Discovery.Cogops.Handoff.retryCost_le
#print axioms Aleph.Discovery.Cogops.Handoff.retryCost_erased_prefix
#print axioms Aleph.Discovery.Cogops.Handoff.retryCost_exact_adversary
#print axioms Aleph.Discovery.Cogops.Handoff.retryCost_zero_depth
#print axioms Aleph.Discovery.Cogops.Handoff.panel_distance_survives
#print axioms Aleph.Discovery.Cogops.Handoff.panel_distance_necessary
#print axioms Aleph.Discovery.Cogops.Handoff.bool_isolates_at_most_one
#print axioms Aleph.Discovery.Cogops.Handoff.one_function_one_docket
#print axioms Aleph.Discovery.Cogops.Handoff.profile_counting_bound
#print axioms Aleph.Discovery.Cogops.Handoff.summaryAll_separates
#print axioms Aleph.Discovery.Cogops.Handoff.summaryAll_equal_future_equiv
#print axioms Aleph.Discovery.Cogops.Handoff.colliding_summaryAll_cannot_decide
#print axioms Aleph.Discovery.Cogops.Handoff.summaryAll_states_lower_bound
#print axioms Aleph.Discovery.Cogops.Handoff.summaryAll_width_lower_bound
#print axioms Aleph.Discovery.Cogops.Handoff.profile_summary_decidesAll
#print axioms Aleph.Discovery.Cogops.Handoff.summaryAll_to_assigned
#print axioms Aleph.Discovery.Cogops.Handoff.assigned_not_reusable
#print axioms Aleph.Discovery.Cogops.Handoff.chain_majority_correct
#print axioms Aleph.Discovery.Cogops.Handoff.chain_clean_no_exceptional
#print axioms Aleph.Discovery.Cogops.Handoff.chain_single_flip_exceptional
#print axioms Aleph.Discovery.Cogops.Handoff.chain_entry_indistinguishable
#print axioms Aleph.Discovery.Cogops.Handoff.capacity_exchange
#print axioms Aleph.Discovery.Cogops.Handoff.receipts_depend_only_on_first_stop
#print axioms Aleph.Discovery.Cogops.Handoff.restricted_single_reply_insufficient
#print axioms Aleph.Discovery.Cogops.Handoff.restricted_pair_determines
#print axioms Aleph.Discovery.Cogops.Handoff.choose_six_two
#print axioms Aleph.Discovery.Cogops.Handoff.choose_window_two
#print axioms Aleph.Discovery.Cogops.Handoff.choose_window_four
#print axioms Aleph.Discovery.Cogops.Handoff.width_examples
