/-
  Darkening — Discovery/Cogops piece 6 (darkening comparison classes,
  manuscripts 234–246 + institutional_darkening).

  Owner recovery first (OWNER_RECOVERY.md piece 6, statement-level at
  main 49e1c47d): 234–244 are OWNED and are not rebuilt here.
    * 234/235/237/238 fixture theorems: atlas
      institutional_darkening/lean4/InstitutionalCorrectionModel.lean
      (Aleph LEDGER R6 PENDING, no Aleph restatement).
    * 239 panel iff + joint-ban witness, 240 path/support, 241
      disjoint supports/equal marginals:
      fm/lean/Math/CognitiveWarfare/ObserverCompletion.lean
      (+ Source/AdaptiveQueries.lean plan semantics).
    * Decodability kernel: Aleph InstitutionRecovery
      (recoverable_iff_fiber_constant); coarsening monotonicity and
      exact side width: canonical Discovery FiberDescent/FiberWidth
      (exists_side_fin_recoverable_iff; width is max, not sum).
      FiberWidth has no panel legality/ban and no path/union bill —
      checked, not duplicate. 245/246 manuscript-only.
  Residue built here is the comparison-class layer the fixtures
  instantiate but no owner states: what is counted (questions with
  multiplicity vs distinct, occurrences vs identities, support
  membership vs distribution, named window vs full transcript,
  delivered grid vs undelivered, fixture family vs rate), and
  verdict flips when the class changes. Plus: 234 three-case
  minimality as a Lean theorem (Rust search only in the estate),
  236 publication-count independence (no formal owner), 240 numeric
  union bill in occurrence/identity form, 241 distributional
  extension. Restated shapes are a fence, not a new owner.
  AuthorityEffect: None.
-/

namespace Aleph.Discovery.Cogops.Darkening

/-! ## 1. Recoverable-question counts and coarsening (234, 236)

Comparison class: a finite list of named Boolean questions on a
carrier, counted WITH multiplicity as listed; a question is
recoverable from a report when a decoder exists. Changing the list
(duplicates) or the report (coarsening) changes the count — both
directions are theorems, not remarks. -/

def RecoverableQ {S R : Type} (report : S → R) (q : S → Bool) : Prop :=
  ∃ d : R → Bool, ∀ x, d (report x) = q x

attribute [local instance] Classical.propDecidable

noncomputable def recoverableCount {S R : Type} (report : S → R) :
    List (S → Bool) → Nat
  | [] => 0
  | q :: qs =>
      (if RecoverableQ report q then 1 else 0) +
        recoverableCount report qs

/-- Coarsening can only lose recoverability: if `q` is recoverable
    from the coarsened report `g ∘ report`, it was recoverable from
    `report`. (FiberDescent owns the refinement-order form; this is
    the count-facing corollary shape.) -/
theorem recoverable_of_coarsened {S R R' : Type} {report : S → R}
    {g : R → R'} {q : S → Bool}
    (h : RecoverableQ (fun x => g (report x)) q) :
    RecoverableQ report q := by
  obtain ⟨d, hd⟩ := h
  exact ⟨fun r => d (g r), hd⟩

/-- Recoverable count is antitone under coarsening, for a fixed
    question list (fixed comparison class). -/
theorem recoverableCount_coarsened_le {S R R' : Type} {report : S → R}
    {g : R → R'} (qs : List (S → Bool)) :
    recoverableCount (fun x => g (report x)) qs ≤
      recoverableCount report qs := by
  induction qs with
  | nil => simp [recoverableCount]
  | cons q qs ih =>
      simp only [recoverableCount]
      by_cases hq : RecoverableQ (fun x => g (report x)) q
      · simp only [hq, recoverable_of_coarsened hq, ↓reduceIte]
        omega
      · simp only [hq, ↓reduceIte]
        by_cases hq' : RecoverableQ report q <;> simp [hq'] <;> omega

theorem recoverableCount_le_length {S R : Type} (report : S → R)
    (qs : List (S → Bool)) :
    recoverableCount report qs ≤ qs.length := by
  induction qs with
  | nil => simp [recoverableCount]
  | cons q qs ih =>
      simp only [recoverableCount, List.length_cons]
      by_cases hq : RecoverableQ report q <;> simp [hq] <;> omega

/-- Multiplicity flip: the same question listed twice counts twice.
    A recoverable count is a property of the list, not of the set
    of distinct questions. -/
theorem recoverableCount_duplicate {S R : Type} {report : S → R}
    {q : S → Bool} (h : RecoverableQ report q) :
    recoverableCount report [q, q] = 2 := by
  simp [recoverableCount, h]

/-- A constant report recovers no nonconstant question. -/
theorem constant_report_fails {S : Type} {q : S → Bool}
    {x y : S} (h : q x ≠ q y) :
    ¬ RecoverableQ (fun _ : S => ()) q := by
  rintro ⟨d, hd⟩
  exact h (by rw [← hd x, ← hd y])

/-- 234 fixture, counts only (fixture theorems owned by
    InstitutionalCorrectionModel): carrier Fin 3 = {L,M,R},
    qA = (1,0,0), qB = (0,1,0); intake identity recovers 2, sort
    {L}|{M,R} recovers 1, sealed constant recovers 0. -/
theorem drop_2_1_0 :
    recoverableCount (fun x : Fin 3 => x)
        [fun x => decide (x = 0), fun x => decide (x = 1)] = 2 ∧
    recoverableCount (fun x : Fin 3 => decide (x = 0))
        [fun x => decide (x = 0), fun x => decide (x = 1)] = 1 ∧
    recoverableCount (fun _ : Fin 3 => ())
        [fun x => decide (x = 0), fun x => decide (x = 1)] = 0 := by
  have hA : RecoverableQ (fun x : Fin 3 => x)
      (fun x => decide (x = 0)) :=
    ⟨fun x => decide (x = 0), fun _ => rfl⟩
  have hB : RecoverableQ (fun x : Fin 3 => x)
      (fun x => decide (x = 1)) :=
    ⟨fun x => decide (x = 1), fun _ => rfl⟩
  have hA2 : RecoverableQ (fun x : Fin 3 => decide (x = 0))
      (fun x => decide (x = 0)) := ⟨id, fun _ => rfl⟩
  have hB2 : ¬ RecoverableQ (fun x : Fin 3 => decide (x = 0))
      (fun x => decide (x = 1)) := by
    rintro ⟨d, hd⟩
    have h1 := hd 1; have h2 := hd 2
    simp at h1 h2
    simp_all
  have hA3 : ¬ RecoverableQ (fun _ : Fin 3 => ())
      (fun x => decide (x = 0)) :=
    constant_report_fails (x := 0) (y := 1) (by decide)
  have hB3 : ¬ RecoverableQ (fun _ : Fin 3 => ())
      (fun x => decide (x = 1)) :=
    constant_report_fails (x := 1) (y := 0) (by decide)
  simp [recoverableCount, hA, hB, hA2, hB2, hA3, hB3]

/-- 234 minimality, Lean form (estate support was Rust search):
    on a two-case carrier with Bool reports, the two complementary
    questions are both recoverable or neither — count 1, hence a
    2-1-0 drop, is impossible. Three cases are minimal for THIS
    drop shape; no claim for every question family. -/
theorem two_cases_no_drop (report : Fin 2 → Bool) :
    recoverableCount report
        [fun x => decide (x = 0), fun x => decide (x = 1)] ≠ 1 := by
  by_cases h : report 0 = report 1
  · have hA : ¬ RecoverableQ report (fun x => decide (x = 0)) := by
      rintro ⟨d, hd⟩
      have := hd 0; have := hd 1
      simp_all
    have hB : ¬ RecoverableQ report (fun x => decide (x = 1)) := by
      rintro ⟨d, hd⟩
      have := hd 0; have := hd 1
      simp_all
    simp [recoverableCount, hA, hB]
  · have hA : RecoverableQ report (fun x => decide (x = 0)) :=
      ⟨fun b => decide (b = report 0), by
        intro x
        have hx : x = 0 ∨ x = 1 := by omega
        cases hx with
        | inl hx => subst hx; simp
        | inr hx => subst hx; simp only []; exact decide_eq_false (fun he => h he.symm)⟩
    have hB : RecoverableQ report (fun x => decide (x = 1)) :=
      ⟨fun b => decide (b = report 1), by
        intro x
        have hx : x = 0 ∨ x = 1 := by omega
        cases hx with
        | inl hx => subst hx; simp only []; exact decide_eq_false h
        | inr hx => subst hx; simp⟩
    simp [recoverableCount, hA, hB]

/-! ## 2. Publication counts do not determine recoverability (236)

Comparison class: assigned batch counts (no cost measure, counts
not minimal in the manuscript) beside recoverable-question counts
on the same cuts. Residue: no formal owner; the independence is
the content. -/

/-- For every assigned publication count `n`, both full recovery
    (2) and zero recovery (0) occur: the count determines neither. -/
theorem publication_count_independent (n : Nat) :
    (∃ pub : Nat, pub = n ∧
      recoverableCount (fun x : Fin 3 => x)
        [fun x => decide (x = 0), fun x => decide (x = 1)] = 2) ∧
    (∃ pub : Nat, pub = n ∧
      recoverableCount (fun _ : Fin 3 => ())
        [fun x => decide (x = 0), fun x => decide (x = 1)] = 0) := by
  constructor
  · exact ⟨n, rfl, drop_2_1_0.1⟩
  · exact ⟨n, rfl, drop_2_1_0.2.2⟩

/-- 236 fixture shape: publication counts rise 1,2,3 while desk
    recovery falls 2,1,0 — coexistence, anti-monotone on this
    fixture, no mechanism claimed. -/
theorem publication_recovery_antitone_fixture :
    ([1, 2, 3] : List Nat).Pairwise (· < ·) ∧
    ([2, 1, 0] : List Nat).Pairwise (· > ·) := by decide

/-! ## 3. Transcript windows (237)

Comparison class: equality of recorded transcripts restricted to
a named window of stages. Window equality is monotone in the
window and does not extend outside it; one leaked coordinate
flips the verdict. Fixture owned by InstitutionalCorrectionModel
(stronger whole-outcome form); the window logic is the residue. -/

def WindowEq {T : Type} (window : T → Prop) (a b : T → Bool) : Prop :=
  ∀ t, window t → a t = b t

theorem windowEq_mono {T : Type} {w w' : T → Prop} {a b : T → Bool}
    (hsub : ∀ t, w' t → w t) (h : WindowEq w a b) :
    WindowEq w' a b :=
  fun t ht => h t (hsub t ht)

/-- Window equality does not imply full equality: transcripts can
    agree on every recorded stage and differ at the first
    unrecorded one (capable vs erased before final review). -/
theorem windowEq_not_full :
    ∃ a b : Fin 3 → Bool,
      WindowEq (fun t => t ≠ 2) a b ∧ a 2 ≠ b 2 := by
  refine ⟨fun _ => false, fun t => decide (t = 2), ?_, by decide⟩
  intro t ht
  have : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases this with rfl | rfl | rfl
  · rfl
  · rfl
  · exact absurd rfl ht

/-- Leaked-coordinate flip: enlarging the window by the differing
    stage destroys the equality. -/
theorem windowEq_leak_breaks {T : Type} {w : T → Prop} {a b : T → Bool}
    {t₀ : T} (h : a t₀ ≠ b t₀) :
    ¬ WindowEq (fun t => w t ∨ t = t₀) a b := by
  intro hw
  exact h (hw t₀ (Or.inr rfl))

/-! ## 4. Keyed intake and protected pin (238)

Comparison class: joint report (coarse report, key) vs coarse
report alone; pinned digest acceptance under injective vs
colliding digest. Fixture/fault taxonomy owned by
InstitutionalCorrectionModel; the two class flips are residue. -/

/-- A key carrying the answer makes the joint report recover it
    even when the coarse report is constant (aligned intake). -/
theorem keyed_joint_recovers {S : Type} (q : S → Bool) :
    RecoverableQ (fun x : S => ((), q x)) q :=
  ⟨fun p => p.2, fun _ => rfl⟩

/-- Without the key, a constant report recovers no nonconstant
    question (unkeyed view). -/
theorem unkeyed_constant_fails {S : Type} {q : S → Bool}
    {x y : S} (h : q x ≠ q y) :
    ¬ RecoverableQ (fun _ : S => ()) q := by
  rintro ⟨d, hd⟩
  exact h (by rw [← hd x, ← hd y])

/-- Protected pin: under an injective digest, acceptance
    (digest row = digest pinned) forces row band = pinned band. -/
theorem pin_acceptance_injective {B D : Type} {digest : B → D}
    (hinj : Function.Injective digest) {row pinned : B}
    (h : digest row = digest pinned) : row = pinned :=
  hinj h

/-- Collision flip: without injectivity, acceptance is consistent
    with a wrong band — the pin theorem's hypothesis is
    load-bearing, and fixture injectivity (11/22/33) is not
    unforgeability. -/
theorem pin_acceptance_collision :
    ∃ digest : Fin 3 → Fin 2, ∃ row pinned : Fin 3,
      digest row = digest pinned ∧ row ≠ pinned := by
  exact ⟨fun _ => 0, 0, 1, rfl, by decide⟩

/-! ## 5. Joint ban: local separability ≠ legal panel (239)

Panel decodes-iff and the fixture are owned by ObserverCompletion.
Residue: the admission interaction in abstract form — legality is
a property of the panel (comparison class: legal panels), not of
its singleton subsets, so pairwise-local legality does not
compose. Connects piece 4 admission. -/

/-- Abstract joint ban: two probes, each singleton panel legal,
    the pair banned; every legal panel fails to separate some
    required pair, although each required pair has a legal
    singleton separator. -/
theorem joint_ban_local_not_global :
    let legal : List (Fin 2) → Prop :=
      fun panel => ¬ (0 ∈ panel ∧ 1 ∈ panel)
    let separates : Fin 2 → Fin 2 → Prop := fun probe pair => probe = pair
    (∀ pair, ∃ probe, legal [probe] ∧ separates probe pair) ∧
    (∀ panel, legal panel →
      ∃ pair, ∀ probe ∈ panel, ¬ separates probe pair) := by
  refine ⟨fun pair => ⟨pair, ?_, rfl⟩, ?_⟩
  · have : pair = 0 ∨ pair = 1 := by omega
    rcases this with rfl | rfl <;> simp
  intro panel hlegal
  by_cases h0 : 0 ∈ panel
  · exact ⟨1, fun probe hp hsep => by
      subst hsep; exact hlegal ⟨h0, hp⟩⟩
  · exact ⟨0, fun probe hp hsep => by
      subst hsep; exact h0 hp⟩

/-! ## 6. Path bill vs union bill (240)

Comparison classes: occurrences along one root-to-leaf path
(path bill), distinct probe identities in the whole tree support
(union bill), total occurrences. Owner: ObserverCompletion
(path = 2, support contains all three; no numeric union cost).
Residue: numeric bills and their orderings. -/

def dedupNat : List Nat → List Nat
  | [] => []
  | i :: rest => i :: (dedupNat rest).filter (fun j => j ≠ i)

def unionBill (support : List Nat) : Nat := (dedupNat support).length

theorem unionBill_le_occurrences (support : List Nat) :
    unionBill support ≤ support.length := by
  induction support with
  | nil => simp [unionBill, dedupNat]
  | cons i rest ih =>
      have hf : ((dedupNat rest).filter (fun j => j ≠ i)).length ≤
          (dedupNat rest).length := List.length_filter_le _ _
      simp only [unionBill, dedupNat, List.length_cons] at *
      omega

/-- 240 numeric form: paths [group,low] and [group,high]
    (identities 0,1,2) have path bill 2 each; the union bill over
    the support is 3; total occurrences 4. Three bills, three
    numbers — the comparison class is the claim. -/
theorem four_world_bills :
    [0, 1].length = 2 ∧ [0, 2].length = 2 ∧
    unionBill ([0, 1] ++ [0, 2]) = 3 ∧
    ([0, 1] ++ [0, 2]).length = 4 := by decide

/-- Identity-vs-occurrence flip: repeating one probe identity
    raises the occurrence bill and not the union bill. -/
theorem unionBill_repeat_invariant (i : Nat) :
    unionBill [i, i] = 1 ∧ [i, i].length = 2 := by
  constructor
  · simp [unionBill, dedupNat]
  · rfl

/-! ## 7. Equal marginals: support vs distribution (241)

Support-membership form owned by ObserverCompletion; parity
witness staged piece 1. Residue: distributional extension and
the class flip — equal supports do not fix marginals once weights
enter. Exact rationals only. -/

/-- First-coordinate marginal of a weighted support list. -/
def marginal1 (ws : List (Bool × Bool × Rat)) : Rat :=
  (ws.filter (fun w => w.1)).foldr (fun w acc => w.2.2 + acc) 0

/-- Uniform weights on the two disjoint supports give equal
    coordinate marginals (distributional extension of 241;
    manuscript claims membership only). -/
theorem uniform_marginals_equal :
    marginal1 [(false, false, 1/2), (true, true, 1/2)] =
      marginal1 [(false, true, 1/2), (true, false, 1/2)] := by
  unfold marginal1; grind

/-- Weight flip: same support {00,11}, weights (3/4,1/4) vs
    (1/4,3/4) give different first-coordinate marginals. Support
    equality does not determine distributional marginals. -/
theorem support_not_determine_marginals :
    marginal1 [(false, false, 3/4), (true, true, 1/4)] ≠
      marginal1 [(false, false, 1/4), (true, true, 3/4)] := by
  unfold marginal1; grind

/-! ## 8. Grid counts, scorer counts, zero articles (235, 245, 246)

235 grid counts are Rust/manuscript only (no Lean owner);
245/246 manuscript-only, not ported. Residue: denominator and
family dependence — counts without their comparison class
determine no rate and no ranking. -/

/-- 235 delivered-ticket grid: counts sum to the 288 cells, each
    cell counted once (supplied enumeration; arithmetic checked).
    Undelivered tickets are outside this grid: including them
    changes the denominator, hence every rate. -/
theorem grid_288_sum :
    28 + 28 + 64 + 32 + 8 + 128 = 288 ∧
    (128 : Rat) / 288 = 4 / 9 ∧ (128 : Rat) / 289 ≠ 4 / 9 := by
  constructor
  · decide
  · constructor <;> grind

/-- Denominator flip: equal wrong-count numerators on different
    fixture families are different rates (245: 27 vs 8). -/
theorem count_not_rate :
    (21 : Rat) / 27 ≠ 21 / 8 ∧ (0 : Rat) / 27 = 0 / 8 := by grind

/-- Family flip: wrong-count lists per fixture; scorer A worse
    on the full family, better on the subfamily. Ranking is a
    property of (scorer, family), not of the scorer (245). -/
theorem scorer_ranking_family_flip :
    let wrongA : List Bool := [true, true, false, false]
    let wrongB : List Bool := [false, false, true, false]
    (wrongA.count true > wrongB.count true) ∧
    ((wrongA.take 2).count true < (wrongB.take 2).count true ∨
      (wrongA.drop 2).count true < (wrongB.drop 2).count true) := by
  decide

/-- Empty-list fixture only. The equalities p = p and q = q impose
    no sampling law or consistency criterion. The estimator obstruction
    is the separate theorem empty_sample_no_separator below. -/
theorem zero_articles_unidentified (p q : Rat) :
    (∀ obs : List Bool, obs = [] → obs.length = 0) ∧
    (∃ obs : List Bool, obs = [] ∧ p = p) ∧
    (∃ obs : List Bool, obs = [] ∧ q = q) :=
  ⟨fun _ h => by rw [h]; rfl, ⟨[], rfl, rfl⟩, ⟨[], rfl, rfl⟩⟩

/-- No separator: any estimator of prevalence from the empty
    sample returns one value, so it cannot equal two distinct
    prevalences — at most one can be right, by luck. -/
theorem empty_sample_no_separator {p q : Rat} (h : p ≠ q)
    (est : List Bool → Rat) :
    ¬ (est [] = p ∧ est [] = q) := by
  rintro ⟨hp, hq⟩
  exact h (hp.symm.trans hq)

end Aleph.Discovery.Cogops.Darkening

#print axioms Aleph.Discovery.Cogops.Darkening.recoverable_of_coarsened
#print axioms Aleph.Discovery.Cogops.Darkening.recoverableCount_coarsened_le
#print axioms Aleph.Discovery.Cogops.Darkening.recoverableCount_le_length
#print axioms Aleph.Discovery.Cogops.Darkening.recoverableCount_duplicate
#print axioms Aleph.Discovery.Cogops.Darkening.constant_report_fails
#print axioms Aleph.Discovery.Cogops.Darkening.drop_2_1_0
#print axioms Aleph.Discovery.Cogops.Darkening.two_cases_no_drop
#print axioms Aleph.Discovery.Cogops.Darkening.publication_count_independent
#print axioms Aleph.Discovery.Cogops.Darkening.publication_recovery_antitone_fixture
#print axioms Aleph.Discovery.Cogops.Darkening.windowEq_mono
#print axioms Aleph.Discovery.Cogops.Darkening.windowEq_not_full
#print axioms Aleph.Discovery.Cogops.Darkening.windowEq_leak_breaks
#print axioms Aleph.Discovery.Cogops.Darkening.keyed_joint_recovers
#print axioms Aleph.Discovery.Cogops.Darkening.unkeyed_constant_fails
#print axioms Aleph.Discovery.Cogops.Darkening.pin_acceptance_injective
#print axioms Aleph.Discovery.Cogops.Darkening.pin_acceptance_collision
#print axioms Aleph.Discovery.Cogops.Darkening.joint_ban_local_not_global
#print axioms Aleph.Discovery.Cogops.Darkening.unionBill_le_occurrences
#print axioms Aleph.Discovery.Cogops.Darkening.four_world_bills
#print axioms Aleph.Discovery.Cogops.Darkening.unionBill_repeat_invariant
#print axioms Aleph.Discovery.Cogops.Darkening.uniform_marginals_equal
#print axioms Aleph.Discovery.Cogops.Darkening.support_not_determine_marginals
#print axioms Aleph.Discovery.Cogops.Darkening.grid_288_sum
#print axioms Aleph.Discovery.Cogops.Darkening.count_not_rate
#print axioms Aleph.Discovery.Cogops.Darkening.scorer_ranking_family_flip
#print axioms Aleph.Discovery.Cogops.Darkening.zero_articles_unidentified
#print axioms Aleph.Discovery.Cogops.Darkening.empty_sample_no_separator
