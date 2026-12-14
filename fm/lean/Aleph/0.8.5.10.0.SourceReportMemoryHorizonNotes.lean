namespace ReportMemoryHorizonNotes

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

inductive LFile where
  | LatencyEndpoints | ReportGroundedRanking | ReportFibers | AdaptiveQueries
  | BoundedLoss | CheckedArchive | InterventionPlanning | JointReportStopping
  | MinimumRSI | SharedReportRanking
  deriving BEq

inductive Src where
  | latency_endpoints | report_grounded_ranking | report_fibers | memory_updates
  | adaptive_queries | compression | checked_archive | intervention_planning
  | joint_report_stopping | minimum_rsi | shared_report_ranking
  deriving BEq

-- Src.compression denotes deficiency_lp/compression.rs.
inductive TestFile where
  | latency_endpoints | report_grounded_ranking | adaptive_queries | checked_archive
  | distinguishing_update_words | future_equivalence_partition | future_memory
  | intervention_planning | joint_report_stopping | memory_updates | minimum_rsi
  | report_fibers | shared_report_ranking | task_compression
  deriving BEq

structure Row where
  dir : String
  leanFile : LFile
  src : Src
  testFile : TestFile

def rows : List Row := [
  ⟨"binary_comparison_parity", .LatencyEndpoints, .latency_endpoints, .latency_endpoints⟩,
  ⟨"checked_archive_memory", .CheckedArchive, .checked_archive, .checked_archive⟩,
  ⟨"combined_admission_horizon", .ReportGroundedRanking, .report_grounded_ranking, .report_grounded_ranking⟩,
  ⟨"comparison_evidence", .LatencyEndpoints, .latency_endpoints, .latency_endpoints⟩,
  ⟨"correction_window_enclosure", .AdaptiveQueries, .adaptive_queries, .adaptive_queries⟩,
  ⟨"declared_comparison_entailment", .LatencyEndpoints, .latency_endpoints, .latency_endpoints⟩,
  ⟨"distinguishing_update_words", .ReportFibers, .report_fibers, .distinguishing_update_words⟩,
  ⟨"finite_comparison_alphabet", .LatencyEndpoints, .latency_endpoints, .latency_endpoints⟩,
  ⟨"finite_stream_seed_product", .LatencyEndpoints, .latency_endpoints, .latency_endpoints⟩,
  ⟨"first_covered_change", .LatencyEndpoints, .latency_endpoints, .latency_endpoints⟩,
  ⟨"future_equivalence_partition", .ReportFibers, .report_fibers, .future_equivalence_partition⟩,
  ⟨"future_memory_capacity", .ReportFibers, .memory_updates, .future_memory⟩,
  ⟨"hold_sync_horizon", .ReportGroundedRanking, .report_grounded_ranking, .report_grounded_ranking⟩,
  ⟨"intervention_distinguishing_certificates", .InterventionPlanning, .intervention_planning, .intervention_planning⟩,
  ⟨"joint_comparison_defect", .LatencyEndpoints, .latency_endpoints, .latency_endpoints⟩,
  ⟨"joint_report_stopping", .JointReportStopping, .joint_report_stopping, .joint_report_stopping⟩,
  ⟨"latency_comparison_coverage", .LatencyEndpoints, .latency_endpoints, .latency_endpoints⟩,
  ⟨"memory_update_correspondence", .ReportFibers, .memory_updates, .memory_updates⟩,
  ⟨"minimum_rsi", .MinimumRSI, .minimum_rsi, .minimum_rsi⟩,
  ⟨"mixed_admission_budget", .ReportGroundedRanking, .report_grounded_ranking, .report_grounded_ranking⟩,
  ⟨"report_fibers_update_words", .ReportFibers, .report_fibers, .report_fibers⟩,
  ⟨"report_grounded_ranking", .ReportGroundedRanking, .report_grounded_ranking, .report_grounded_ranking⟩,
  ⟨"report_order_descent", .ReportGroundedRanking, .report_grounded_ranking, .report_grounded_ranking⟩,
  ⟨"report_sufficiency", .BoundedLoss, .compression, .task_compression⟩,
  ⟨"shared_report_ranking", .SharedReportRanking, .shared_report_ranking, .shared_report_ranking⟩,
  ⟨"uniform_sync_horizon", .ReportGroundedRanking, .latency_endpoints, .latency_endpoints⟩
]

def leanKeys : List LFile := [
  .LatencyEndpoints, .ReportGroundedRanking, .ReportFibers, .AdaptiveQueries,
  .BoundedLoss, .CheckedArchive, .InterventionPlanning, .JointReportStopping,
  .MinimumRSI, .SharedReportRanking
]

def srcKeys : List Src := [
  .latency_endpoints, .report_grounded_ranking, .report_fibers, .memory_updates,
  .adaptive_queries, .compression, .checked_archive, .intervention_planning,
  .joint_report_stopping, .minimum_rsi, .shared_report_ranking
]

def testKeys : List TestFile := [
  .latency_endpoints, .report_grounded_ranking, .adaptive_queries, .checked_archive,
  .distinguishing_update_words, .future_equivalence_partition, .future_memory,
  .intervention_planning, .joint_report_stopping, .memory_updates, .minimum_rsi,
  .report_fibers, .shared_report_ranking, .task_compression
]

def histogram {α : Type} [BEq α] (f : Row → α) (keys : List α) : List Nat :=
  keys.map (fun key => (rows.filter (fun r => f r == key)).length)

theorem note_count : rows.length = 26 := rfl

theorem lean_partition :
    leanKeys.length = 10 ∧
    histogram Row.leanFile leanKeys = [8,6,5,1,1,1,1,1,1,1] ∧
    8 + 6 + 5 + 7 * 1 = rows.length :=
  ⟨rfl, rfl, rfl⟩

theorem src_partition :
    srcKeys.length = 11 ∧
    histogram Row.src srcKeys = [9,5,3,2,1,1,1,1,1,1,1] ∧
    9 + 5 + 3 + 2 + 7 * 1 = rows.length :=
  ⟨rfl, rfl, rfl⟩

theorem test_partition :
    testKeys.length = 14 ∧
    histogram Row.testFile testKeys = [9,5,1,1,1,1,1,1,1,1,1,1,1,1] ∧
    9 + 5 + 12 * 1 = rows.length :=
  ⟨rfl, rfl, rfl⟩

universe u v

abbrev FirstFail (P : Nat → Prop) (k : Nat) : Prop :=
  (¬ P k) ∧ ∀ i, i < k → P i

-- The decision procedure is an input, not a decision principle for all Prop.
theorem scan (P : Nat → Prop) (d : ∀ i, Decidable (P i)) (n : Nat) :
    (∀ i, i < n → P i) ∨ ∃ k, k < n ∧ FirstFail P k := by
  induction n with
  | zero =>
    exact Or.inl (fun i hi => (Nat.not_lt_zero i hi).elim)
  | succ n ih =>
    rcases ih with hall | ⟨k, hk, hf⟩
    · cases d n with
      | isFalse hn => exact Or.inr ⟨n, Nat.lt_succ_self n, hn, hall⟩
      | isTrue hp =>
        left
        intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | e
        · exact hall i h
        · subst i
          exact hp
    · exact Or.inr ⟨k, Nat.lt_trans hk (Nat.lt_succ_self n), hf⟩

-- Remove one occupied slot, retaining every differently labelled slot.
theorem remove_slot {α : Type u} (a : α) (xs : List α) :
    a ∈ xs → ∃ ys : List α, ys.length + 1 = xs.length ∧
      ∀ b, b ∈ xs → b ≠ a → b ∈ ys := by
  induction xs with
  | nil =>
    intro h
    cases h
  | cons x xs ih =>
    intro h
    rcases List.mem_cons.mp h with e | ht
    · subst x
      refine ⟨xs, rfl, ?_⟩
      intro b hb ne
      rcases List.mem_cons.mp hb with e | ht'
      · exact (ne e).elim
      · exact ht'
    · obtain ⟨ys, hy, keep⟩ := ih ht
      refine ⟨x :: ys, ?_, ?_⟩
      · exact congrArg Nat.succ hy
      · intro b hb ne
        rcases List.mem_cons.mp hb with e | ht'
        · exact List.mem_cons.mpr (Or.inl e)
        · exact List.mem_cons.mpr (Or.inr (keep b ht' ne))

-- No injectivity or repeat premise is hidden in the cover.
theorem pigeonhole {R : Type v} [DecidableEq R] (r : Nat → R) (n : Nat) :
    ∀ c : List R, c.length = n → (∀ i, i ≤ n → r i ∈ c) →
      ∃ i j : Nat, i < j ∧ j ≤ n ∧ r i = r j := by
  induction n with
  | zero =>
    intro c hl hc
    cases c with
    | nil =>
      have h := hc 0 (Nat.le_refl 0)
      cases h
    | cons x xs => cases hl
  | succ n ih =>
    intro c hl hc
    rcases scan (fun i => r i ≠ r (n+1)) (fun _ => inferInstance) (n+1)
      with different | ⟨k, hk, bad⟩
    · obtain ⟨ys, hy, keep⟩ :=
        remove_slot (r (n+1)) c (hc (n+1) (Nat.le_refl _))
      have ly : ys.length = n := Nat.succ.inj (hy.trans hl)
      have prev : ∀ i, i ≤ n → r i ∈ ys := by
        intro i hi
        exact keep (r i) (hc i (Nat.le_trans hi (Nat.le_succ n)))
          (different i (Nat.lt_succ_of_le hi))
      obtain ⟨i, j, hij, hj, e⟩ := ih ys ly prev
      exact ⟨i, j, hij, Nat.le_trans hj (Nat.le_succ n), e⟩
    · cases decEq (r k) (r (n+1)) with
      | isTrue e => exact ⟨k, n+1, hk, Nat.le_refl _, e⟩
      | isFalse ne => exact (bad.1 ne).elim

structure Model (S : Type u) (R : Type v) where
  report : S → R
  better : S → S → Prop               -- better new old
  irrefl : ∀ a, ¬ better a a
  trans : ∀ {a b c}, better a b → better b c → better a c
  grounded : ∀ a b c d, report a = report c → report b = report d →
    better a b → better c d

variable {S : Type u} {R : Type v}

abbrev Step (m : Model S R) (s : Nat → S) (k : Nat) : Prop :=
  m.better (s (k+1)) (s k)

theorem compose_prefix (m : Model S R) (s : Nat → S) (j : Nat) :
    (∀ k, k < j → Step m s k) → ∀ i, i < j → m.better (s j) (s i) := by
  induction j with
  | zero =>
    intro _ i hi
    exact (Nat.not_lt_zero i hi).elim
  | succ j ih =>
    intro h i hi
    have last := h j (Nat.lt_succ_self j)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hij | e
    · exact m.trans last
        (ih (fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self j))) i hij)
    · subst i
      exact last

theorem repeat_blocks (m : Model S R) (s : Nat → S) {i j : Nat}
    (hij : i < j) (eqr : m.report (s i) = m.report (s j)) :
    ¬ (∀ k, k < j → Step m s k) := by
  intro hall
  exact m.irrefl (s i)
    (m.grounded (s j) (s i) (s i) (s i) eqr.symm rfl
      (compose_prefix m s j hall i hij))

-- Does not need decidability of the state comparison.
theorem finite_horizon [DecidableEq R] (m : Model S R) (s : Nat → S)
    (n : Nat) (c : List R) (hl : c.length = n)
    (hc : ∀ i, i ≤ n → m.report (s i) ∈ c) :
    ¬ (∀ k, k < n → Step m s k) := by
  obtain ⟨i, j, hij, hj, e⟩ := pigeonhole (fun t => m.report (s t)) n c hl hc
  intro hall
  exact repeat_blocks m s hij e (fun k hk => hall k (Nat.lt_of_lt_of_le hk hj))

theorem first_by_repeat (m : Model S R) (s : Nat → S)
    (d : ∀ k, Decidable (Step m s k)) {i j : Nat}
    (hij : i < j) (e : m.report (s i) = m.report (s j)) :
    ∃ k, k < j ∧ FirstFail (Step m s) k := by
  rcases scan (Step m s) d j with hall | hf
  · exact (repeat_blocks m s hij e hall).elim
  · exact hf

theorem first_in_cover [DecidableEq R] (m : Model S R) (s : Nat → S)
    (d : ∀ k, Decidable (Step m s k)) (n : Nat) (c : List R)
    (hl : c.length = n) (hc : ∀ i, i ≤ n → m.report (s i) ∈ c) :
    ∃ k, k < n ∧ FirstFail (Step m s) k := by
  rcases scan (Step m s) d n with hall | hf
  · exact (finite_horizon m s n c hl hc hall).elim
  · exact hf

/-- `first_in_cover` already returns a failure index strictly below `n`.
The name is unchanged. The bound is that index, not `n + 1`. -/
theorem n_plus_one_steps [DecidableEq R] (m : Model S R) (s : Nat → S)
    (d : ∀ k, Decidable (Step m s k)) (n : Nat) (c : List R)
    (hl : c.length = n) (hc : ∀ i, i ≤ n+1 → m.report (s i) ∈ c) :
    ∃ k, k < n ∧ FirstFail (Step m s) k := by
  obtain ⟨k, hk, hf⟩ := first_in_cover m s d n c hl
    (fun i hi => hc i (Nat.le_trans hi (Nat.le_succ n)))
  exact ⟨k, hk, hf⟩

def natModel : Model Nat Nat where
  report := fun x => x
  better := fun new old => old < new
  irrefl := fun x => Nat.lt_irrefl x
  trans := fun hab hbc => Nat.lt_trans hbc hab
  grounded := by
    intro a b c d hac hbd h
    subst c
    subst d
    exact h

def aba (a b k : Nat) : Nat := if k = 1 then b else a

-- A above B: the first edge fails; the edge reaching the repeat succeeds.
theorem aba_before :
    aba 1 0 0 ≠ aba 1 0 1 ∧ aba 1 0 2 = aba 1 0 0 ∧
    FirstFail (Step natModel (aba 1 0)) 0 ∧ Step natModel (aba 1 0) 1 := by
  refine ⟨by decide, rfl, ⟨Nat.not_lt_zero 1, ?_⟩, Nat.zero_lt_succ 0⟩
  intro i hi
  exact (Nat.not_lt_zero i hi).elim

-- B above A: a successful edge precedes the first failure, at the repeat.
theorem aba_at :
    aba 0 1 0 ≠ aba 0 1 1 ∧ aba 0 1 2 = aba 0 1 0 ∧
    Step natModel (aba 0 1) 0 ∧ FirstFail (Step natModel (aba 0 1)) 1 := by
  refine ⟨by decide, rfl, Nat.zero_lt_succ 0, Nat.not_lt_zero 1, ?_⟩
  intro i hi
  have e : i = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.zero_le i)
  subst i
  exact Nat.zero_lt_succ 0

def mismatch (a b : Bool) : Bool := a != b

theorem closed_two (a b : Bool) :
    Bool.xor (mismatch a b) (mismatch b a) = false := by
  cases a <;> cases b <;> rfl

theorem closed_three (a b c : Bool) :
    Bool.xor (Bool.xor (mismatch a b) (mismatch b c)) (mismatch c a) = false := by
  cases a <;> cases b <;> cases c <;> rfl

theorem all_mismatch_triangle (a b c : Bool) :
    ¬ (mismatch a b = true ∧ mismatch b c = true ∧ mismatch c a = true) := by
  intro ⟨hab, hbc, hca⟩
  have h := closed_three a b c
  rw [hab, hbc, hca] at h
  cases h

structure Evidence where
  namesModule : Bool
  namesTest : Bool
  noteRead : Bool

abbrev NamesBoth (e : Evidence) : Prop :=
  e.namesModule = true ∧ e.namesTest = true

theorem note_reference_not_check (e : Evidence) (names : NamesBoth e)
    (unread : e.noteRead = false) :
    NamesBoth e ∧ ¬ (e.noteRead = true) := by
  refine ⟨names, ?_⟩
  intro h
  have bad : false = true := unread.symm.trans h
  cases bad

theorem citation_does_not_entail_read :
    ¬ (∀ e : Evidence, NamesBoth e → e.noteRead = true) := by
  intro h
  let e : Evidence := ⟨true, true, false⟩
  have names : NamesBoth e := ⟨rfl, rfl⟩
  exact (note_reference_not_check e names rfl).2 (h e names)

#print axioms note_count
#print axioms lean_partition
#print axioms src_partition
#print axioms test_partition
#print axioms scan
#print axioms remove_slot
#print axioms pigeonhole
#print axioms compose_prefix
#print axioms repeat_blocks
#print axioms finite_horizon
#print axioms first_by_repeat
#print axioms first_in_cover
#print axioms n_plus_one_steps
#print axioms aba_before
#print axioms aba_at
#print axioms closed_two
#print axioms closed_three
#print axioms all_mismatch_triangle
#print axioms note_reference_not_check
#print axioms citation_does_not_entail_read

end ReportMemoryHorizonNotes
