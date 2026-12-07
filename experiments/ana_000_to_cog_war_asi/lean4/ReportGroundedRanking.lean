import Init.Data.List.Nat.Pairwise
import Init.Data.List.Perm

namespace ReportGroundedRanking

def Grounded {S R : Type} (report : S → R) (dominates : S → S → Prop) : Prop :=
  ∀ x y x' y', report x = report x' → report y = report y' →
    dominates x y → dominates x' y'

theorem collision_excludes_dominance {S R : Type}
    (report : S → R) (dominates : S → S → Prop)
    (grounded : Grounded report dominates) (irrefl : ∀ s, ¬ dominates s s)
    (earlier later : S) (same : report later = report earlier) :
    ¬ dominates later earlier :=
  fun improved => irrefl earlier (grounded later earlier earlier earlier same rfl improved)

def AdjacentImprovement {S : Type} {n : Nat} (seq : Fin n → S)
    (dominates : S → S → Prop) : Prop :=
  ∀ i : Nat, ∀ bound : i + 1 < n,
    dominates (seq ⟨i + 1, bound⟩) (seq ⟨i, by omega⟩)

theorem adjacent_implies_pairwise {S : Type} {n : Nat} (seq : Fin n → S)
    (dominates : S → S → Prop) (step : AdjacentImprovement seq dominates)
    (trans : ∀ x y z, dominates x y → dominates y z → dominates x z)
    (i j : Fin n) (before : i.val < j.val) : dominates (seq j) (seq i) := by
  obtain ⟨k, bound⟩ := j
  induction k with
  | zero =>
    change i.val < 0 at before
    omega
  | succ k ih =>
    change i.val < k + 1 at before
    have current := step k bound
    by_cases eq : i.val = k
    · have same : i = (⟨k, by omega⟩ : Fin n) := Fin.ext eq
      rw [same]
      exact current
    · exact trans _ _ _ current (ih (by omega) (show i.val < k by omega))

theorem grounded_trace_distinct {S R : Type} {n : Nat}
    (seq : Fin n → S) (report : S → R) (dominates : S → S → Prop)
    (grounded : Grounded report dominates) (irrefl : ∀ s, ¬ dominates s s)
    (trans : ∀ x y z, dominates x y → dominates y z → dominates x z)
    (step : AdjacentImprovement seq dominates) :
    (List.ofFn (fun i => report (seq i))).Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj before
  simp only [List.getElem_ofFn]
  intro same
  exact collision_excludes_dominance report dominates grounded irrefl _ _ same.symm
    (adjacent_implies_pairwise seq dominates step trans _ _ before)

theorem distinct_reports_have_index_rank {R : Type} [DecidableEq R]
    (reports : List R) (distinct : reports.Nodup) :
    ∃ rank : R → Nat, ∀ i (within : i < reports.length), rank reports[i] = i :=
  ⟨fun r => reports.idxOf r, fun i within => distinct.idxOf_getElem i within⟩

theorem trace_rank_iff_distinct {S R : Type} [DecidableEq R] {n : Nat}
    (seq : Fin n → S) (report : S → R) :
    (∃ rank : R → Nat, AdjacentImprovement seq (fun x y => rank (report y) < rank (report x))) ↔
      (List.ofFn (fun i => report (seq i))).Nodup := by
  constructor
  · rintro ⟨rank, step⟩
    apply grounded_trace_distinct seq report
      (fun x y => rank (report y) < rank (report x)) _ _ _ step
    · intro x y x' y' sameX sameY h
      simpa only [← sameX, ← sameY] using h
    · exact fun _ => Nat.lt_irrefl _
    · exact fun _ _ _ xy yz => Nat.lt_trans yz xy
  · intro distinct
    obtain ⟨rank, index⟩ := distinct_reports_have_index_rank _ distinct
    refine ⟨rank, ?_⟩
    intro i bound
    have now := index i (by simp; omega)
    have next := index (i+1) (by simpa using bound)
    simp only [List.getElem_ofFn] at now next
    change rank (report (seq ⟨i, by omega⟩)) < rank (report (seq ⟨i+1, bound⟩))
    omega

theorem grounded_trace_carrier_bound {S R : Type} {n : Nat} (seq : Fin n → S)
    (report : S → R) (dominates : S → S → Prop) (carrier : List R)
    (covered : ∀ i, report (seq i) ∈ carrier)
    (grounded : Grounded report dominates) (irrefl : ∀ s, ¬ dominates s s)
    (trans : ∀ x y z, dominates x y → dominates y z → dominates x z)
    (step : AdjacentImprovement seq dominates) : n ≤ carrier.length := by
  have distinct := grounded_trace_distinct seq report dominates
    grounded irrefl trans step
  have subset : List.ofFn (fun i => report (seq i)) ⊆ carrier := by
    intro r member
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact covered i
  simpa using distinct.length_le_of_subset subset

#print axioms collision_excludes_dominance
#print axioms adjacent_implies_pairwise
#print axioms grounded_trace_distinct
#print axioms distinct_reports_have_index_rank
#print axioms trace_rank_iff_distinct
#print axioms grounded_trace_carrier_bound

def reportOrder {S R : Type} (report : S → R) (dominates : S → S → Prop)
    (a b : R) : Prop :=
  ∃ x y, report x = a ∧ report y = b ∧ dominates x y

theorem report_order_agrees {S R : Type} (report : S → R) (dominates : S → S → Prop)
    (grounded : Grounded report dominates) (x y : S) :
    reportOrder report dominates (report x) (report y) ↔ dominates x y := by
  constructor
  · rintro ⟨a, b, sameA, sameB, edge⟩
    exact grounded a b x y sameA sameB edge
  · intro edge
    exact ⟨x, y, rfl, rfl, edge⟩

theorem grounding_iff_report_factor {S R : Type} (report : S → R)
    (dominates : S → S → Prop) :
    Grounded report dominates ↔
      ∃ order : R → R → Prop, ∀ x y, order (report x) (report y) ↔ dominates x y := by
  constructor
  · exact fun grounded => ⟨reportOrder report dominates, report_order_agrees report dominates grounded⟩
  · rintro ⟨order, agrees⟩ x y x' y' hx hy edge
    apply (agrees x' y').mp
    rw [← hx, ← hy]
    exact (agrees x y).mpr edge

theorem report_factor_unique_on_image {S R : Type} (report : S → R) (dominates : S → S → Prop)
    (order : R → R → Prop) (agrees : ∀ x y, order (report x) (report y) ↔ dominates x y)
    (x y : S) : order (report x) (report y) ↔ reportOrder report dominates (report x) (report y) :=
  (agrees x y).trans (report_order_agrees report dominates
    ((grounding_iff_report_factor report dominates).mpr ⟨order, agrees⟩) x y).symm

theorem report_order_strict {S R : Type} (report : S → R) (dominates : S → S → Prop)
    (grounded : Grounded report dominates) (irrefl : ∀ s, ¬ dominates s s)
    (trans : ∀ x y z, dominates x y → dominates y z → dominates x z) :
    (∀ a, ¬ reportOrder report dominates a a) ∧
    (∀ a b c, reportOrder report dominates a b → reportOrder report dominates b c →
      reportOrder report dominates a c) := by
  constructor
  · rintro a ⟨x, y, hx, hy, h⟩
    exact irrefl y (grounded x y y y (hx.trans hy.symm) rfl h)
  · rintro a b c ⟨x, y, hx, hy, first⟩ ⟨y', z, hy', hz, second⟩
    exact ⟨x, z, hx, hz, trans x y z first
      (grounded y' z y z (hy'.trans hy.symm) rfl second)⟩

theorem failed_step_before_capacity {S R : Type} (seq : Nat → S)
    (report : S → R) (dominates : S → S → Prop) (carrier : List R)
    (covered : ∀ i, report (seq i) ∈ carrier)
    (grounded : Grounded report dominates) (irrefl : ∀ s, ¬ dominates s s)
    (trans : ∀ x y z, dominates x y → dominates y z → dominates x z) :
    ∃ k < carrier.length, ¬ dominates (seq (k+1)) (seq k) := by
  classical
  apply Classical.byContradiction
  intro missing
  let trajectory (i : Fin (carrier.length + 1)) := seq i.val
  have steps : AdjacentImprovement trajectory dominates := by
    intro i bound
    by_cases h : dominates (seq (i+1)) (seq i)
    · exact h
    · exact False.elim (missing ⟨i, by omega, h⟩)
  have size := grounded_trace_carrier_bound trajectory report dominates carrier
    (fun i => covered i.val) grounded irrefl trans steps
  omega

theorem step_into_repeat_can_improve :
    let report (t : Nat) := if t = 1 then 0 else 1
    report 0 = report 2 ∧ report 0 ≠ report 1 ∧ report 1 < report 2 ∧ ¬ report 0 < report 1 := by
  decide

#print axioms report_order_agrees
#print axioms grounding_iff_report_factor
#print axioms report_factor_unique_on_image
#print axioms report_order_strict
#print axioms failed_step_before_capacity
#print axioms step_into_repeat_can_improve

theorem admitted_prefix_budget (budget : Nat → Nat) (admitted : Nat → Prop) (n : Nat)
    (charged : ∀ k, admitted k → budget (k + 1) < budget k)
    (prefixAdmitted : ∀ k < n, admitted k) : n + budget n ≤ budget 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prior := ih (fun k hk => prefixAdmitted k (by omega))
    have drop := charged n (prefixAdmitted n (Nat.lt_succ_self n))
    omega

theorem admission_fails_by_budget (budget : Nat → Nat) (admitted : Nat → Prop)
    (charged : ∀ k, admitted k → budget (k + 1) < budget k) :
    ∃ k ≤ budget 0, ¬ admitted k := by
  classical
  apply Classical.byContradiction
  intro missing
  have all (k : Nat) (before : k < budget 0 + 1) : admitted k := by
    by_cases h : admitted k
    · exact h
    · exact False.elim (missing ⟨k, by omega, h⟩)
  have limit := admitted_prefix_budget budget admitted (budget 0 + 1) charged all
  omega

theorem admission_fails_by_combined_bound {S R : Type} (seq : Nat → S)
    (report : S → R) (dominates : S → S → Prop) (carrier : List R)
    (covered : ∀ i, report (seq i) ∈ carrier)
    (grounded : Grounded report dominates) (irrefl : ∀ s, ¬ dominates s s)
    (trans : ∀ x y z, dominates x y → dominates y z → dominates x z)
    (budget : Nat → Nat) (admitted : Nat → Prop)
    (improves : ∀ k, admitted k → dominates (seq (k + 1)) (seq k))
    (charged : ∀ k, admitted k → budget (k + 1) < budget k) :
    ∃ k ≤ min (carrier.length - 1) (budget 0), ¬ admitted k := by
  obtain ⟨a, before, fails⟩ :=
    failed_step_before_capacity seq report dominates carrier covered grounded irrefl trans
  obtain ⟨b, under, unpaid⟩ := admission_fails_by_budget budget admitted charged
  have within : a ≤ carrier.length - 1 := by omega
  by_cases le : carrier.length - 1 ≤ budget 0
  · exact ⟨a, by rw [Nat.min_eq_left le]; exact within, fun h => fails (improves a h)⟩
  · have le' : budget 0 ≤ carrier.length - 1 := by omega
    exact ⟨b, by rw [Nat.min_eq_right le']; exact under, unpaid⟩

def SaturatingAdmissionTrace (reports initial tick : Nat) : Nat :=
  min tick (min (reports - 1) initial)

theorem combined_admission_bound_attained (reports initial : Nat) (nonempty : 0 < reports) :
    let cap := min (reports - 1) initial
    let state := SaturatingAdmissionTrace reports initial
    let budget := fun k => initial - state k
    let admitted := fun k => state k < state (k + 1)
    (∀ k, state k < reports) ∧
    (∀ k, admitted k → budget (k + 1) < budget k) ∧
    (∀ k, admitted k ↔ k < cap) := by
  dsimp [SaturatingAdmissionTrace]
  refine ⟨?_, ?_, ?_⟩
  · intro k
    omega
  · intro k improves
    omega
  · intro k
    omega

#print axioms admitted_prefix_budget
#print axioms admission_fails_by_budget
#print axioms admission_fails_by_combined_bound
#print axioms combined_admission_bound_attained

def UnchargedCount (charged : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => UnchargedCount charged n + if charged n then 0 else 1

theorem mixed_prefix_budget (budget : Nat → Nat) (admitted : Nat → Prop)
    (charged : Nat → Bool) (n : Nat) (prefixAdmitted : ∀ k < n, admitted k)
    (monotone : ∀ k, admitted k → budget (k + 1) ≤ budget k)
    (drop : ∀ k, admitted k → charged k = true → budget (k + 1) < budget k) :
    n + budget n ≤ budget 0 + UnchargedCount charged n := by
  induction n with
  | zero => simp [UnchargedCount]
  | succ n ih =>
    have prior := ih (fun k hk => prefixAdmitted k (by omega))
    have valid := prefixAdmitted n (Nat.lt_succ_self n)
    cases mark : charged n with
    | false =>
      have charge := monotone n valid
      simp [UnchargedCount, mark]
      omega
    | true =>
      have charge := drop n valid mark
      simp [UnchargedCount, mark]
      omega

theorem charged_count_within_budget (budget : Nat → Nat) (admitted : Nat → Prop)
    (charged : Nat → Bool) (n : Nat) (prefixAdmitted : ∀ k < n, admitted k)
    (monotone : ∀ k, admitted k → budget (k + 1) ≤ budget k)
    (drop : ∀ k, admitted k → charged k = true → budget (k + 1) < budget k) :
    n - UnchargedCount charged n + budget n ≤ budget 0 := by
  have count (m : Nat) : UnchargedCount charged m ≤ m := by
    induction m with
    | zero => simp [UnchargedCount]
    | succ n ih =>
      cases mark : charged n <;> simp [UnchargedCount, mark] <;> omega
  have bound := mixed_prefix_budget budget admitted charged n prefixAdmitted monotone drop
  have within := count n
  omega

theorem mixed_admission_fails_by_budget (budget : Nat → Nat) (admitted : Nat → Prop)
    (charged : Nat → Bool) (allowance : Nat)
    (monotone : ∀ k, admitted k → budget (k + 1) ≤ budget k)
    (drop : ∀ k, admitted k → charged k = true → budget (k + 1) < budget k)
    (freeCap : ∀ n, (∀ k < n, admitted k) → UnchargedCount charged n ≤ allowance) :
    ∃ k ≤ budget 0 + allowance, ¬ admitted k := by
  classical
  apply Classical.byContradiction
  intro missing
  let n := budget 0 + allowance + 1
  have all (k : Nat) (within : k < n) : admitted k := by
    by_cases h : admitted k
    · exact h
    · exact False.elim (missing ⟨k, by dsimp [n] at within; omega, h⟩)
  have limit := mixed_prefix_budget budget admitted charged n all monotone drop
  have limitFree := freeCap n all
  dsimp [n] at limit limitFree
  omega

theorem mixed_admission_combined_bound {S R : Type} (seq : Nat → S)
    (report : S → R) (dominates : S → S → Prop) (carrier : List R)
    (covered : ∀ i, report (seq i) ∈ carrier)
    (grounded : Grounded report dominates) (irrefl : ∀ s, ¬ dominates s s)
    (trans : ∀ x y z, dominates x y → dominates y z → dominates x z)
    (budget : Nat → Nat) (admitted : Nat → Prop) (charged : Nat → Bool) (allowance : Nat)
    (improves : ∀ k, admitted k → dominates (seq (k + 1)) (seq k))
    (monotone : ∀ k, admitted k → budget (k + 1) ≤ budget k)
    (drop : ∀ k, admitted k → charged k = true → budget (k + 1) < budget k)
    (freeCap : ∀ n, (∀ k < n, admitted k) → UnchargedCount charged n ≤ allowance) :
    ∃ k ≤ min (carrier.length - 1) (budget 0 + allowance), ¬ admitted k := by
  obtain ⟨a, before, fails⟩ :=
    failed_step_before_capacity seq report dominates carrier covered grounded irrefl trans
  obtain ⟨b, under, unpaid⟩ := mixed_admission_fails_by_budget budget admitted charged allowance
    monotone drop freeCap
  by_cases le : carrier.length - 1 ≤ budget 0 + allowance
  · exact ⟨a, by omega, fun h => fails (improves a h)⟩
  · exact ⟨b, by omega, unpaid⟩

theorem uncharged_chain_bypasses_budget (n : Nat) :
    let state := fun t => min t n
    let budget : Nat → Nat := fun _ => 0
    let charged : Nat → Bool := fun _ => false
    (∀ t, state t < n + 1) ∧
    (∀ t < n, state t < state (t + 1) ∧ budget (t + 1) ≤ budget t) ∧
    (∀ t, charged t = true → budget (t + 1) < budget t) := by
  dsimp
  refine ⟨fun t => by omega, fun t h => ⟨by omega, Nat.le_refl _⟩, ?_⟩
  simp

private theorem uncharged_after (threshold n : Nat) :
    UnchargedCount (fun k => decide (k < threshold)) n = n - threshold := by
  induction n with
  | zero => simp [UnchargedCount]
  | succ n ih =>
    by_cases before : n < threshold
    · simp [UnchargedCount, before, ih]
      omega
    · simp [UnchargedCount, before, ih]
      omega

theorem mixed_admission_bound_attained (reports initial allowance : Nat) (positive : 0 < reports) :
    let cap := min (reports - 1) (initial + allowance)
    let state := fun k => min k cap
    let budget := fun k => initial - state k
    let charged := fun k => decide (k < initial)
    let admitted := fun k => state k < state (k + 1)
    (∀ k, state k < reports) ∧
    (∀ k, admitted k → budget (k + 1) ≤ budget k) ∧
    (∀ k, admitted k → charged k = true → budget (k + 1) < budget k) ∧
    (∀ n, (∀ k < n, admitted k) → UnchargedCount charged n ≤ allowance) ∧
    (∀ k, admitted k ↔ k < cap) := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    omega
  · intro k _
    omega
  · intro k advances marked
    have before := of_decide_eq_true marked
    omega
  · intro n prefixAdmitted
    rw [uncharged_after]
    have bound : n ≤ min (reports - 1) (initial + allowance) := by
      apply Nat.le_of_not_gt
      intro tooLong
      have step := prefixAdmitted _ tooLong
      omega
    omega
  · intro k
    omega

#print axioms mixed_prefix_budget
#print axioms charged_count_within_budget
#print axioms mixed_admission_fails_by_budget
#print axioms mixed_admission_combined_bound
#print axioms uncharged_chain_bypasses_budget
#print axioms mixed_admission_bound_attained

theorem decision_tick_bound (decision : Nat → Nat) (stride n : Nat)
    (first : decision 0 ≤ stride)
    (next : ∀ k < n, decision (k + 1) ≤ decision k + stride) :
    decision n ≤ (n + 1) * stride := by
  induction n with
  | zero => simpa using first
  | succ n ih =>
    have prior := ih (fun k hk => next k (by omega))
    have advance := next n (Nat.lt_succ_self n)
    rw [Nat.succ_mul]
    omega

theorem hold_sync_first_refusal_bound {S R : Type} (seq : Nat → S)
    (report : S → R) (dominates : S → S → Prop) (carrier : List R)
    (covered : ∀ i, report (seq i) ∈ carrier)
    (grounded : Grounded report dominates) (irrefl : ∀ s, ¬ dominates s s)
    (trans : ∀ x y z, dominates x y → dominates y z → dominates x z)
    (admitted : Nat → Prop) (improves : ∀ k, admitted k → dominates (seq (k + 1)) (seq k))
    (decision : Nat → Nat) (hold : Nat) (first : decision 0 ≤ hold + 1)
    (next : ∀ k, admitted k → decision (k + 1) ≤ decision k + (hold + 1)) :
    ∃ k < carrier.length, (¬ admitted k) ∧
      (∀ j < k, admitted j) ∧ decision k ≤ carrier.length * (hold + 1) := by
  classical
  obtain ⟨bound, under, fails⟩ :=
    failed_step_before_capacity seq report dominates carrier covered grounded irrefl trans
  have firstFailure (b : Nat) (failure : ¬ admitted b) :
      ∃ k ≤ b, (¬ admitted k) ∧ ∀ j < k, admitted j := by
    induction b using Nat.strongRecOn with
    | ind b ih =>
      by_cases earlier : ∃ j < b, ¬ admitted j
      · obtain ⟨j, before, bad⟩ := earlier
        obtain ⟨k, le, stop, prior⟩ := ih j before bad
        exact ⟨k, by omega, stop, prior⟩
      · exact ⟨b, Nat.le_refl _, failure, fun j before =>
          Classical.byContradiction (fun bad => earlier ⟨j, before, bad⟩)⟩
  obtain ⟨k, le, stop, prior⟩ := firstFailure bound (fun admit => fails (improves bound admit))
  have deadline := decision_tick_bound decision (hold + 1) k first (fun j hj => next j (prior j hj))
  exact ⟨k, by omega, stop, prior, Nat.le_trans deadline (Nat.mul_le_mul_right _ (by omega))⟩

theorem hold_sync_bound_attained (count hold : Nat) (positive : 0 < count) :
    let report := fun k => min k (count - 1)
    let sample := fun k (_ : Nat) => report (k + 1)
    let stable := fun k => ∀ j ≤ hold, sample k j = sample k 0
    let admitted := fun k => report k < sample k 0 ∧ stable k
    let decision := fun k => (k + 1) * (hold + 1)
    (∀ k, report k < count) ∧
    (∀ k, admitted k ↔ k < count - 1) ∧
    decision 0 = hold + 1 ∧
    (∀ k, decision (k + 1) = decision k + (hold + 1)) ∧
    decision (count - 1) = count * (hold + 1) := by
  dsimp
  refine ⟨fun k => by omega, ?_, by simp, fun k => Nat.succ_mul _ _, ?_⟩
  · intro k
    simp
    omega
  · rw [show count - 1 + 1 = count by omega]

theorem hold_sync_refusal_can_be_fresh :
    let baseline := 0
    let sample := fun j : Nat => if j = 1 then 1 else 2
    baseline < sample 0 ∧ sample 0 = sample 2 ∧
      ¬ (∀ j ≤ 2, sample j = sample 0) := by
  refine ⟨by decide, by decide, ?_⟩
  intro stable
  have interior := stable 1 (by decide)
  contradiction

theorem untimed_admission_can_wait (ceiling hold : Nat) :
    ∃ decision : Nat → Nat,
      (∀ k, decision (k + 1) = decision k + (hold + 1)) ∧ ceiling < decision 0 := by
  refine ⟨fun k => ceiling + 1 + (k + 1) * (hold + 1), ?_, ?_⟩
  · intro k
    change ceiling + 1 + ((k + 1) + 1) * (hold + 1) =
      ceiling + 1 + (k + 1) * (hold + 1) + (hold + 1)
    rw [Nat.succ_mul, Nat.add_assoc (ceiling + 1)]
  · simp only [Nat.zero_add, Nat.one_mul]
    omega

#print axioms decision_tick_bound
#print axioms hold_sync_first_refusal_bound
#print axioms hold_sync_bound_attained
#print axioms hold_sync_refusal_can_be_fresh
#print axioms untimed_admission_can_wait

theorem covered_uniform_sync_repeats {V R : Type} (report : Nat → V → R) (lag : Nat)
    (observed : V → V → Prop) (coverage : ∀ v, ∃ observer, observed observer v)
    (agrees : ∀ observer v, observed observer v → report (lag - lag) v = report lag v) :
    report lag = report 0 := by
  funext v
  obtain ⟨observer, edge⟩ := coverage v
  simpa using (agrees observer v edge).symm

theorem uniform_sync_first_failure {S R : Type} (seq : Nat → S) (report : S → R)
    (dominates : S → S → Prop) (carrier : List R) (covered : ∀ i, report (seq i) ∈ carrier)
    (grounded : Grounded report dominates) (irrefl : ∀ x, ¬ dominates x x)
    (trans : ∀ x y z, dominates x y → dominates y z → dominates x z)
    (admitted : Nat → Prop) (lag : Nat) (positive : 0 < lag)
    (improves : ∀ k, admitted k → dominates (seq (k + 1)) (seq k))
    (sync : admitted (lag - 1) → report (seq lag) = report (seq 0)) :
    ∃ k < min lag carrier.length, ¬ admitted k ∧ ∀ j < k, admitted j := by
  classical
  have lagFailure : ∃ k < lag, ¬ admitted k := by
    apply Classical.byContradiction
    intro none
    have all (k : Nat) (before : k < lag) : admitted k :=
      Classical.byContradiction (fun fail => none ⟨k, before, fail⟩)
    let trace (i : Fin (lag + 1)) := seq i.val
    have steps : AdjacentImprovement trace dominates :=
      fun k bound => improves k (all k (by omega))
    have desc := adjacent_implies_pairwise trace dominates steps trans
      ⟨0, by omega⟩ ⟨lag, by omega⟩ positive
    exact collision_excludes_dominance report dominates grounded irrefl _ _
      (sync (all (lag - 1) (by omega))) desc
  have capacityFailure : ∃ k < carrier.length, ¬ admitted k := by
    obtain ⟨k, under, fail⟩ :=
      failed_step_before_capacity seq report dominates carrier covered grounded irrefl trans
    exact ⟨k, under, fun accepted => fail (improves k accepted)⟩
  have witness : ∃ k < min lag carrier.length, ¬ admitted k := by
    by_cases short : lag ≤ carrier.length
    · simpa [Nat.min_eq_left short] using lagFailure
    · simpa [Nat.min_eq_right (show carrier.length ≤ lag by omega)] using capacityFailure
  obtain ⟨k, under, fail⟩ := witness
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases earlier : ∃ j < k, ¬ admitted j
    · obtain ⟨j, before, bad⟩ := earlier
      exact ih j before (by omega) bad
    · exact ⟨k, under, fail, fun j before =>
        Classical.byContradiction (fun bad => earlier ⟨j, before, bad⟩)⟩

theorem uniform_sync_skip_bound_attained (count lag : Nat) (positive : 0 < count)
    (delay : 0 < lag) :
    let report := fun k => min k (count - 1)
    let admitted := fun k => report k < report (k + 1) ∧
      (lag ≤ k + 1 → report (k + 1 - lag) = report (k + 1))
    (∀ k, report k < count) ∧ (∀ k, admitted k ↔ k + 1 < min lag count) := by
  dsimp
  refine ⟨fun k => by omega, fun k => ?_⟩
  constructor
  · rintro ⟨step, compare⟩
    by_cases full : lag ≤ k + 1
    · have same := compare full
      omega
    · omega
  · intro before
    exact ⟨by omega, fun full => by omega⟩

theorem uniform_sync_clipped_first_failure {S R : Type} (seq : Nat → S)
    (report : S → R) (dominates : S → S → Prop) (lag : Nat) (positive : 0 < lag)
    (grounded : Grounded report dominates) (irrefl : ∀ x, ¬ dominates x x) :
    ¬ (dominates (seq 1) (seq 0) ∧ report (seq (1 - lag)) = report (seq 1)) := by
  rintro ⟨step, agrees⟩
  have zero : 1 - lag = 0 := by omega
  rw [zero] at agrees
  exact collision_excludes_dominance report dominates grounded irrefl _ _ agrees.symm step

theorem uniform_sync_refusal_routes (improves defined agrees : Prop) :
    (improves → defined → (¬ (improves ∧ defined ∧ agrees) ↔ ¬ agrees)) ∧
    (¬ defined → ¬ (improves ∧ defined ∧ agrees)) := by
  exact ⟨fun hi hd => by simp [hi, hd], fun missing admitted => missing admitted.2.1⟩

theorem uniform_sync_order_can_fail_before_lag :
    let report := fun k : Nat => if k < 2 then 0 else 1
    (∀ k, report k < 2) ∧ report 2 = 1 ∧
      ¬ (report 0 < report 1) ∧ ¬ (2 ≤ 1) := by
  refine ⟨fun k => ?_, by decide, by decide, by decide⟩
  change (if k < 2 then 0 else 1) < 2
  split <;> decide

#print axioms covered_uniform_sync_repeats
#print axioms uniform_sync_first_failure
#print axioms uniform_sync_skip_bound_attained
#print axioms uniform_sync_clipped_first_failure
#print axioms uniform_sync_refusal_routes
#print axioms uniform_sync_order_can_fail_before_lag

end ReportGroundedRanking
