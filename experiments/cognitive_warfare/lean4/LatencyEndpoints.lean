import Init.Data.List.Perm
import Init.Data.List.OfFn

namespace LatencyEndpoints

def EndpointsAgree {R : Type} (report : Nat → R) (lag tick : Nat) : Prop :=
  report (tick - lag) = report tick

theorem constant_window_agrees {R : Type} (report : Nat → R) (lag tick : Nat)
    (constant : ∀ i, tick - lag ≤ i → i ≤ tick → report i = report tick) :
    EndpointsAgree report lag tick :=
  constant (tick - lag) (Nat.le_refl _) (Nat.sub_le _ _)

theorem full_windows_iff_periodic {R : Type} (report : Nat → R) (lag : Nat) :
    (∀ tick ≥ lag, EndpointsAgree report lag tick) ↔
      ∀ t, report t = report (t + lag) := by
  constructor
  · intro h t
    have same := h (t + lag) (by omega)
    simpa [EndpointsAgree] using same
  · intro h tick full
    unfold EndpointsAgree
    have same := h (tick - lag)
    rwa [Nat.sub_add_cancel full] at same

theorem clipped_windows_force_constant {R : Type} (report : Nat → R) (lag : Nat)
    (positive : 0 < lag) (agree : ∀ tick, EndpointsAgree report lag tick) :
    ∀ tick, report tick = report 0 := by
  intro tick
  induction tick using Nat.strongRecOn with
  | ind tick ih =>
    by_cases ht : tick = 0
    · rw [ht]
    · have earlier : tick - lag < tick := by omega
      exact (agree tick).symm.trans (ih (tick - lag) earlier)

theorem alternating_lag_two_agrees :
    (∀ tick ≥ 2, EndpointsAgree (fun t => t % 2) 2 tick) ∧
    (∀ tick, tick % 2 ≠ (tick + 1) % 2) ∧
    ¬ EndpointsAgree (fun t => t % 2) 2 1 := by
  refine ⟨(full_windows_iff_periodic (fun t => t % 2) 2).mpr ?_, ?_, by unfold EndpointsAgree; decide⟩
  · intro t
    omega
  · intro t
    omega

def ProbeDefect {P : Type} (bad : P → Bool) : List P → Nat
  | [] => 0
  | probe :: rest => (if bad probe then 1 else 0) + ProbeDefect bad rest

theorem zero_probe_defect_iff {P : Type} (bad : P → Bool) (probes : List P) :
    ProbeDefect bad probes = 0 ↔ ∀ probe ∈ probes, bad probe = false := by
  induction probes with
  | nil => simp [ProbeDefect]
  | cons p rest ih =>
    cases h : bad p <;> simp [ProbeDefect, h, ih]

theorem positive_probe_defect_iff {P : Type} (bad : P → Bool) (probes : List P) :
    0 < ProbeDefect bad probes ↔ ∃ probe ∈ probes, bad probe = true := by
  induction probes with
  | nil => simp [ProbeDefect]
  | cons p rest ih =>
    cases h : bad p <;> simp [ProbeDefect, h, ih, List.mem_cons] <;> omega

def EndpointDefect {V R : Type} [DecidableEq R] (report : V → Nat → R)
    (lag : V → V → Nat → Nat) (tick : Nat) (probes : List (V × V)) : Nat :=
  ProbeDefect (fun probe => decide
    (report probe.1 (tick - lag probe.1 probe.2 tick) ≠ report probe.1 tick)) probes

theorem endpoint_defect_zero_iff {V R : Type} [DecidableEq R] (report : V → Nat → R)
    (lag : V → V → Nat → Nat) (tick : Nat) (probes : List (V × V)) :
    EndpointDefect report lag tick probes = 0 ↔
      ∀ probe ∈ probes, EndpointsAgree (report probe.1) (lag probe.1 probe.2 tick) tick := by
  unfold EndpointDefect
  rw [zero_probe_defect_iff]
  simp [EndpointsAgree]

#print axioms constant_window_agrees
#print axioms full_windows_iff_periodic
#print axioms clipped_windows_force_constant
#print axioms alternating_lag_two_agrees
#print axioms zero_probe_defect_iff
#print axioms positive_probe_defect_iff
#print axioms endpoint_defect_zero_iff

/-- Equality propagates in both directions along each tested pair. -/
inductive ConnectedTicks (compared : Nat → Nat → Prop) : Nat → Nat → Prop where
  | refl (i) : ConnectedTicks compared i i
  | edge : compared i j → ConnectedTicks compared i j
  | symm : ConnectedTicks compared i j → ConnectedTicks compared j i
  | trans : ConnectedTicks compared i j → ConnectedTicks compared j k → ConnectedTicks compared i k

theorem comparison_connectivity_iff {R : Type} (compared : Nat → Nat → Prop)
    (report : Nat → R) :
    (∀ i j, compared i j → report i = report j) ↔
      (∀ i j, ConnectedTicks compared i j → report i = report j) := by
  constructor
  · intro agrees i j connected
    induction connected with
    | refl => rfl
    | edge tested => exact agrees _ _ tested
    | symm _ ih => exact ih.symm
    | trans _ _ first second => exact first.trans second
  · exact fun constant i j tested => constant i j (.edge tested)

theorem disconnected_ticks_can_differ (compared : Nat → Nat → Prop) (a b : Nat)
    (disconnected : ¬ ConnectedTicks compared a b) :
    ∃ report : Nat → Bool, (∀ i j, compared i j → report i = report j) ∧
      report a ≠ report b := by
  classical
  let report (i : Nat) := if ConnectedTicks compared a i then true else false
  refine ⟨report, ?_, ?_⟩
  · intro i j tested
    have same : ConnectedTicks compared a i ↔ ConnectedTicks compared a j :=
      ⟨fun h => .trans h (.edge tested), fun h => .trans h (.symm (.edge tested))⟩
    simp [report, same]
  · simp [report, ConnectedTicks.refl, disconnected]

theorem forced_agreement_iff_connected (compared : Nat → Nat → Prop) (a b : Nat) :
    (∀ report : Nat → Bool, (∀ i j, compared i j → report i = report j) →
      report a = report b) ↔ ConnectedTicks compared a b := by
  constructor
  · intro forced
    apply Classical.byContradiction
    intro disconnected
    obtain ⟨report, agrees, differs⟩ := disconnected_ticks_can_differ compared a b disconnected
    exact differs (forced report agrees)
  · exact fun connected report agrees =>
      (comparison_connectivity_iff compared report).mp agrees a b connected

theorem earlier_comparison_connects_prefix (compared : Nat → Nat → Prop) (limit : Nat)
    (covered : ∀ j, 0 < j → j ≤ limit → ∃ i < j, compared i j) :
    ∀ j ≤ limit, ConnectedTicks compared 0 j := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro within
    by_cases zero : j = 0
    · subst j
      exact .refl 0
    · obtain ⟨i, earlier, tested⟩ := covered j (by omega) within
      exact .trans (ih i earlier (by omega)) (.edge tested)

theorem changing_lags_can_hide_changes :
    let lag := fun tick : Nat => if tick % 2 = 0 then 2 else 4
    (∀ tick, 0 < lag tick ∧ lag tick ≤ 4) ∧
    (∀ tick, lag tick ≤ tick → EndpointsAgree (fun t => t % 2) (lag tick) tick) ∧
    (∀ tick, tick % 2 ≠ (tick + 1) % 2) := by
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · intro tick
    split <;> omega
  · intro tick full
    unfold EndpointsAgree
    by_cases even : tick % 2 = 0 <;> simp [even] at full ⊢ <;> omega
  · intro tick
    omega

#print axioms comparison_connectivity_iff
#print axioms disconnected_ticks_can_differ
#print axioms forced_agreement_iff_connected
#print axioms earlier_comparison_connects_prefix
#print axioms changing_lags_can_hide_changes

theorem copies_trace_to_seed {R : Type} (report : Nat → R) (seed last : Nat)
    (copies : ∀ t, seed ≤ t → t ≤ last → ∃ s < t, report s = report t) :
    ∀ t ≤ last, ∃ s < seed, report s = report t := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro within
    by_cases early : t < seed
    · exact ⟨t, early, rfl⟩
    · obtain ⟨s, before, same⟩ := copies t (by omega) within
      obtain ⟨i, start, value⟩ := ih s before (by omega)
      exact ⟨i, start, value.trans same⟩

theorem seed_product_bounds_distinct {A B : Type} (a : Nat → A) (b : Nat → B)
    (seed last : Nat)
    (copyA : ∀ t, seed ≤ t → t ≤ last → ∃ s < t, a s = a t)
    (copyB : ∀ t, seed ≤ t → t ≤ last → ∃ s < t, b s = b t)
    (distinct : (List.ofFn (fun t : Fin (last + 1) => (a t.val, b t.val))).Nodup) :
    last + 1 ≤ seed * seed := by
  let left := List.ofFn (fun t : Fin seed => a t.val)
  let right := List.ofFn (fun t : Fin seed => b t.val)
  let pairs := left.flatMap (fun x => right.map (fun y => (x, y)))
  have covered : List.ofFn (fun t : Fin (last + 1) => (a t.val, b t.val)) ⊆ pairs := by
    intro value member
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp member
    obtain ⟨p, pi, ha⟩ := copies_trace_to_seed a seed last copyA t.val (by omega)
    obtain ⟨q, qi, hb⟩ := copies_trace_to_seed b seed last copyB t.val (by omega)
    exact List.mem_flatMap.mpr ⟨a t.val, List.mem_ofFn.mpr ⟨⟨p, pi⟩, ha⟩,
      List.mem_map.mpr ⟨b t.val, List.mem_ofFn.mpr ⟨⟨q, qi⟩, hb⟩, rfl⟩⟩
  have productLength (xs : List A) :
      (xs.flatMap (fun x => right.map (fun y => (x, y)))).length =
        xs.length * right.length := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  have length := distinct.length_le_of_subset covered
  rw [List.length_ofFn] at length
  change last + 1 ≤ (left.flatMap (fun x => right.map (fun y => (x, y)))).length at length
  rw [productLength] at length
  simpa [left, right] using length

theorem common_source_forces_repeat {V R : Type} (report : V → Nat → R)
    (compared : V → Nat → Nat → Prop) (old now : Nat)
    (paths : ∀ v, ConnectedTicks (compared v) old now)
    (fresh : (fun v => report v old) ≠ (fun v => report v now)) :
    ∃ v i j, compared v i j ∧ report v i ≠ report v j := by
  classical
  apply Classical.byContradiction
  intro none
  apply fresh
  funext v
  apply (comparison_connectivity_iff (compared v) (report v)).mp _ old now (paths v)
  intro i j tested
  exact Classical.byContradiction (fun different => none ⟨v, i, j, tested, different⟩)

def heterogeneousReport (tick : Nat) : Nat × Nat :=
  match tick with
  | 1 | 5 => (1, 1)
  | 3 => (0, 1)
  | 4 => (1, 0)
  | _ => (0, 0)

def heterogeneousSources (i : Fin 3) : Nat × Nat :=
  if i.val = 0 then (2, 1) else if i.val = 1 then (1, 2) else (4, 3)

theorem lag_three_admits_three_steps :
    ∀ i : Fin 3,
      let t := i.val + 3
      let (a, b) := heterogeneousSources i
      a < t ∧ b < t ∧ t - a ≤ 3 ∧ t - b ≤ 3 ∧
      (heterogeneousReport a).1 = (heterogeneousReport t).1 ∧
      (heterogeneousReport b).2 = (heterogeneousReport t).2 ∧
      (heterogeneousReport (t - 1)).1 * 2 + (heterogeneousReport (t - 1)).2 <
        (heterogeneousReport t).1 * 2 + (heterogeneousReport t).2 := by
  decide

#print axioms copies_trace_to_seed
#print axioms seed_product_bounds_distinct
#print axioms common_source_forces_repeat
#print axioms lag_three_admits_three_steps

def seedPalette {R : Type} [BEq R] (report : Nat → R) (seed : Nat) : List R :=
  (List.ofFn (fun t : Fin seed => report t.val)).eraseDups

private theorem erased_palette_nodup {R : Type} [BEq R] [LawfulBEq R] (xs : List R) :
    xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons r rs =>
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨?_, erased_palette_nodup _⟩
    intro duplicate
    have absent := (List.mem_filter.mp (List.mem_eraseDups.mp duplicate)).2
    simp at absent
termination_by xs.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem seed_palette_mem_iff {R : Type} [BEq R] [LawfulBEq R] (report : Nat → R)
    (seed : Nat) (value : R) : value ∈ seedPalette report seed ↔
      ∃ t < seed, report t = value := by
  rw [seedPalette, List.mem_eraseDups, List.mem_ofFn]
  exact ⟨fun ⟨t, ht⟩ => ⟨t.val, t.isLt, ht⟩,
    fun ⟨t, before, ht⟩ => ⟨⟨t, before⟩, ht⟩⟩

theorem seed_palette_capacity {R : Type} [BEq R] [LawfulBEq R] (report : Nat → R)
    (seed : Nat) (carrier : List R) (covered : ∀ t < seed, report t ∈ carrier) :
    (seedPalette report seed).length ≤ min seed carrier.length := by
  have unique : (seedPalette report seed).Nodup := erased_palette_nodup _
  have ownLength : (seedPalette report seed).length ≤ seed := by
    simpa [List.length_ofFn] using unique.length_le_of_subset
      (fun _ member => List.mem_eraseDups.mp member)
  have carrierLength : (seedPalette report seed).length ≤ carrier.length := by
    apply unique.length_le_of_subset
    intro r member
    obtain ⟨t, before, rfl⟩ := (seed_palette_mem_iff report seed r).mp member
    exact covered t before
  exact Nat.le_min.mpr ⟨ownLength, carrierLength⟩

private def paletteTuples {R : Type} : List (List R) → List (List R)
  | [] => [[]]
  | choices :: tail => choices.flatMap (fun x => (paletteTuples tail).map (fun rest => x :: rest))

theorem palette_tuple_count {R : Type} (palettes : List (List R)) :
    (paletteTuples palettes).length = (palettes.map List.length).prod := by
  induction palettes with
  | nil => rfl
  | cons choices rest ih =>
    simp only [paletteTuples, List.map_cons, List.prod_cons, List.length_flatMap, List.length_map, ih]
    induction choices with
    | nil => simp
    | cons choice others hi => simp [hi, Nat.succ_mul, Nat.add_comm]

private theorem report_in_palette_product {V R : Type} (streams : List V)
    (value : V → R) (palette : V → List R) (covered : ∀ v ∈ streams, value v ∈ palette v) :
    streams.map value ∈ paletteTuples (streams.map palette) := by
  induction streams with
  | nil => simp [paletteTuples]
  | cons v rest ih =>
    exact List.mem_flatMap.mpr ⟨value v, covered v List.mem_cons_self,
      List.mem_map.mpr ⟨rest.map value, ih (fun w hw => covered w (List.mem_cons_of_mem v hw)), rfl⟩⟩

theorem finite_stream_seed_product_bound {V R : Type} [BEq R] [LawfulBEq R]
    (streams : List V) (report : V → Nat → R) (seed last : Nat)
    (copies : ∀ v ∈ streams, ∀ t, seed ≤ t → t ≤ last → ∃ s < t, report v s = report v t)
    (distinct : (List.ofFn (fun t : Fin (last + 1) => streams.map (fun v => report v t.val))).Nodup) :
    last + 1 ≤ (streams.map (fun v => (seedPalette (report v) seed).length)).prod := by
  have length := distinct.length_le_of_subset (l₂ := paletteTuples (streams.map (fun v =>
    seedPalette (report v) seed))) ?_
  · simpa only [List.length_ofFn, palette_tuple_count, List.map_map, Function.comp_def] using length
  · intro tuple member
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp member
    apply report_in_palette_product
    intro v listed
    exact (seed_palette_mem_iff (report v) seed (report v t.val)).mpr
      (copies_trace_to_seed (report v) seed last (copies v listed) _ (by omega))

theorem finite_stream_seed_carrier_bound {V R : Type} [BEq R] [LawfulBEq R]
    (streams : List V) (report : V → Nat → R) (seed last : Nat) (carrier : V → List R)
    (covered : ∀ v ∈ streams, ∀ t < seed, report v t ∈ carrier v)
    (copies : ∀ v ∈ streams, ∀ t, seed ≤ t → t ≤ last → ∃ s < t, report v s = report v t)
    (distinct : (List.ofFn (fun t : Fin (last + 1) => streams.map (fun v => report v t.val))).Nodup) :
    last + 1 ≤ (streams.map (fun v => min seed (carrier v).length)).prod := by
  apply Nat.le_trans (finite_stream_seed_product_bound streams report seed last copies distinct)
  clear distinct copies last
  induction streams with
  | nil => exact Nat.le_refl _
  | cons v rest ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (seed_palette_capacity (report v) seed (carrier v) (covered v List.mem_cons_self))
      (ih (fun w hw => covered w (List.mem_cons_of_mem v hw)))

theorem bounded_staleness_supplies_seed_copies {R : Type} (report : Nat → R)
    (lag : Nat → Nat) (seed last : Nat)
    (covered : ∀ t, seed ≤ t → t ≤ last →
      0 < lag t ∧ lag t ≤ seed ∧ EndpointsAgree report (lag t) t) :
    ∀ t, seed ≤ t → t ≤ last → ∃ s < t, report s = report t := by
  intro t postSeed within
  obtain ⟨positive, age, agrees⟩ := covered t postSeed within
  exact ⟨t - lag t, by omega, agrees⟩

#print axioms seed_palette_mem_iff
#print axioms seed_palette_capacity
#print axioms palette_tuple_count
#print axioms finite_stream_seed_product_bound
#print axioms finite_stream_seed_carrier_bound
#print axioms bounded_staleness_supplies_seed_copies

theorem probe_defect_live_partition {P : Type} (bad live : P → Bool) (declared : List P) :
    ProbeDefect bad declared =
      ProbeDefect bad (declared.filter live) + ProbeDefect bad (declared.filter fun p => !live p) := by
  induction declared with
  | nil => rfl
  | cons p rest ih =>
    cases present : live p <;> cases mismatch : bad p <;>
      simp [ProbeDefect, present, mismatch, ih] <;> omega

theorem live_zero_transfer_iff_declared_covered {P : Type} [DecidableEq P]
    (declared live : List P) :
    (∀ bad : P → Bool, ProbeDefect bad live = 0 → ProbeDefect bad declared = 0) ↔
      declared ⊆ live := by
  constructor
  · intro transfer p required
    apply Classical.byContradiction
    intro missing
    let bad (q : P) := decide (q = p)
    have liveZero : ProbeDefect bad live = 0 := (zero_probe_defect_iff bad live).mpr (by
      intro q member
      have different : q ≠ p := fun same => missing (same ▸ member)
      simp [bad, different])
    have clean := (zero_probe_defect_iff bad declared).mp (transfer bad liveZero) p required
    simp [bad] at clean
  · intro covered bad clean
    exact (zero_probe_defect_iff bad declared).mpr (fun p required =>
      (zero_probe_defect_iff bad live).mp clean p (covered required))

def DeclaredGlues {P : Type} (views : P → Option Bool) (declared : List P) : Prop :=
  ∀ p ∈ declared, views p = some true

theorem declared_gluing_iff_no_issues {P : Type} (views : P → Option Bool)
    (declared : List P) : DeclaredGlues views declared ↔
      (¬ ∃ p ∈ declared, views p = none) ∧ (¬ ∃ p ∈ declared, views p = some false) := by
  constructor
  · intro certified
    refine ⟨?_, ?_⟩
    · rintro ⟨p, required, missing⟩
      have agrees := certified p required
      simp [missing] at agrees
    · rintro ⟨p, required, mismatch⟩
      have agrees := certified p required
      simp [mismatch] at agrees
  · rintro ⟨noMissing, noMismatch⟩ p required
    cases view : views p with
    | none => exact False.elim (noMissing ⟨p, required, view⟩)
    | some good =>
      cases good with
      | false => exact False.elim (noMismatch ⟨p, required, view⟩)
      | true => rfl

theorem declared_gluing_iff_live_and_omitted {P : Type} (views : P → Option Bool)
    (live : P → Bool) (declared : List P) : DeclaredGlues views declared ↔
      DeclaredGlues views (declared.filter live) ∧
        DeclaredGlues views (declared.filter fun p => !live p) := by
  constructor
  · intro certified
    exact ⟨fun p member => certified p (List.mem_filter.mp member).1,
      fun p member => certified p (List.mem_filter.mp member).1⟩
  · rintro ⟨present, omitted⟩ p required
    cases active : live p with
    | false => exact omitted p (List.mem_filter.mpr ⟨required, by simp [active]⟩)
    | true => exact present p (List.mem_filter.mpr ⟨required, active⟩)

theorem nonempty_live_can_hide_mismatch :
    let bad : Bool → Bool := not
    ProbeDefect bad [true] = 0 ∧ ProbeDefect bad [false, true] = 1 := by
  decide

theorem older_view_can_restore_agreement :
    let report := fun t : Nat => t % 2
    ¬ EndpointsAgree report 1 2 ∧ EndpointsAgree report 2 2 := by
  dsimp [EndpointsAgree]
  decide

#print axioms probe_defect_live_partition
#print axioms live_zero_transfer_iff_declared_covered
#print axioms declared_gluing_iff_no_issues
#print axioms declared_gluing_iff_live_and_omitted
#print axioms nonempty_live_can_hide_mismatch
#print axioms older_view_can_restore_agreement

theorem all_eligible_views_mismatch_iff_no_return {R : Type} (report : Nat → R)
    (start tick : Nat) :
    (∀ source, start ≤ source → source < tick → report source ≠ report tick) ↔
      (∀ lag, 0 < lag → lag ≤ tick - start → ¬ EndpointsAgree report lag tick) := by
  constructor
  · intro fresh lag positive within
    exact fresh (tick - lag) (by omega) (by omega)
  · intro mismatch source inEpoch earlier
    have fails := mismatch (tick - source) (by omega) (by omega)
    have sourceTick : tick - (tick - source) = source := by omega
    simpa only [EndpointsAgree, sourceTick] using fails

theorem first_covered_change_detected {R : Type} (report : Nat → R)
    (start tick lag : Nat) (positive : 0 < lag) (within : lag ≤ tick - start)
    (quiet : ∀ source, start ≤ source → source < tick → report source = report start)
    (changed : report tick ≠ report start) : ¬ EndpointsAgree report lag tick := by
  intro agrees
  exact changed (agrees.symm.trans (quiet (tick - lag) (by omega) (by omega)))

theorem first_covered_change_is_first_mismatch {R : Type} (report : Nat → R)
    (lag : Nat → Nat) (start tick : Nat) (after : start < tick)
    (eligible : ∀ t, start < t → t ≤ tick → 0 < lag t ∧ lag t ≤ t - start)
    (quiet : ∀ s, start ≤ s → s < tick → report s = report start)
    (changed : report tick ≠ report start) :
    (∀ t, start < t → t < tick → EndpointsAgree report (lag t) t) ∧
      ¬ EndpointsAgree report (lag tick) tick := by
  obtain ⟨positive, within⟩ := eligible tick after (Nat.le_refl _)
  refine ⟨?_, first_covered_change_detected report start tick _ positive within quiet changed⟩
  intro t late before
  obtain ⟨older, inside⟩ := eligible t late (Nat.le_of_lt before)
  exact (quiet (t - lag t) (by omega) (by omega)).trans (quiet t (by omega) before).symm

theorem first_covered_change_blocks_admission {R : Type} (report : Nat → R)
    (start tick lag : Nat) (positive : 0 < lag) (within : lag ≤ tick - start)
    (quiet : ∀ s, start ≤ s → s < tick → report s = report start)
    (changed : report tick ≠ report start) (admitted : Prop)
    (required : admitted → EndpointsAgree report lag tick) : ¬ admitted :=
  fun accepted => first_covered_change_detected report start tick lag positive within
    quiet changed (required accepted)

theorem local_return_can_pass_joint_comparison :
    let a := fun t : Nat => t % 2
    let b := fun t : Nat => if t = 0 then 0 else 1
    let rank := fun r : Nat × Nat => if r.2 = 0 then 0 else 2 - r.1
    a 0 = a 2 ∧ a 1 ≠ a 2 ∧
      EndpointsAgree a 2 2 ∧ EndpointsAgree b 1 2 ∧
      rank (a 0, b 0) < rank (a 1, b 1) ∧ rank (a 1, b 1) < rank (a 2, b 2) := by
  dsimp [EndpointsAgree]
  decide

theorem finite_stream_joint_collision {V R : Type} (streams : List V)
    (report : V → Nat → R) (carrier : V → List R)
    (covered : ∀ v ∈ streams, ∀ t, report v t ∈ carrier v) :
    let size := (streams.map (fun v => (carrier v).length)).prod
    let joint := fun t => streams.map (fun v => report v t)
    ∃ i j, i < j ∧ j ≤ size ∧ joint i = joint j := by
  classical
  let size := (streams.map (fun v => (carrier v).length)).prod
  let joint := fun t => streams.map (fun v => report v t)
  change ∃ i j, i < j ∧ j ≤ size ∧ joint i = joint j
  apply Classical.byContradiction
  intro noCollision
  let history := List.ofFn (fun t : Fin (size + 1) => joint t.val)
  have unique : history.Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj before same
    have bound : j < size + 1 := by simpa only [history, List.length_ofFn] using hj
    have equal : joint i = joint j := by simpa only [history, List.getElem_ofFn] using same
    exact noCollision ⟨i, j, before, by omega, equal⟩
  have subset : history ⊆ paletteTuples (streams.map carrier) := by
    intro tuple listed
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp listed
    exact report_in_palette_product streams (fun v => report v t.val) carrier
      (fun v member => covered v member t.val)
  have length := unique.length_le_of_subset subset
  have impossible : size + 1 ≤ size := by
    simpa only [history, List.length_ofFn, palette_tuple_count, List.map_map, Function.comp_def, size]
      using length
  omega

#print axioms all_eligible_views_mismatch_iff_no_return
#print axioms first_covered_change_detected
#print axioms first_covered_change_is_first_mismatch
#print axioms first_covered_change_blocks_admission
#print axioms local_return_can_pass_joint_comparison
#print axioms finite_stream_joint_collision

theorem declared_comparisons_forced_iff (established required : Nat → Nat → Prop) :
    (∀ report : Nat → Bool, (∀ a b, established a b → report a = report b) →
      ∀ a b, required a b → report a = report b) ↔
      ∀ a b, required a b → ConnectedTicks established a b := by
  constructor
  · intro forced a b declared
    exact (forced_agreement_iff_connected established a b).mp
      (fun report agrees => forced report agrees a b declared)
  · intro paths report agrees a b declared
    exact (forced_agreement_iff_connected established a b).mpr (paths a b declared) report agrees

theorem comparison_component_labels_exact (established : Nat → Nat → Prop) :
    ∃ (C : Type) (label : Nat → C), ∀ a b, label a = label b ↔ ConnectedTicks established a b := by
  let components : Setoid Nat := ⟨ConnectedTicks established,
    ⟨ConnectedTicks.refl, ConnectedTicks.symm, ConnectedTicks.trans⟩⟩
  exact ⟨Quotient components, Quotient.mk components, fun a b =>
    ⟨@Quotient.exact Nat components a b, @Quotient.sound Nat components a b⟩⟩

theorem redundant_comparisons_preserve_components (established required : Nat → Nat → Prop)
    (redundant : ∀ a b, required a b → ConnectedTicks established a b) (a b : Nat) :
    ConnectedTicks (fun x y => established x y ∨ required x y) a b ↔
      ConnectedTicks established a b := by
  constructor
  · intro path
    induction path with
    | refl t => exact .refl t
    | edge checked => exact checked.elim ConnectedTicks.edge (redundant _ _)
    | symm _ ih => exact .symm ih
    | trans _ _ first second => exact .trans first second
  · intro path
    induction path with
    | refl t => exact .refl t
    | edge checked => exact .edge (.inl checked)
    | symm _ ih => exact .symm ih
    | trans _ _ first second => exact .trans first second

theorem entailed_gluing_iff_delivered {P R : Type} [DecidableEq R]
    (established : Nat → Nat → Prop) (required : List P) (slot : P → Nat × Nat)
    (report : Nat → R) (delivered : P → Bool)
    (agrees : ∀ a b, established a b → report a = report b)
    (entailed : ∀ p ∈ required, ConnectedTicks established (slot p).1 (slot p).2) :
    DeclaredGlues (fun p => if delivered p then
      some (decide (report (slot p).1 = report (slot p).2)) else none) required ↔
      ∀ p ∈ required, delivered p = true := by
  constructor
  · intro certified p member
    have passing := certified p member
    cases arrives : delivered p <;> simp [arrives] at passing ⊢
  · intro allDelivered p member
    have same := (comparison_connectivity_iff established report).mp agrees _ _ (entailed p member)
    simp [allDelivered p member, same]

theorem joint_endpoint_entailment_iff {V : Type} (established : V → Nat → Nat → Prop)
    (a b : Nat) :
    (∀ report : V → Nat → Bool,
      (∀ v i j, established v i j → report v i = report v j) →
      (fun v => report v a) = (fun v => report v b)) ↔
      ∀ v, ConnectedTicks (established v) a b := by
  classical
  constructor
  · intro forced v
    apply (forced_agreement_iff_connected (established v) a b).mp
    intro values valuesAgree
    let report (w : V) (t : Nat) := if w = v then values t else false
    have agrees (w i j) (checked : established w i j) : report w i = report w j := by
      by_cases same : w = v
      · subst w
        simpa [report] using valuesAgree i j checked
      · simp [report, same]
    simpa [report] using congrFun (forced report agrees) v
  · intro paths report agrees
    funext v
    exact (forced_agreement_iff_connected (established v) a b).mpr
      (paths v) (report v) (agrees v)

#print axioms declared_comparisons_forced_iff
#print axioms comparison_component_labels_exact
#print axioms redundant_comparisons_preserve_components
#print axioms entailed_gluing_iff_delivered
#print axioms joint_endpoint_entailment_iff

def ComparisonEvidence {R : Type} (equal different : Nat → Nat → Prop) (report : Nat → R) : Prop :=
  (∀ i j, equal i j → report i = report j) ∧
    (∀ i j, different i j → report i ≠ report j)

def AcrossKnownMismatch (equal different : Nat → Nat → Prop) (a b : Nat) : Prop :=
  ∃ i j, different i j ∧
    ((ConnectedTicks equal i a ∧ ConnectedTicks equal j b) ∨
      (ConnectedTicks equal i b ∧ ConnectedTicks equal j a))

theorem comparison_evidence_satisfiable_iff (equal different : Nat → Nat → Prop) :
    (∃ (R : Type) (report : Nat → R), ComparisonEvidence equal different report) ↔
      ∀ i j, different i j → ¬ ConnectedTicks equal i j := by
  constructor
  · rintro ⟨R, report, agrees, differs⟩ i j tested path
    exact differs i j tested ((comparison_connectivity_iff equal report).mp agrees i j path)
  · intro compatible
    obtain ⟨R, label, identifies⟩ := comparison_component_labels_exact equal
    exact ⟨R, label, fun i j edge => (identifies i j).mpr (.edge edge),
      fun i j tested same => compatible i j tested ((identifies i j).mp same)⟩

theorem covered_mismatch_sound {R : Type} (equal different : Nat → Nat → Prop)
    (report : Nat → R) (evidence : ComparisonEvidence equal different report) (a b : Nat)
    (witness : AcrossKnownMismatch equal different a b) : report a ≠ report b := by
  obtain ⟨i, j, differs, paths⟩ := witness
  have follows := (comparison_connectivity_iff equal report).mp evidence.1
  intro same
  apply evidence.2 i j differs
  rcases paths with ⟨left, right⟩ | ⟨left, right⟩
  · exact (follows i a left).trans (same.trans (follows j b right).symm)
  · exact (follows i b left).trans (same.symm.trans (follows j a right).symm)

theorem forced_agreement_with_mismatches_iff (equal different : Nat → Nat → Prop)
    (compatible : ∀ i j, different i j → ¬ ConnectedTicks equal i j) (a b : Nat) :
    (∀ (R : Type) (report : Nat → R), ComparisonEvidence equal different report → report a = report b) ↔
      ConnectedTicks equal a b := by
  constructor
  · intro forced
    obtain ⟨R, label, identifies⟩ := comparison_component_labels_exact equal
    have model : ComparisonEvidence equal different label :=
      ⟨fun i j edge => (identifies i j).mpr (.edge edge),
        fun i j tested same => compatible i j tested ((identifies i j).mp same)⟩
    exact (identifies a b).mp (forced R label model)
  · exact fun path _ report evidence => (comparison_connectivity_iff equal report).mp evidence.1 a b path

theorem no_mismatch_witness_has_agreeing_model (equal different : Nat → Nat → Prop)
    (compatible : ∀ i j, different i j → ¬ ConnectedTicks equal i j) (a b : Nat)
    (missing : ¬ AcrossKnownMismatch equal different a b) :
    ∃ (R : Type) (report : Nat → R), ComparisonEvidence equal different report ∧ report a = report b := by
  classical
  obtain ⟨R, label, identifies⟩ := comparison_component_labels_exact equal
  let merge (r : R) := if r = label b then label a else r
  let report := fun t => merge (label t)
  have same : report a = report b := by simp [report, merge]
  refine ⟨R, report, ⟨?_, ?_⟩, same⟩
  · intro i j edge
    exact congrArg merge ((identifies i j).mpr (.edge edge))
  · intro i j tested joined
    change merge (label i) = merge (label j) at joined
    by_cases ib : label i = label b
    · by_cases jb : label j = label b
      · exact compatible i j tested ((identifies i j).mp (ib.trans jb.symm))
      · have ja : label j = label a := (by simpa [merge, ib, jb] using joined : label a = label j).symm
        exact missing ⟨i, j, tested, .inr ⟨(identifies i b).mp ib, (identifies j a).mp ja⟩⟩
    · by_cases jb : label j = label b
      · have ia : label i = label a := by simpa [merge, ib, jb] using joined
        exact missing ⟨i, j, tested, .inl ⟨(identifies i a).mp ia, (identifies j b).mp jb⟩⟩
      · exact compatible i j tested ((identifies i j).mp (by simpa [merge, ib, jb] using joined))

theorem forced_mismatch_iff_witness (equal different : Nat → Nat → Prop)
    (compatible : ∀ i j, different i j → ¬ ConnectedTicks equal i j) (a b : Nat) :
    (∀ (R : Type) (report : Nat → R), ComparisonEvidence equal different report → report a ≠ report b) ↔
      AcrossKnownMismatch equal different a b := by
  constructor
  · intro forced
    apply Classical.byContradiction
    intro absent
    obtain ⟨R, report, evidence, agrees⟩ := no_mismatch_witness_has_agreeing_model equal different
      compatible a b absent
    exact forced R report evidence agrees
  · exact fun witness _ report evidence => covered_mismatch_sound equal different report evidence a b witness

theorem inferred_mismatch_makes_defect_positive {R : Type} [DecidableEq R]
    (equal different : Nat → Nat → Prop) (report : Nat → R)
    (evidence : ComparisonEvidence equal different report) (required : List (Nat × Nat))
    (check : Nat × Nat) (member : check ∈ required)
    (witness : AcrossKnownMismatch equal different check.1 check.2) :
    0 < ProbeDefect (fun p : Nat × Nat => decide (report p.1 ≠ report p.2)) required := by
  apply (positive_probe_defect_iff _ _).mpr
  exact ⟨check, member, by simp [covered_mismatch_sound equal different report evidence _ _ witness]⟩

#print axioms comparison_evidence_satisfiable_iff
#print axioms covered_mismatch_sound
#print axioms forced_agreement_with_mismatches_iff
#print axioms no_mismatch_witness_has_agreeing_model
#print axioms forced_mismatch_iff_witness
#print axioms inferred_mismatch_makes_defect_positive

inductive BinaryComparisonWalk (tested : Nat → Nat → Bool → Prop) : Nat → Nat → Bool → Prop where
  | refl (a) : BinaryComparisonWalk tested a a false
  | edge : tested a b parity → BinaryComparisonWalk tested a b parity
  | reverse : BinaryComparisonWalk tested a b parity → BinaryComparisonWalk tested b a parity
  | append : BinaryComparisonWalk tested a b p → BinaryComparisonWalk tested b c q →
      BinaryComparisonWalk tested a c (Bool.xor p q)

def BinaryComparisonModel (tested : Nat → Nat → Bool → Prop) (report : Nat → Bool) : Prop :=
  ∀ a b parity, tested a b parity → Bool.xor (report a) (report b) = parity

theorem binary_model_iff_comparison_evidence (tested : Nat → Nat → Bool → Prop)
    (report : Nat → Bool) : BinaryComparisonModel tested report ↔
      ComparisonEvidence (fun a b => tested a b false) (fun a b => tested a b true) report := by
  have agreement (a b : Bool) : Bool.xor a b = false ↔ a = b := by
    cases a <;> cases b <;> decide
  have mismatch (a b : Bool) : Bool.xor a b = true ↔ a ≠ b := by
    cases a <;> cases b <;> decide
  constructor
  · intro model
    exact ⟨fun a b checked => (agreement _ _).mp (model a b false checked),
      fun a b checked => (mismatch _ _).mp (model a b true checked)⟩
  · intro evidence a b parity checked
    cases parity
    · exact (agreement _ _).mpr (evidence.1 a b checked)
    · exact (mismatch _ _).mpr (evidence.2 a b checked)

theorem binary_walk_sound (tested : Nat → Nat → Bool → Prop) (report : Nat → Bool)
    (model : BinaryComparisonModel tested report) {a b : Nat} {parity : Bool}
    (walk : BinaryComparisonWalk tested a b parity) : Bool.xor (report a) (report b) = parity := by
  induction walk with
  | refl t => cases report t <;> rfl
  | edge checked => exact model _ _ _ checked
  | reverse _ ih => rwa [Bool.xor_comm]
  | @append a b p c q _ _ first second =>
    have telescope (x y z : Bool) : Bool.xor x z = Bool.xor (Bool.xor x y) (Bool.xor y z) := by
      cases x <;> cases y <;> cases z <;> rfl
    rw [telescope (report a) (report b) (report c), first, second]

private theorem binary_walk_exists (tested : Nat → Nat → Bool → Prop) {a b : Nat}
    (connected : ConnectedTicks (fun i j => ∃ p, tested i j p) a b) :
    ∃ parity, BinaryComparisonWalk tested a b parity := by
  induction connected with
  | refl t => exact ⟨false, .refl t⟩
  | edge testedEdge =>
    obtain ⟨p, edge⟩ := testedEdge
    exact ⟨p, .edge edge⟩
  | symm _ ih =>
    obtain ⟨p, walk⟩ := ih
    exact ⟨p, .reverse walk⟩
  | trans _ _ first second =>
    obtain ⟨p, left⟩ := first
    obtain ⟨q, right⟩ := second
    exact ⟨Bool.xor p q, .append left right⟩

theorem binary_walk_parity_unique (tested : Nat → Nat → Bool → Prop)
    (even : ∀ i, ¬ BinaryComparisonWalk tested i i true) {a b : Nat} {p q : Bool}
    (first : BinaryComparisonWalk tested a b p) (second : BinaryComparisonWalk tested a b q) : p = q := by
  have closed := BinaryComparisonWalk.append first (BinaryComparisonWalk.reverse second)
  cases p <;> cases q <;> first | rfl | exact False.elim (even a closed)

theorem binary_comparisons_consistent_iff (tested : Nat → Nat → Bool → Prop) :
    (∃ report, BinaryComparisonModel tested report) ↔
      ∀ i, ¬ BinaryComparisonWalk tested i i true := by
  constructor
  · rintro ⟨report, model⟩ i odd
    have impossible := binary_walk_sound tested report model odd
    cases value : report i <;> simp [value] at impossible
  · intro even
    classical
    let edges := fun i j => ∃ p, tested i j p
    obtain ⟨C, label, identifies⟩ := comparison_component_labels_exact edges
    let origin (c : C) := if h : ∃ i, label i = c then Classical.choose h else 0
    have originPath (i : Nat) : ConnectedTicks edges (origin (label i)) i := by
      have nonempty : ∃ j, label j = label i := ⟨i, rfl⟩
      apply (identifies _ i).mp
      simpa only [origin, dite_eq_left nonempty] using Classical.choose_spec nonempty
    have existsWalk (i : Nat) : ∃ p, BinaryComparisonWalk tested (origin (label i)) i p :=
      binary_walk_exists tested (originPath i)
    let report (i : Nat) := Classical.choose (existsWalk i)
    have reaches (i : Nat) : BinaryComparisonWalk tested (origin (label i)) i (report i) :=
      Classical.choose_spec (existsWalk i)
    refine ⟨report, ?_⟩
    intro a b p edge
    have sameOrigin := congrArg origin ((identifies a b).mpr (.edge ⟨p, edge⟩))
    have walk := BinaryComparisonWalk.append (reaches a) (BinaryComparisonWalk.edge edge)
    rw [sameOrigin] at walk
    have step := binary_walk_parity_unique tested even walk (reaches b)
    rw [← step]
    cases report a <;> cases p <;> rfl

theorem disconnected_binary_pair_can_flip (tested : Nat → Nat → Bool → Prop)
    (report : Nat → Bool) (model : BinaryComparisonModel tested report) (a b : Nat)
    (disconnected : ¬ ConnectedTicks (fun i j => ∃ p, tested i j p) a b) :
    ∃ changed, BinaryComparisonModel tested changed ∧
      Bool.xor (changed a) (changed b) ≠ Bool.xor (report a) (report b) := by
  obtain ⟨flip, unchanged, separates⟩ := disconnected_ticks_can_differ _ a b disconnected
  let changed (i : Nat) := Bool.xor (report i) (flip i)
  refine ⟨changed, ?_, ?_⟩
  · intro i j p edge
    have sameFlip := unchanged i j ⟨p, edge⟩
    have stable (x y f : Bool) : Bool.xor (Bool.xor x f) (Bool.xor y f) = Bool.xor x y := by
      cases x <;> cases y <;> cases f <;> rfl
    change Bool.xor (Bool.xor (report i) (flip i)) (Bool.xor (report j) (flip j)) = p
    rw [sameFlip, stable, model i j p edge]
  · have changedParity (x y f g : Bool) (different : f ≠ g) :
        Bool.xor (Bool.xor x f) (Bool.xor y g) ≠ Bool.xor x y := by
      cases x <;> cases y <;> cases f <;> cases g <;> simp_all
    exact changedParity (report a) (report b) (flip a) (flip b) separates

theorem binary_comparison_forced_iff (tested : Nat → Nat → Bool → Prop)
    (consistent : ∃ report, BinaryComparisonModel tested report) (a b : Nat) (parity : Bool) :
    (∀ report, BinaryComparisonModel tested report → Bool.xor (report a) (report b) = parity) ↔
      BinaryComparisonWalk tested a b parity := by
  classical
  constructor
  · intro forced
    obtain ⟨report, model⟩ := consistent
    by_cases connected : ConnectedTicks (fun i j => ∃ p, tested i j p) a b
    · obtain ⟨observed, walk⟩ := binary_walk_exists tested connected
      have same := (binary_walk_sound tested report model walk).symm.trans (forced report model)
      exact same ▸ walk
    · obtain ⟨changed, valid, differs⟩ := disconnected_binary_pair_can_flip tested report model a b connected
      exact False.elim (differs ((forced changed valid).trans (forced report model).symm))
  · exact fun walk report model => binary_walk_sound tested report model walk

theorem two_binary_mismatches_force_agreement (a b c : Bool) (first : a ≠ b) (second : b ≠ c) :
    a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

#print axioms binary_walk_sound
#print axioms binary_model_iff_comparison_evidence
#print axioms binary_walk_parity_unique
#print axioms binary_comparisons_consistent_iff
#print axioms disconnected_binary_pair_can_flip
#print axioms binary_comparison_forced_iff
#print axioms two_binary_mismatches_force_agreement

def ComparisonComponents (equal : Nat → Nat → Prop) : Setoid Nat :=
  ⟨ConnectedTicks equal, ⟨ConnectedTicks.refl, ConnectedTicks.symm, ConnectedTicks.trans⟩⟩

def ComponentMismatch (equal different : Nat → Nat → Prop)
    (left right : Quotient (ComparisonComponents equal)) : Prop :=
  ∃ i j, different i j ∧ Quotient.mk (ComparisonComponents equal) i = left ∧
    Quotient.mk (ComparisonComponents equal) j = right

theorem finite_comparison_model_iff_coloring (equal different : Nat → Nat → Prop) (colors : Nat) :
    (∃ report : Nat → Fin colors, ComparisonEvidence equal different report) ↔
      ∃ color : Quotient (ComparisonComponents equal) → Fin colors,
        ∀ left right, ComponentMismatch equal different left right → color left ≠ color right := by
  constructor
  · rintro ⟨report, agrees, differs⟩
    let color : Quotient (ComparisonComponents equal) → Fin colors :=
      Quotient.lift report ((comparison_connectivity_iff equal report).mp agrees)
    refine ⟨color, ?_⟩
    rintro _ _ ⟨i, j, tested, rfl, rfl⟩
    exact differs i j tested
  · rintro ⟨color, proper⟩
    let report := fun i => color (Quotient.mk (ComparisonComponents equal) i)
    refine ⟨report, ?_, ?_⟩
    · intro i j same
      exact congrArg color (@Quotient.sound Nat (ComparisonComponents equal) i j (.edge same))
    · intro i j tested
      exact proper _ _ ⟨i, j, tested, rfl, rfl⟩

theorem finite_agreement_forcing_iff (equal different : Nat → Nat → Prop)
    (colors a b : Nat) :
    (∀ report : Nat → Fin colors, ComparisonEvidence equal different report → report a = report b) ↔
      ¬ ∃ report : Nat → Fin colors,
        ComparisonEvidence equal (fun i j => different i j ∨ i = a ∧ j = b) report := by
  constructor
  · rintro forced ⟨report, agrees, differs⟩
    exact differs a b (.inr ⟨rfl, rfl⟩) (forced report ⟨agrees, fun i j h => differs i j (.inl h)⟩)
  · intro impossible report evidence
    by_cases same : report a = report b
    · exact same
    · exfalso
      apply impossible
      refine ⟨report, evidence.1, ?_⟩
      rintro i j (prior | ⟨rfl, rfl⟩)
      · exact evidence.2 i j prior
      · exact same

theorem finite_mismatch_forcing_iff (equal different : Nat → Nat → Prop)
    (colors a b : Nat) :
    (∀ report : Nat → Fin colors, ComparisonEvidence equal different report → report a ≠ report b) ↔
      ¬ ∃ report : Nat → Fin colors,
        ComparisonEvidence (fun i j => equal i j ∨ i = a ∧ j = b) different report := by
  constructor
  · rintro forced ⟨report, agrees, differs⟩
    exact forced report ⟨fun i j h => agrees i j (.inl h), differs⟩ (agrees a b (.inr ⟨rfl, rfl⟩))
  · intro impossible report evidence sameAtQuery
    apply impossible
    refine ⟨report, ?_, evidence.2⟩
    rintro i j (prior | ⟨rfl, rfl⟩)
    · exact evidence.1 i j prior
    · exact sameAtQuery

theorem three_colors_force_diamond_agreement :
    ∀ a b x y : Fin 3, a ≠ b → x ≠ a → x ≠ b → y ≠ a → y ≠ b → x = y := by
  decide

theorem four_colors_allow_diamond_mismatch :
    ∃ a b x y : Fin 4, a ≠ b ∧ x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧ x ≠ y := by
  exact ⟨0, 1, 2, 3, by decide⟩

#print axioms finite_comparison_model_iff_coloring
#print axioms finite_agreement_forcing_iff
#print axioms finite_mismatch_forcing_iff
#print axioms three_colors_force_diamond_agreement
#print axioms four_colors_allow_diamond_mismatch

inductive ProbeWaivers {P : Type} : List P → List P → Nat → Prop where
  | empty : ProbeWaivers [] [] 0
  | keep (p : P) : ProbeWaivers original retained count →
      ProbeWaivers (p :: original) (p :: retained) count
  | waive (p : P) : ProbeWaivers original retained count →
      ProbeWaivers (p :: original) retained (count + 1)

theorem retained_agreement_bounds_defect {P : Type} (bad : P → Bool)
    {original retained : List P} {count : Nat} (plan : ProbeWaivers original retained count)
    (agrees : ∀ p ∈ retained, bad p = false) : ProbeDefect bad original ≤ count := by
  induction plan with
  | empty => exact Nat.le_refl _
  | keep p _ ih =>
    have tail := ih (fun q member => agrees q (List.mem_cons_of_mem p member))
    simpa [ProbeDefect, agrees p List.mem_cons_self] using tail
  | waive p _ ih =>
    have tail := ih agrees
    cases mismatch : bad p <;> simp [ProbeDefect, mismatch] <;> omega

theorem waive_exactly_mismatching_probes {P : Type} (bad : P → Bool) (required : List P) :
    ∃ retained, ProbeWaivers required retained (ProbeDefect bad required) ∧
      ∀ p ∈ retained, bad p = false := by
  induction required with
  | nil => exact ⟨[], .empty, by simp⟩
  | cons p rest ih =>
    obtain ⟨retained, plan, agrees⟩ := ih
    cases mismatch : bad p with
    | false =>
      refine ⟨p :: retained, by simpa [ProbeDefect, mismatch] using ProbeWaivers.keep p plan, ?_⟩
      intro q member
      rcases List.mem_cons.mp member with same | later
      · simpa [same] using mismatch
      · exact agrees q later
    | true =>
      exact ⟨retained, by simpa [ProbeDefect, mismatch, Nat.add_comm] using ProbeWaivers.waive p plan, agrees⟩

def EndpointMismatchCount {R : Type} [DecidableEq R] (report : Nat → R)
    (required : List (Nat × Nat)) : Nat :=
  ProbeDefect (fun p => decide (report p.1 ≠ report p.2)) required

theorem finite_joint_defect_budget_iff (equal different : Nat → Nat → Prop)
    (colors budget : Nat) (required : List (Nat × Nat)) :
    (∃ report : Nat → Fin colors, ComparisonEvidence equal different report ∧
      EndpointMismatchCount report required ≤ budget) ↔
      ∃ retained n, ProbeWaivers required retained n ∧ n ≤ budget ∧
        ∃ report : Nat → Fin colors,
          ComparisonEvidence (fun i j => equal i j ∨ (i, j) ∈ retained) different report := by
  constructor
  · rintro ⟨report, evidence, limit⟩
    obtain ⟨retained, plan, agrees⟩ := waive_exactly_mismatching_probes
      (fun p => decide (report p.1 ≠ report p.2)) required
    refine ⟨retained, _, plan, limit, report, ?_, evidence.2⟩
    intro i j checked
    rcases checked with known | member
    · exact evidence.1 i j known
    · simpa using agrees (i, j) member
  · rintro ⟨retained, n, plan, limit, report, evidence⟩
    refine ⟨report, ⟨fun i j h => evidence.1 i j (.inl h), evidence.2⟩,
      Nat.le_trans (retained_agreement_bounds_defect _ plan ?_) limit⟩
    rintro ⟨i, j⟩ member
    simp [evidence.1 i j (.inr member)]

theorem finite_joint_zero_iff (equal different : Nat → Nat → Prop)
    (colors : Nat) (required : List (Nat × Nat)) :
    (∃ report : Nat → Fin colors, ComparisonEvidence equal different report ∧
      EndpointMismatchCount report required = 0) ↔
      ∃ report : Nat → Fin colors,
        ComparisonEvidence (fun i j => equal i j ∨ (i, j) ∈ required) different report := by
  constructor
  · rintro ⟨report, evidence, zero⟩
    refine ⟨report, ?_, evidence.2⟩
    intro i j checked
    rcases checked with known | member
    · exact evidence.1 i j known
    · have same := (zero_probe_defect_iff _ required).mp zero (i, j) member
      simpa using same
  · rintro ⟨report, evidence⟩
    refine ⟨report, ⟨fun i j h => evidence.1 i j (.inl h), evidence.2⟩, ?_⟩
    apply (zero_probe_defect_iff _ required).mpr
    rintro ⟨i, j⟩ member
    simp [evidence.1 i j (.inr member)]

theorem pairwise_zero_can_force_joint_defect :
    let required := [(0, 1), (1, 2)]
    (∀ pair ∈ required, ∃ r : Nat → Bool, r 0 ≠ r 2 ∧ r pair.1 = r pair.2) ∧
      (∀ r : Nat → Bool, r 0 ≠ r 2 → EndpointMismatchCount r required = 1) := by
  dsimp
  constructor
  · intro pair member
    simp at member
    rcases member with rfl | rfl
    · exact ⟨fun t => decide (t = 2), by decide, by decide⟩
    · exact ⟨fun t => decide (t ≠ 0), by decide, by decide⟩
  · intro r differs
    unfold EndpointMismatchCount
    cases a : r 0 <;> cases b : r 1 <;> cases c : r 2 <;> simp_all [ProbeDefect]

#print axioms retained_agreement_bounds_defect
#print axioms waive_exactly_mismatching_probes
#print axioms finite_joint_defect_budget_iff
#print axioms finite_joint_zero_iff
#print axioms pairwise_zero_can_force_joint_defect

end LatencyEndpoints
