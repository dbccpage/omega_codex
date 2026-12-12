/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/WolandNewestRecheck.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Newest Woland replay pair

Pinned source: Anomalon `063b897e8bd41368c808b0ea7af3033c87079144`,
`omega_engine_woland/use_cases/teamwork/verdict.py`, _replayed_action and recheck_pairs.
Replay itself is supplied by nextAction. This model gives it the historical
observation prefix and the already admitted continuation markers effective there.
-/

namespace WitnessedDifference.WolandNewestRecheck

structure Observation where
  actionId : Nat
  hasCheck : Bool
  blocked : Bool

structure Continuation where
  afterObservations : Nat
  acceptance : Nat

structure Action where
  actionId : Nat
  isRecheck : Bool
  acceptance : Nat

structure ReplayRow where
  index : Nat
  observation : Observation
  action : Option Action

def visibleAt (index : Nat) : List Continuation → List Continuation
  | [] => []
  | point :: rest =>
    if point.afterObservations ≤ index then point :: visibleAt index rest
    else visibleAt index rest

def replayAt (nextAction : List Observation → List Continuation → Option Action)
    (observations : List Observation) (points : List Continuation)
    (index : Nat) (item : Observation) : ReplayRow :=
  ⟨index, item,
    if item.hasCheck || item.blocked then
      nextAction (observations.take index) (visibleAt index points)
    else none⟩

def eligible (row : ReplayRow) : Bool :=
  match row.action with
  | none => false
  | some action =>
    (row.observation.hasCheck || row.observation.blocked) &&
      action.isRecheck && Nat.beq action.actionId row.observation.actionId

def firstEligible : List ReplayRow → Option ReplayRow
  | [] => none
  | row :: rest =>
    match eligible row with
    | true => some row
    | false => firstEligible rest

def chronologicalRows (nextAction : List Observation → List Continuation → Option Action)
    (observations : List Observation) (points : List Continuation) : List ReplayRow :=
  observations.zipIdx.map (fun (item, index) =>
    replayAt nextAction observations points index item)

/-- Observations are chronological; the scan examines their indices in reverse. -/
def select (nextAction : List Observation → List Continuation → Option Action)
    (observations : List Observation) (points : List Continuation) : Option ReplayRow :=
  firstEligible (chronologicalRows nextAction observations points).reverse

theorem first_eligible_exact (rows : List ReplayRow) (chosen : ReplayRow) :
    firstEligible rows = some chosen ↔
      ∃ newer older, rows = newer ++ chosen :: older ∧
        eligible chosen = true ∧ ∀ row ∈ newer, eligible row = false := by
  constructor
  · induction rows with
    | nil => intro h; cases h
    | cons row rest ih =>
      intro h
      cases hit : eligible row with
      | true =>
        rw [firstEligible, hit] at h
        have same : row = chosen := Option.some.inj h
        subst row
        exact ⟨[], rest, rfl, hit, fun _ mem => by cases mem⟩
      | false =>
        rw [firstEligible, hit] at h
        obtain ⟨newer, older, split, valid, misses⟩ := ih h
        refine ⟨row :: newer, older, congrArg (List.cons row) split, valid, ?_⟩
        intro candidate mem
        cases mem with
        | head => exact hit
        | tail _ mem => exact misses candidate mem
  · rintro ⟨newer, older, rfl, hit, misses⟩
    induction newer with
    | nil => rw [List.nil_append, firstEligible, hit]
    | cons row rest ih =>
      have miss := misses row (List.Mem.head rest)
      rw [List.cons_append, firstEligible, miss]
      exact ih (fun candidate mem => misses candidate (List.Mem.tail row mem))

theorem none_iff_no_eligible (rows : List ReplayRow) :
    firstEligible rows = none ↔ ∀ row ∈ rows, eligible row = false := by
  constructor
  · induction rows with
    | nil => intro _ _ mem; cases mem
    | cons row rest ih =>
      intro h candidate mem
      cases hit : eligible row with
      | true =>
        rw [firstEligible, hit] at h
        cases h
      | false =>
        rw [firstEligible, hit] at h
        cases mem with
        | head => exact hit
        | tail _ mem => exact ih h candidate mem
  · intro misses
    cases hit : firstEligible rows with
    | none => rfl
    | some chosen =>
      obtain ⟨newer, older, split, valid, _⟩ := (first_eligible_exact rows chosen).mp hit
      have mem : chosen ∈ rows := split ▸ List.mem_append_right newer (List.Mem.head older)
      have wrong := (misses chosen mem).symm.trans valid
      cases wrong

/-- In chronological order every row after the selected row must be ineligible. -/
theorem select_newest_iff (nextAction : List Observation → List Continuation → Option Action)
    (observations : List Observation) (points : List Continuation) (chosen : ReplayRow) :
    select nextAction observations points = some chosen ↔
      ∃ older newer, chronologicalRows nextAction observations points = older ++ chosen :: newer ∧
        eligible chosen = true ∧ ∀ row ∈ newer, eligible row = false := by
  constructor
  · intro h
    obtain ⟨newer, older, split, valid, misses⟩ := (first_eligible_exact _ chosen).mp h
    refine ⟨older.reverse, newer.reverse, ?_, valid, ?_⟩
    · simpa only [List.reverse_reverse, List.reverse_append, List.reverse_cons,
        List.append_assoc, List.singleton_append] using congrArg List.reverse split
    · intro row mem
      exact misses row (List.mem_reverse.mp mem)
  · rintro ⟨older, newer, split, valid, misses⟩
    apply (first_eligible_exact _ chosen).mpr
    refine ⟨newer.reverse, older.reverse, ?_, valid, ?_⟩
    · simpa only [List.reverse_append, List.reverse_cons, List.append_assoc,
        List.singleton_append] using congrArg List.reverse split
    · intro row mem
      exact misses row (List.mem_reverse.mp mem)

theorem future_continuation_invisible (index : Nat) (points : List Continuation)
    (future : Continuation) (later : index < future.afterObservations) :
    visibleAt index (points ++ [future]) = visibleAt index points := by
  induction points with
  | nil => simp only [List.nil_append, visibleAt, if_neg (Nat.not_le_of_gt later)]
  | cons point rest ih =>
    simp only [List.cons_append, visibleAt, ih]

theorem boundary_continuation_visible (index : Nat) (point : Continuation)
    (boundary : point.afterObservations = index) :
    visibleAt index [point] = [point] := by
  simp only [visibleAt, boundary, Nat.le_refl, if_true]

theorem replay_unchanged_by_future_continuation
    (nextAction : List Observation → List Continuation → Option Action)
    (observations : List Observation) (points : List Continuation) (index : Nat)
    (item : Observation) (future : Continuation) (later : index < future.afterObservations) :
    replayAt nextAction observations (points ++ [future]) index item =
      replayAt nextAction observations points index item := by
  simp only [replayAt, future_continuation_invisible index points future later]

theorem blocked_matching_recheck_eligible (index acceptance actionId : Nat) :
    eligible ⟨index, ⟨actionId, false, true⟩, some ⟨actionId, true, acceptance⟩⟩ = true := by
  change Nat.beq actionId actionId = true
  exact Nat.beq_refl actionId

end WitnessedDifference.WolandNewestRecheck
