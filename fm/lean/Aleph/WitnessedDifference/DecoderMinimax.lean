import WitnessedDifference.ComponentReports
import WitnessedDifference.FiberMinimaxAcceptor

/-!
# Decoder minimax on a finite history set: half the maximal fibre width

Sources (read-only, pinned).
* CW (github.com/dbccpage/cognitive_warfare_actors_institutions_and_the_limits_of_superintelligence)
  at `15df75f8c153e30a7f5902447fef7e310ed10b2d`:
  `papers/001_contextual_prediction_and_self_certification/lean4/EmbeddedQuantitative.lean`
  (`midpoint_error`, `fiber_pair_lower_bound`, `midpoint_decoder_attains`,
  `attained_fiber_minimax`; there the radius and an attaining pair are supplied),
  `papers/001_contextual_prediction_and_self_certification/code/finite_limits.py`
  (`fiber_certificate`, `verify_fibers`: per-label low, high and midpoint, diameter the
  largest same-label gap, radius half of it) and
  `papers/001_contextual_prediction_and_self_certification/code/tests/test_finite_limits.py`
  (`test_scalar_minimax_and_explicit_decoder`: labels `same, same`, values `112, 143`,
  radius `31/2`, midpoint `255/2`; labels `old, new`, radius `0`).
* Omega: `WitnessedDifference.FiberMinimaxAcceptor` (`pair_floor`, `ReportOnly`,
  `attained_fiber_minimax`), which carries the per-fibre attainment given a supplied
  attaining pair and supplied bounds. This module computes the bounds from the history set
  and the minimum over all decoders. It imports that module and reuses `ReportOnly`; the
  scale-2 `pair_floor` is generalised to every Int scale (`scaled_pair_floor`), derived as
  `pair_floor` is, by applying `ComponentReports.fiber_diameter_le` to `absMetric` at
  `k * f x`, `k * f y`; `pair_floor_of_scaled` recovers `pair_floor` at `k = 2`.
* The list extrema `lowOf`, `highOf` (with `lowOf_le`, `le_highOf`, `lowOf_mem`,
  `highOf_mem`) carry in substance what `FiberMinimaxAcceptor.foldObs_contains`,
  `foldObs_lo_attained` and `foldObs_hi_attained` carry for `foldl addObs`; they are kept
  separate because `addObs` needs a seed pair, and seeding at the first fibre value would
  add a case split at every use without removing a lemma.
This module is a Lean 4.33 core-only reconstruction from the statements, not a copy.

Layer: structural obstruction (no evaluator that reads only the report can beat half the
widest fibre on the listed states) with its attainment (the midpoint decoder). It is not an
operational specification and not a performed witnessing, and it makes no claim about any
real decoder, observer or system.

Minimum, with its task, comparison class and cost measure.
* TASK: predict an `Int` target `f x` for every state `x` of a finite history set `hs`
  (a list), reading only the report `p x`.
* COMPARISON CLASS: every evaluator `ev : X -> Int` that is report-only on `hs`
  (`ReportOnlyOn`: equal reports of listed states give equal values), read at a scale `k`
  (the value `z` stands for `z / k`). Every decoder `D : A -> Int` composed with `p` is in
  the class (`decoder_floor`), and so is every `ReportOnly` evaluator of
  `FiberMinimaxAcceptor` (`reportOnlyOn_of_reportOnly`). As the listed states and reports
  are finitely many, every rational-valued decoder is one of these at a common denominator
  `k`. The reading `z / k` and this coverage are at `k > 0`, where the content of the
  lower bound lies; for `k <= 0` the bound `k * maxWidth <= 2 * worst k` holds trivially and says nothing.
* COST MEASURE: the worst scaled absolute error over the listed states,
  `worst k f ev hs = max over x in hs of |k * f x - ev x|` (`0` on the empty list); the
  error in target units is `worst / k`.
* Lower bound: `scaled_floor`, `k * maxWidth <= 2 * worst k` for every scale and every
  evaluator of the class, where `maxWidth` is the largest `hi - lo` over the fibres met by
  `hs`, with `lo`, `hi` the least and greatest listed target in the fibre (computed, not
  supplied). In target units: error at least `maxWidth / 2`.
* Attainment: `midpoint_worst`, the midpoint decoder `lo + hi` at scale 2 has
  `worst 2 = maxWidth`, i.e. error exactly `maxWidth / 2`.
* Together: `decoder_minimax`, and the threshold form `minimax_threshold_iff` (a scale-2
  decoder with error at most `b` on every listed state exists iff `maxWidth <= b`, for a
  non-empty `hs`). `maxWidth` is also the largest same-report gap `|f x - f y|`
  (`pair_le_maxWidth`, `maxWidth_witness`), the legacy "diameter".

Choice of statement for "half the width": the doubled form over `Int`, `2 * error` against
the width, as in `FiberMinimaxAcceptor`; no rational field is used. The targets are `Int`
(rational targets with cleared denominators); the decoder values are `Int` at scale `k`.
This covers rational data only; no real-valued claim is made.

Admissions, by name.
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* Chosen carriers: targets and decoder values in `Int`, the history set a finite `List X`.
* `DecidableEq` on the report type `A` (to compute the fibre of a report in `hs`).
* Report-only evaluator read as agreement on equal reports of listed states (`ReportOnlyOn`).
* Int scaling of rational data (scale `k`; the midpoint carried at scale 2 as `lo + hi`).

Differences from the legacy. The legacy `attained_fiber_minimax` is over `Real` with
Mathlib, takes the radius, the fibre bounds and an attaining pair as hypotheses, and states
existence of a decoder within the radius and the radius as a lower bound for every
decoder; here `lo`, `hi`, the width and the attaining pair are computed from the finite
history set, the lower bound is over report-only evaluators at every Int scale, and the
radius is the doubled width over `Int`. The legacy `fiber_certificate` refuses an empty
history; here the empty list gives width `0` (`maxWidth_nil`), and the threshold form needs `hs` non-empty
(`threshold_needs_nonempty`). The Python certificate checker, its `witness` field and its
refusals are not carried; the witness pair is `maxWidth_witness`. The legacy radius and
midpoint for `112, 143` (31/2, 255/2) are carried at scale 2 as `31` and `255`
(`legacy_same_fixture`, `legacy_distinct_fixture`). Not carried: randomized decoders,
other cost measures (average error), infinite history sets, real-valued targets.

Negative fixtures. `reportOnly_needed` (an evaluator that reads the state beats the floor:
worst `0` against width `31`). `history_set_needed` (the midpoint of the listed states is
not within the radius at an unlisted state of the same fibre). `threshold_needs_nonempty`
(on the empty history set every bound, also `-1`, is met). `off_midpoint_worse` (another
decoder on the legacy fixture has worst `62`, so attainment is a property of the midpoint).
-/

namespace WitnessedDifference.DecoderMinimax

open WitnessedDifference.ComponentReports (qabs absMetric fiber_diameter_le)
open WitnessedDifference.FiberMinimaxAcceptor (ReportOnly)

universe u v

/-! ## 1. List extrema on `Int` -/

/-- Largest entry, `0` on the empty list. -/
def listMax : List Int → Int
  | [] => 0
  | a :: t => max a (listMax t)

theorem le_listMax : ∀ (l : List Int) (a : Int), a ∈ l → a ≤ listMax l
  | [], _, h => nomatch h
  | b :: t, a, h => by
    unfold listMax
    rcases List.mem_cons.mp h with rfl | h'
    · exact Int.le_max_left _ _
    · exact Int.le_trans (le_listMax t a h') (Int.le_max_right _ _)

theorem listMax_nonneg : ∀ l : List Int, 0 ≤ listMax l
  | [] => Int.le_refl 0
  | b :: t => Int.le_trans (listMax_nonneg t) (Int.le_max_right b _)

theorem listMax_le (l : List Int) (b : Int) (h0 : 0 ≤ b) (h : ∀ a, a ∈ l → a ≤ b) :
    listMax l ≤ b := by
  induction l with
  | nil => exact h0
  | cons c t ih =>
    unfold listMax
    exact Int.max_le.mpr ⟨h c (List.mem_cons_self ..),
      ih (fun a ha => h a (List.mem_cons_of_mem _ ha))⟩

/-- The largest entry is `0` or an entry. -/
theorem listMax_cases : ∀ l : List Int, listMax l = 0 ∨ listMax l ∈ l
  | [] => Or.inl rfl
  | b :: t => by
    unfold listMax
    if hb : listMax t ≤ b then
      rw [Int.max_eq_left hb]
      exact Or.inr (List.mem_cons_self ..)
    else
      rw [Int.max_eq_right (Int.le_of_lt (Int.lt_of_not_ge hb))]
      rcases listMax_cases t with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)

/-- Least entry, `0` on the empty list. -/
def lowOf : List Int → Int
  | [] => 0
  | [a] => a
  | a :: b :: t => min a (lowOf (b :: t))

/-- Greatest entry, `0` on the empty list. -/
def highOf : List Int → Int
  | [] => 0
  | [a] => a
  | a :: b :: t => max a (highOf (b :: t))

theorem lowOf_le : ∀ (l : List Int) (v : Int), v ∈ l → lowOf l ≤ v
  | [], _, h => nomatch h
  | [a], v, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact Int.le_refl _
    · exact nomatch h'
  | a :: b :: t, v, h => by
    unfold lowOf
    rcases List.mem_cons.mp h with rfl | h'
    · exact Int.min_le_left _ _
    · exact Int.le_trans (Int.min_le_right _ _) (lowOf_le (b :: t) v h')

theorem le_highOf : ∀ (l : List Int) (v : Int), v ∈ l → v ≤ highOf l
  | [], _, h => nomatch h
  | [a], v, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact Int.le_refl _
    · exact nomatch h'
  | a :: b :: t, v, h => by
    unfold highOf
    rcases List.mem_cons.mp h with rfl | h'
    · exact Int.le_max_left _ _
    · exact Int.le_trans (le_highOf (b :: t) v h') (Int.le_max_right _ _)

theorem lowOf_mem : ∀ l : List Int, l ≠ [] → lowOf l ∈ l
  | [], h => absurd rfl h
  | [a], _ => List.mem_cons_self ..
  | a :: b :: t, _ => by
    unfold lowOf
    if hab : a ≤ lowOf (b :: t) then
      rw [Int.min_eq_left hab]
      exact List.mem_cons_self ..
    else
      rw [Int.min_eq_right (Int.le_of_lt (Int.lt_of_not_ge hab))]
      exact List.mem_cons_of_mem _ (lowOf_mem (b :: t) (fun h => nomatch h))

theorem highOf_mem : ∀ l : List Int, l ≠ [] → highOf l ∈ l
  | [], h => absurd rfl h
  | [a], _ => List.mem_cons_self ..
  | a :: b :: t, _ => by
    unfold highOf
    if hab : highOf (b :: t) ≤ a then
      rw [Int.max_eq_left hab]
      exact List.mem_cons_self ..
    else
      rw [Int.max_eq_right (Int.le_of_lt (Int.lt_of_not_ge hab))]
      exact List.mem_cons_of_mem _ (highOf_mem (b :: t) (fun h => nomatch h))

/-! ## 2. Fibres of a finite history set, width, midpoint decoder, cost -/

section Defs

variable {X : Type u} {A : Type v} [DecidableEq A]

/-- The listed targets whose report is `a`. -/
def fibVals (p : X → A) (f : X → Int) (hs : List X) (a : A) : List Int :=
  (hs.filter (fun x => decide (p x = a))).map f

/-- Least listed target in the fibre of `a`. -/
def lo (p : X → A) (f : X → Int) (hs : List X) (a : A) : Int := lowOf (fibVals p f hs a)

/-- Greatest listed target in the fibre of `a`. -/
def hi (p : X → A) (f : X → Int) (hs : List X) (a : A) : Int := highOf (fibVals p f hs a)

/-- Width `hi - lo` of the fibre of `a` in the history set. -/
def fibreWidth (p : X → A) (f : X → Int) (hs : List X) (a : A) : Int :=
  hi p f hs a - lo p f hs a

/-- Largest fibre width over the fibres met by the history set. -/
def maxWidth (p : X → A) (f : X → Int) (hs : List X) : Int :=
  listMax (hs.map (fun x => fibreWidth p f hs (p x)))

/-- The empty history set gives width `0`. -/
theorem maxWidth_nil (p : X → A) (f : X → Int) : maxWidth p f ([] : List X) = 0 := rfl

/-- The midpoint decoder at scale 2: the value `lo + hi` stands for `(lo + hi) / 2`. -/
def mid (p : X → A) (f : X → Int) (hs : List X) (a : A) : Int :=
  lo p f hs a + hi p f hs a

end Defs

section Cost

variable {X : Type u} {A : Type v}

/-- Cost measure: worst absolute error at scale `k` over the listed states. -/
def worst (k : Int) (f ev : X → Int) (hs : List X) : Int :=
  listMax (hs.map (fun x => qabs (k * f x - ev x)))

/-- Report-only on the history set: equal reports of listed states give equal values. -/
def ReportOnlyOn (p : X → A) (hs : List X) (ev : X → Int) : Prop :=
  ∀ x y, x ∈ hs → y ∈ hs → p x = p y → ev x = ev y

theorem reportOnlyOn_of_reportOnly (p : X → A) (hs : List X) (ev : X → Int)
    (h : ReportOnly p ev) : ReportOnlyOn p hs ev :=
  fun x y _ _ hxy => h x y hxy

theorem decoder_reportOnlyOn (p : X → A) (hs : List X) (D : A → Int) :
    ReportOnlyOn p hs (fun x => D (p x)) :=
  fun _ _ _ _ hxy => congrArg D hxy

theorem error_le_worst (k : Int) (f ev : X → Int) (hs : List X) (x : X) (hx : x ∈ hs) :
    qabs (k * f x - ev x) ≤ worst k f ev hs :=
  le_listMax _ _ (List.mem_map.mpr ⟨x, hx, rfl⟩)

theorem worst_le (k : Int) (f ev : X → Int) (hs : List X) (b : Int) (h0 : 0 ≤ b)
    (h : ∀ x, x ∈ hs → qabs (k * f x - ev x) ≤ b) : worst k f ev hs ≤ b := by
  apply listMax_le _ _ h0
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  exact h x hx

theorem worst_nonneg (k : Int) (f ev : X → Int) (hs : List X) : 0 ≤ worst k f ev hs :=
  listMax_nonneg _

end Cost

/-! ## 3. Fibre facts -/

section Fibre

variable {X : Type u} {A : Type v} [DecidableEq A]

theorem mem_fibVals (p : X → A) (f : X → Int) (hs : List X) (x : X) (hx : x ∈ hs) :
    f x ∈ fibVals p f hs (p x) := by
  unfold fibVals
  exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, decide_eq_true rfl⟩, rfl⟩

theorem of_mem_fibVals (p : X → A) (f : X → Int) (hs : List X) (a : A) (v : Int)
    (hv : v ∈ fibVals p f hs a) : ∃ y, y ∈ hs ∧ p y = a ∧ f y = v := by
  unfold fibVals at hv
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
  have hy' := List.mem_filter.mp hy
  exact ⟨y, hy'.1, of_decide_eq_true hy'.2, rfl⟩

/-- Every listed target lies between `lo` and `hi` of its fibre. -/
theorem lo_le_hi_bounds (p : X → A) (f : X → Int) (hs : List X) (x : X) (hx : x ∈ hs) :
    lo p f hs (p x) ≤ f x ∧ f x ≤ hi p f hs (p x) :=
  ⟨lowOf_le _ _ (mem_fibVals p f hs x hx), le_highOf _ _ (mem_fibVals p f hs x hx)⟩

/-- The fibre bounds of a listed report are attained at listed states of that fibre. -/
theorem bounds_attained (p : X → A) (f : X → Int) (hs : List X) (x : X) (hx : x ∈ hs) :
    ∃ y0 y1, y0 ∈ hs ∧ y1 ∈ hs ∧ p y0 = p x ∧ p y1 = p x ∧
      f y0 = lo p f hs (p x) ∧ f y1 = hi p f hs (p x) := by
  have hne : fibVals p f hs (p x) ≠ [] := by
    intro h
    have := mem_fibVals p f hs x hx
    rw [h] at this
    exact nomatch this
  obtain ⟨y0, h0, hp0, hf0⟩ := of_mem_fibVals p f hs _ _ (lowOf_mem _ hne)
  obtain ⟨y1, h1, hp1, hf1⟩ := of_mem_fibVals p f hs _ _ (highOf_mem _ hne)
  exact ⟨y0, y1, h0, h1, hp0, hp1, hf0, hf1⟩

/-- Every same-report gap of listed states is at most the maximal width. -/
theorem pair_le_maxWidth (p : X → A) (f : X → Int) (hs : List X) (x y : X)
    (hx : x ∈ hs) (hy : y ∈ hs) (hxy : p x = p y) :
    qabs (f x - f y) ≤ maxWidth p f hs := by
  have bx := lo_le_hi_bounds p f hs x hx
  have by' := lo_le_hi_bounds p f hs y hy
  rw [← hxy] at by'
  have hw : fibreWidth p f hs (p x) ≤ maxWidth p f hs :=
    le_listMax _ _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
  unfold fibreWidth at hw
  unfold qabs
  split <;> omega

/-- On a non-empty history set the maximal width is the gap of a listed same-report pair. -/
theorem maxWidth_witness (p : X → A) (f : X → Int) (hs : List X) (hne : hs ≠ []) :
    ∃ x y, x ∈ hs ∧ y ∈ hs ∧ p x = p y ∧ f y - f x = maxWidth p f hs := by
  rcases listMax_cases (hs.map (fun x => fibreWidth p f hs (p x))) with h | h
  · match hs, hne with
    | z :: t, _ =>
      exact ⟨z, z, List.mem_cons_self .., List.mem_cons_self .., rfl, by
        unfold maxWidth; rw [h]; omega⟩
  · obtain ⟨x, hx, hw⟩ := List.mem_map.mp h
    obtain ⟨y0, y1, h0, h1, hp0, hp1, hf0, hf1⟩ := bounds_attained p f hs x hx
    refine ⟨y0, y1, h0, h1, hp0.trans hp1.symm, ?_⟩
    unfold maxWidth
    rw [← hw, hf0, hf1]
    rfl

end Fibre

/-! ## 4. Lower bound for every report-only evaluator at every scale -/

theorem le_qabs (z : Int) : z ≤ qabs z := by unfold qabs; split <;> omega

theorem neg_le_qabs (z : Int) : -z ≤ qabs z := by unfold qabs; split <;> omega

/-- `k |a| ≤ |k a|` for every Int `k`. -/
theorem mul_qabs_le (k a : Int) : k * qabs a ≤ qabs (k * a) := by
  have h1 := le_qabs (k * a)
  have h2 := neg_le_qabs (k * a)
  have hn : k * (-a) = -(k * a) := Int.mul_neg k a
  unfold qabs
  split
  · omega
  · omega

/-- Scaled pair floor: at two states on which `ev` agrees, `k |f x - f y|` is at most twice
the larger scaled error. Derived by applying `fiber_diameter_le` to `absMetric` at
`k * f x` and `k * f y` with centre `ev x`. -/
theorem scaled_pair_floor {Y : Type u} (k : Int) (f ev : Y → Int) (x y : Y)
    (hev : ev x = ev y) :
    k * qabs (f x - f y) ≤ 2 * max (qabs (k * f x - ev x)) (qabs (k * f y - ev y)) := by
  have hu : absMetric.d (k * f x) (ev x) ≤
      max (qabs (k * f x - ev x)) (qabs (k * f y - ev y)) := Int.le_max_left _ _
  have hv : absMetric.d (k * f y) (ev x) ≤
      max (qabs (k * f x - ev x)) (qabs (k * f y - ev y)) := by
    rw [hev]
    exact Int.le_max_right _ _
  have h := fiber_diameter_le absMetric (k * f x) (k * f y) (ev x) _ hu hv
  have hd : absMetric.d (k * f x) (k * f y) = qabs (k * (f x - f y)) := by
    show qabs (k * f x - k * f y) = _
    rw [Int.mul_sub]
  rw [hd] at h
  exact Int.le_trans (mul_qabs_le k _) h

/-- At `k = 2` the scaled pair floor gives `FiberMinimaxAcceptor.pair_floor`. -/
theorem pair_floor_of_scaled {Y : Type u} (f ev : Y → Int) (x y : Y) (hev : ev x = ev y) :
    qabs (f x - f y) ≤ max (qabs (2 * f x - ev x)) (qabs (2 * f y - ev y)) := by
  have := scaled_pair_floor 2 f ev x y hev
  omega

variable {X : Type u} {A : Type v} [DecidableEq A]

/-- Lower bound: for every scale `k` and every evaluator report-only on `hs`,
`k * maxWidth ≤ 2 * worst k`. At `k > 0`, in target units, the worst error is at least
`maxWidth / 2`; for `k ≤ 0` the bound is trivial. -/
theorem scaled_floor (p : X → A) (f : X → Int) (hs : List X) (k : Int) (ev : X → Int)
    (hev : ReportOnlyOn p hs ev) : k * maxWidth p f hs ≤ 2 * worst k f ev hs := by
  if hne : hs = [] then
    subst hne
    show k * 0 ≤ 2 * 0
    rw [Int.mul_zero, Int.mul_zero]
    exact Int.le_refl 0
  else
    obtain ⟨x, y, hx, hy, hxy, hw⟩ := maxWidth_witness p f hs hne
    have h := scaled_pair_floor k f ev y x (hev y x hy hx hxy.symm)
    have hq : qabs (f y - f x) = maxWidth p f hs := by
      unfold qabs
      have := pair_le_maxWidth p f hs x y hx hy hxy
      unfold qabs at this
      split <;> split at this <;> omega
    rw [hq] at h
    have h1 := error_le_worst k f ev hs y hy
    have h2 := error_le_worst k f ev hs x hx
    have h3 : max (qabs (k * f y - ev y)) (qabs (k * f x - ev x)) ≤ worst k f ev hs :=
      Int.max_le.mpr ⟨h1, h2⟩
    omega

/-- The lower bound for every decoder `D : A → Int` composed with the report. -/
theorem decoder_floor (p : X → A) (f : X → Int) (hs : List X) (k : Int) (D : A → Int) :
    k * maxWidth p f hs ≤ 2 * worst k f (fun x => D (p x)) hs :=
  scaled_floor p f hs k _ (decoder_reportOnlyOn p hs D)

/-! ## 5. Attainment and the minimax -/

/-- The midpoint decoder has doubled error at most the width of its fibre. -/
theorem mid_error_le (p : X → A) (f : X → Int) (hs : List X) (x : X) (hx : x ∈ hs) :
    qabs (2 * f x - mid p f hs (p x)) ≤ fibreWidth p f hs (p x) := by
  have b := lo_le_hi_bounds p f hs x hx
  unfold mid fibreWidth qabs
  split <;> omega

/-- Attainment: the midpoint decoder's worst doubled error is the maximal width. -/
theorem midpoint_worst (p : X → A) (f : X → Int) (hs : List X) :
    worst 2 f (fun x => mid p f hs (p x)) hs = maxWidth p f hs := by
  have hup : worst 2 f (fun x => mid p f hs (p x)) hs ≤ maxWidth p f hs := by
    apply worst_le _ _ _ _ _ (listMax_nonneg _)
    intro x hx
    exact Int.le_trans (mid_error_le p f hs x hx)
      (le_listMax _ _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
  have hlow := decoder_floor p f hs 2 (mid p f hs)
  omega

/-- Decoder minimax on a finite history set. The midpoint decoder (scale 2) has worst
doubled error equal to the maximal fibre width, and at every scale `k` every evaluator
report-only on `hs` has `k * maxWidth ≤ 2 * worst k`: the least worst error over all such
decoders is half the maximal fibre width, attained by the midpoint. -/
theorem decoder_minimax (p : X → A) (f : X → Int) (hs : List X) :
    worst 2 f (fun x => mid p f hs (p x)) hs = maxWidth p f hs ∧
      ∀ (k : Int) (ev : X → Int), ReportOnlyOn p hs ev →
        k * maxWidth p f hs ≤ 2 * worst k f ev hs :=
  ⟨midpoint_worst p f hs, fun k ev hev => scaled_floor p f hs k ev hev⟩

/-- Threshold form at scale 2: on a non-empty history set, some decoder has doubled error at
most `b` at every listed state iff the maximal width is at most `b`. -/
theorem minimax_threshold_iff (p : X → A) (f : X → Int) (hs : List X) (hne : hs ≠ [])
    (b : Int) :
    (∃ D : A → Int, ∀ x, x ∈ hs → qabs (2 * f x - D (p x)) ≤ b) ↔ maxWidth p f hs ≤ b := by
  constructor
  · intro ⟨D, hD⟩
    have h0 : 0 ≤ b := by
      match hs, hne with
      | z :: _, _ =>
        have := hD z (List.mem_cons_self ..)
        have hq : 0 ≤ qabs (2 * f z - D (p z)) := by unfold qabs; split <;> omega
        omega
    have hw := worst_le 2 f (fun x => D (p x)) hs b h0 hD
    have hf := decoder_floor p f hs 2 D
    omega
  · intro hb
    refine ⟨mid p f hs, fun x hx => ?_⟩
    have := error_le_worst 2 f (fun x => mid p f hs (p x)) hs x hx
    rw [midpoint_worst] at this
    exact Int.le_trans this hb

end WitnessedDifference.DecoderMinimax

/-! ## 6. Fixtures -/

namespace WitnessedDifference.DecoderMinimax

open WitnessedDifference.ComponentReports (qabs)

/-- Legacy fixture targets: `112` at state `0`, `143` elsewhere. -/
def legF (n : Nat) : Int := if n = 0 then 112 else 143

/-- Both states give the same report (labels `same, same`). -/
def sameP (_ : Nat) : Nat := 0

/-- Each state its own report (labels `old, new`). -/
def distinctP (n : Nat) : Nat := n

/-- Labels `same, same`, values `112, 143`: maximal width `31` (radius `31/2`), midpoint
value `255` (stands for `255/2`), worst doubled error `31`. -/
theorem legacy_same_fixture :
    maxWidth sameP legF [0, 1] = 31 ∧ mid sameP legF [0, 1] 0 = 255 ∧
      worst 2 legF (fun x => mid sameP legF [0, 1] (sameP x)) [0, 1] = 31 := by
  decide

/-- Labels `old, new`: maximal width `0` (radius `0`). -/
theorem legacy_distinct_fixture :
    maxWidth distinctP legF [0, 1] = 0 ∧
      worst 2 legF (fun x => mid distinctP legF [0, 1] (distinctP x)) [0, 1] = 0 := by
  decide

/-- Another decoder (constant `224`, standing for `112`) is strictly worse: worst `62`. -/
theorem off_midpoint_worse :
    worst 2 legF (fun _ => 224) [0, 1] = 62 := by
  decide

/-- Report-only is needed: the evaluator `2 * legF` reads the state and has worst `0`
below the maximal width `31`; it is not report-only on the history set. -/
theorem reportOnly_needed :
    worst 2 legF (fun x => 2 * legF x) [0, 1] = 0 ∧ maxWidth sameP legF [0, 1] = 31 ∧
      ¬ ReportOnlyOn sameP [0, 1] (fun x => 2 * legF x) := by
  refine ⟨by decide, by decide, fun h => ?_⟩
  have := h 0 1 (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) rfl
  exact absurd this (by decide)

/-- The history set is the task: with only state `0` listed the width is `0` and the
midpoint has doubled error `0` there, yet at the unlisted state `1` of the same fibre its
doubled error is `62`. -/
theorem history_set_needed :
    maxWidth sameP legF [0] = 0 ∧ qabs (2 * legF 0 - mid sameP legF [0] (sameP 0)) = 0 ∧
      qabs (2 * legF 1 - mid sameP legF [0] (sameP 1)) = 62 := by
  decide

/-- The threshold form needs a non-empty history set: on the empty list every bound,
also `-1`, is met by some decoder, while the width is `0`. -/
theorem threshold_needs_nonempty :
    (∃ D : Nat → Int, ∀ x, x ∈ ([] : List Nat) → qabs (2 * legF x - D (sameP x)) ≤ -1) ∧
      ¬ maxWidth sameP legF [] ≤ -1 :=
  ⟨⟨fun _ => 0, fun _ h => nomatch h⟩, by decide⟩

end WitnessedDifference.DecoderMinimax
