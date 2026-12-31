import Aleph.«0.4.0.0.0.CyclePeriod»

/-!
# Two ships, two videos, and the comparison of the comparisons

Finite exact model of Jeremy's twin-ship story (2026-12-31). Ship `A` stays home.
Ship `B` goes out with Doppler factor `k` for `k * j` of its own ticks and comes
back with Doppler factor `1/k` for `k * j` more. Each ship films the other: a
video is the list of the other ship's ticks in the order and at the own-tick
at which they arrive.

Light-cone bookkeeping (`u = t + x`, `v = t - x`, home at `u = v`): the outbound
leg moves `B` by `(Δu, Δv) = (k^2 j, j)`, the return leg by `(j, k^2 j)`, and home
by `((k^2+1) j, (k^2+1) j)`. A leg's squared tick count is `Δu * Δv`.

Results, all exact over `Int`, kernel axioms at most `propext`/`Quot.sound`:

* `home_minus_traveller`: the reunion mismatch is `(k-1)^2 j` ticks.
* `videos_count_the_other_clock`: each video holds exactly the other ship's own tick
  count, so the two comparisons agree on who aged.
* `same_doppler_pair`: both videos show the same two rates `1/k` and `k`.
* `turner_sees_switch_first`: the comparison of comparisons. `B` sees the rate switch
  at half its own time; `A` sees it at `k^2/(k^2+1)` of its own time. The ship whose
  switch comes earlier in its own record is the one that turned, with no
  accelerometer.
* `turner_first_two_leg`: the same ordering for every two-leg reunion with an
  outbound `k > 1` and a return `k < 1` (continuous model; reading it from integer
  film frames needs the switch to fall on a whole frame).
* `interval_changes_only_at_switch`: the film decoder. When the switch falls on a whole
  frame, the arrival interval changes there and nowhere else.
* `tick_cochain_not_exact`: on the triangle `O → turn → R → O` the elapsed-tick
  cochain has period `-(k-1)^2 j`, so it has no potential (`CyclePeriod`). The
  mismatch is a holonomy in the cochain sense.
* `loop_closes`: the displacements close (`(k^2+1) j` both ways): the ships reunite.
  This is displacement closure only.
* `frame_changes_telescope`, `frame_loop_closes`: frame closure. Composing the frame
  changes `k_next / k_prev` along any list of legs, from home's frame and back to it,
  gives `1`. `frame_loop_not_leg_product` shows the leg Doppler product is the wrong
  test: legs `(2, 16), (1/3, 9)` reunite at `(35, 35)` with leg product `2/3` and
  frame loop `1`. Together: the whole record lives on one flat lattice and the
  holonomy above needs no curvature.
* `mismatch_linear_area_quadratic`, `no_area_law_witness`: scaling the loop by `l`
  scales the mismatch by `l` and the enclosed light-cone area by `l^2`, so no
  constant-curvature area law fits.
* `equal_area_unequal_mismatch`: two reunions with the same enclosed area and
  different mismatch, so the mismatch is not any function of area.
* `chsh_table_perm_invariant`, `chsh_table_retimestamp`: with the trial-ID join held
  fixed, reordering the joined rows or changing any timestamps keeps the table.
  `join_matters`: breaking the join does not. Swapping Bob's outcomes between one
  `(0,0,0,0)` row and one `(0,0,1,1)` row keeps both local logs' counts and drops
  `S` from `12/5` to `2`.
* `eta_table_is_quantum`: the `η = 3/5` table is produced exactly by a rational
  two-qubit state and rational projective measurements (no `√2`).
* `chsh_blind_to_aging`: two joint records, timestamps inside trips of `200` and
  `160` ticks, have equal tables (`S = 12/5`) and unequal clock records.

AuthorityEffect: None. Holds on the terms: integer ticks, reciprocal Doppler legs,
straight light rays in null coordinates, trial identity carried with each record.
Nothing gravitational is forced by these records.
-/

namespace Aleph.TwoShipsVideos

/-- Expand products and sort monomials, then close by linear arithmetic over monomials. -/
macro "poly_omega" : tactic => `(tactic| ((try simp only [Int.add_mul, Int.mul_add,
  Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one, Int.mul_assoc, Int.mul_comm,
  Int.mul_left_comm, Int.neg_mul, Int.mul_neg] at *) <;> omega))

/-! ## Tick counts -/

/-- Home ticks between parting and reunion. -/
def homeTicks (k j : Int) : Int := (k * k + 1) * j

/-- Traveller ticks between parting and reunion. -/
def travTicks (k j : Int) : Int := k * j + k * j

theorem home_minus_traveller (k j : Int) :
    homeTicks k j - travTicks k j = (k - 1) * (k - 1) * j := by
  unfold homeTicks travTicks
  poly_omega

theorem mismatch_pos {k j : Int} (hk : 1 < k) (hj : 0 < j) :
    travTicks k j < homeTicks k j := by
  have h := home_minus_traveller k j
  have h1 : 0 < k - 1 := by omega
  have h2 : 0 < (k - 1) * (k - 1) * j := Int.mul_pos (Int.mul_pos h1 h1) hj
  omega

theorem no_mismatch_without_motion (j : Int) : homeTicks 1 j = travTicks 1 j := by
  unfold homeTicks travTicks; omega

/-- Reverse triangle in null coordinates: a two-leg path `(a,b)` then `(b,a)` with
`t * t = a * b` per leg is shorter than the straight path `(a+b, a+b)`, by exactly
`(a-b)^2` in squared ticks. -/
theorem reverse_triangle_sq (a b t : Int) (ht : t * t = a * b) :
    (a + b) * (a + b) - (t + t) * (t + t) = (a - b) * (a - b) := by
  poly_omega

/-! ## The videos

Light from `B` to home keeps `u`; light from home to `B` keeps `v`. -/

/-- Home frames that `B` films on the way out (its `v` runs `0 .. j`). -/
def bFilmsOut (_k j : Int) : Int := j
/-- Home frames that `B` films on the way back (its `v` runs `j .. j + k^2 j`). -/
def bFilmsBack (k j : Int) : Int := k * k * j
/-- Home ticks during which the outbound half of `B` is seen (`u` runs `0 .. k^2 j`). -/
def aWatchesOut (k j : Int) : Int := k * k * j
/-- Home ticks during which the return half of `B` is seen (`u` runs `k^2 j .. (k^2+1) j`). -/
def aWatchesBack (_k j : Int) : Int := j
/-- Each half of `B`'s trip lasts `k * j` of its own ticks. -/
def halfTrip (k j : Int) : Int := k * j

theorem videos_count_the_other_clock (k j : Int) :
    bFilmsOut k j + bFilmsBack k j = homeTicks k j ∧
    aWatchesOut k j + aWatchesBack k j = homeTicks k j ∧
    halfTrip k j + halfTrip k j = travTicks k j := by
  unfold bFilmsOut bFilmsBack aWatchesOut aWatchesBack halfTrip homeTicks travTicks
  refine ⟨?_, ?_, ?_⟩ <;> poly_omega

/-- Both videos carry the same two rates, written cross-multiplied:
out-rate `1/k` and back-rate `k`, frames over own ticks. -/
theorem same_doppler_pair (k j : Int) :
    -- B's video of home
    bFilmsOut k j * k = halfTrip k j ∧ bFilmsBack k j = k * halfTrip k j ∧
    -- home's video of B
    halfTrip k j * k = aWatchesOut k j ∧ halfTrip k j = k * aWatchesBack k j := by
  unfold bFilmsOut bFilmsBack aWatchesOut aWatchesBack halfTrip
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Int.mul_comm, Int.mul_left_comm]

/-- Comparison of comparisons. `B` sees home's rate switch at own tick `k j` of `2 k j`
(one half). Home sees `B`'s switch at own tick `k^2 j` of `(k^2+1) j`. Cross-multiplied,
home's fraction exceeds one half exactly when `k > 1`. -/
theorem turner_sees_switch_first {k j : Int} (hk : 1 < k) (hj : 0 < j) :
    halfTrip k j * homeTicks k j < aWatchesOut k j * travTicks k j := by
  unfold halfTrip homeTicks aWatchesOut travTicks
  -- (k j)((k^2+1) j) < (k^2 j)(2 k j)  ⇔  k^2 + 1 < 2 k^2
  have hkk : 0 < k * k - 1 := by
    have : 0 < (k - 1) * (k + 1) := Int.mul_pos (by omega) (by omega)
    have e : (k - 1) * (k + 1) = k * k - 1 := by poly_omega
    omega
  have hkj : 0 < k * j * j := Int.mul_pos (Int.mul_pos (by omega) hj) hj
  have key : k * j * ((k * k + 1) * j) + k * j * j * (k * k - 1)
      = k * k * j * (k * j + k * j) := by poly_omega
  have pos : 0 < k * j * j * (k * k - 1) := Int.mul_pos hkj hkk
  omega

/-- `x < y` from `x * x < y * y` for nonnegative `x, y`. -/
theorem lt_of_sq_lt {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x * x < y * y) : x < y := by
  apply Int.lt_of_not_ge
  intro hyx
  have : y * y ≤ x * x := Int.mul_le_mul hyx hyx hy hx
  omega

/-- Turner first, any two-leg reunion (continuous model). The traveller's corner is
`(a, b)` with `a > b > 0` (outbound, `k > 1`); the return leg moves `(c, d)` with
`0 < c < d` (`k < 1`); reunion is at `U = a + c = b + d`; leg ticks `t1, t2` satisfy
`t1^2 = a b`, `t2^2 = c d`. The traveller sees the switch at `t1 / (t1 + t2)` of its
own time and home at `a / U`; cross-multiplied, the first is smaller. The reunion
equation is not needed for the inequality. -/
theorem turner_first_two_leg {a b c d t1 t2 : Int} (hb : 0 < b) (hab : b < a) (hc : 0 < c)
    (hcd : c < d) (h1 : t1 * t1 = a * b) (h2 : t2 * t2 = c * d) (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) :
    t1 * (a + c) < a * (t1 + t2) := by
  have ha : 0 < a := by omega
  have hbc : b * c < a * c := Int.mul_lt_mul_of_pos_right hab hc
  have hac : a * c < a * d := Int.mul_lt_mul_of_pos_left hcd ha
  have hacpos : 0 < a * c := Int.mul_pos ha hc
  have key : a * c * (b * c) < a * c * (a * d) :=
    Int.mul_lt_mul_of_pos_left (by omega) hacpos
  have sq : (t1 * c) * (t1 * c) < (a * t2) * (a * t2) := by
    have e1 : (t1 * c) * (t1 * c) = a * c * (b * c) := by
      have : (t1 * c) * (t1 * c) = (t1 * t1) * (c * c) := by poly_omega
      rw [this, h1]; poly_omega
    have e2 : (a * t2) * (a * t2) = a * c * (a * d) := by
      have : (a * t2) * (a * t2) = (a * a) * (t2 * t2) := by poly_omega
      rw [this, h2]; poly_omega
    rw [e1, e2]; exact key
  have lt : t1 * c < a * t2 :=
    lt_of_sq_lt (Int.mul_nonneg ht1 (by omega)) (Int.mul_nonneg (by omega) ht2) sq
  have e : t1 * (a + c) = t1 * a + t1 * c := Int.mul_add _ _ _
  have e' : a * (t1 + t2) = a * t1 + a * t2 := Int.mul_add _ _ _
  rw [e, e', Int.mul_comm t1 a]
  omega

/-- Same comparison read the other way: at `k = 1` both fractions are one half. -/
theorem switch_fractions_equal_without_motion (j : Int) :
    halfTrip 1 j * homeTicks 1 j = aWatchesOut 1 j * travTicks 1 j := by
  unfold halfTrip homeTicks aWatchesOut travTicks; poly_omega

/-! ### Reading the switch from the frames alone -/

/-- Arrival time of frame `n` when the frames up to `m` arrive `a` apart and the later
ones `b` apart. This is the sampling condition: the switch falls on a whole frame. -/
def filmFrame (a b m n : Int) : Int := if n ≤ m then a * n else a * m + b * (n - m)

/-- The interval between arrivals changes at frame `m` and at no other frame. So the
frames alone give the switch, whenever the film runs past it. -/
theorem interval_changes_only_at_switch (a b m n : Int) :
    filmFrame a b m (n + 1) - filmFrame a b m n ≠ filmFrame a b m n - filmFrame a b m (n - 1) ↔
      a ≠ b ∧ n = m := by
  have h1 : a * (n + 1) = a * n + a := by rw [Int.mul_add, Int.mul_one]
  have h2 : a * (n - 1) = a * n - a := by rw [Int.mul_sub, Int.mul_one]
  have h3 : b * (n + 1 - m) = b * (n - m) + b := by
    rw [show n + 1 - m = (n - m) + 1 by omega, Int.mul_add, Int.mul_one]
  have h4 : b * (n - 1 - m) = b * (n - m) - b := by
    rw [show n - 1 - m = (n - m) - 1 by omega, Int.mul_sub, Int.mul_one]
  rcases Int.lt_trichotomy n m with h | h | h
  · have c1 : n + 1 ≤ m := by omega
    have c2 : n ≤ m := by omega
    have c3 : n - 1 ≤ m := by omega
    simp only [filmFrame, ite_eq_left c1, ite_eq_left c2, ite_eq_left c3, h1, h2]
    constructor
    · intro k; exact absurd (by omega) k
    · intro ⟨_, k⟩; omega
  · subst h
    have c1 : ¬ n + 1 ≤ n := by omega
    have c2 : n ≤ n := by omega
    have c3 : n - 1 ≤ n := by omega
    simp only [filmFrame, ite_eq_right c1, ite_eq_left c2, ite_eq_left c3, h2, h3, Int.sub_self, Int.mul_zero]
    constructor
    · intro k; exact ⟨by omega, trivial⟩
    · intro ⟨k, _⟩; omega
  · have c1 : ¬ n + 1 ≤ m := by omega
    have c2 : ¬ n ≤ m := by omega
    simp only [filmFrame, ite_eq_right c1, ite_eq_right c2, h3, h4]
    by_cases c3 : n - 1 ≤ m
    · have e : n - m = 1 := by omega
      have e' : n - 1 = m := by omega
      simp only [e, e', Int.mul_one]
      constructor
      · intro k; exact absurd (by omega) k
      · intro ⟨_, k⟩; omega
    · simp only [ite_eq_right c3]
      constructor
      · intro k; exact absurd (by omega) k
      · intro ⟨_, k⟩; omega

/-- On the symmetric trip, arrival times scaled by `k`: home's film changes at the
traveller's frame `k j`, seen at home tick `k² j`; the traveller's film changes at home's
frame `j`, seen at own tick `k j`. Both films end at the reunion readings, so the film
fractions are the trajectory fractions of `turner_sees_switch_first`. -/
theorem films_give_trajectory_switch (k j : Int) :
    filmFrame (k * k) 1 (k * j) (k * j) = k * aWatchesOut k j ∧
    filmFrame k 1 j j = halfTrip k j := by
  constructor
  · simp only [filmFrame, ite_eq_left (Int.le_refl _), aWatchesOut]
    simp only [Int.mul_comm, Int.mul_left_comm]
  · simp only [filmFrame, ite_eq_left (Int.le_refl _), halfTrip]
/-- A film that stops at or before the switch shows one interval only. -/
theorem short_film_shows_no_switch (a b m n : Int) (h : n + 1 ≤ m) :
    filmFrame a b m (n + 1) - filmFrame a b m n = a := by
  have c : n ≤ m := by omega
  simp only [filmFrame, ite_eq_left h, ite_eq_left c, Int.mul_add, Int.mul_one]; omega

/-! ## The mismatch is a holonomy of the tick record, not a curvature -/

open Aleph.CyclePeriod

/-- Elapsed ticks on the triangle `0 = parting → 1 = turn → 2 = reunion → 0`:
`B`'s two halves, then home's leg walked backwards. -/
def tickCochain (k j : Int) : C1 := fun e =>
  if e.val = 0 then halfTrip k j else if e.val = 1 then halfTrip k j else -homeTicks k j

theorem tick_period (k j : Int) :
    period (tickCochain k j) = -((k - 1) * (k - 1) * j) := by
  have h := home_minus_traveller k j
  unfold period tickCochain
  unfold travTicks at h
  simp only [ite_true]
  unfold halfTrip
  omega

theorem tick_cochain_not_exact {k j : Int} (hk : 1 < k) (hj : 0 < j) :
    ¬ IsExact (tickCochain k j) := by
  rw [exact_iff_period_zero, tick_period]
  have h1 : 0 < k - 1 := by omega
  have h2 : 0 < (k - 1) * (k - 1) * j := Int.mul_pos (Int.mul_pos h1 h1) hj
  omega

/-- Displacements in null coordinates `(Δu, Δv)`: out, back, home. -/
def outLeg (k j : Int) : Int × Int := (k * k * j, j)
def backLeg (k j : Int) : Int × Int := (j, k * k * j)
def homeLeg (k j : Int) : Int × Int := (homeTicks k j, homeTicks k j)

/-- Displacement closure: the two ships reunite. This says nothing about frames;
see `frame_loop_closes`. -/
theorem loop_closes (k j : Int) :
    ((outLeg k j).1 + (backLeg k j).1, (outLeg k j).2 + (backLeg k j).2) = homeLeg k j := by
  unfold outLeg backLeg homeLeg homeTicks
  simp only [Prod.mk.injEq]
  constructor <;> poly_omega

/-- Each leg's squared ticks: out and back give `(k j)^2`, home gives `homeTicks^2`. -/
theorem leg_ticks_sq (k j : Int) :
    (outLeg k j).1 * (outLeg k j).2 = halfTrip k j * halfTrip k j ∧
    (backLeg k j).1 * (backLeg k j).2 = halfTrip k j * halfTrip k j ∧
    (homeLeg k j).1 * (homeLeg k j).2 = homeTicks k j * homeTicks k j := by
  unfold outLeg backLeg homeLeg halfTrip
  refine ⟨?_, ?_, rfl⟩ <;> simp only [Int.mul_comm, Int.mul_left_comm]

/-! ### Frame closure

A frame is a positive rational Doppler factor `p/q` against home, kept as the pair
`(p, q)`. At each corner the frame changes by `k_next / k_prev`. -/

/-- A Doppler frame `p / q` relative to home. -/
abbrev DFrame := Int × Int

/-- Numerator of the composed frame changes from frame `prev` through the legs `ks`
and back into home's frame `(1, 1)`. -/
def frameNum : DFrame → List DFrame → Int
  | prev, [] => prev.2
  | prev, k :: rest => k.1 * prev.2 * frameNum k rest

/-- Denominator of the same composition. -/
def frameDen : DFrame → List DFrame → Int
  | prev, [] => prev.1
  | prev, k :: rest => prev.1 * k.2 * frameDen k rest

/-- The frame changes telescope: their composition from `prev` back to home is
`prev.2 / prev.1`, the inverse of `prev`. -/
theorem frame_changes_telescope (prev : DFrame) (ks : List DFrame) :
    frameNum prev ks * prev.1 = frameDen prev ks * prev.2 := by
  induction ks generalizing prev with
  | nil => simp only [frameNum, frameDen]; exact Int.mul_comm _ _
  | cons k rest ih =>
    have h := ih k
    simp only [frameNum, frameDen]
    calc k.1 * prev.2 * frameNum k rest * prev.1
        = (frameNum k rest * k.1) * (prev.1 * prev.2) := by poly_omega
      _ = (frameDen k rest * k.2) * (prev.1 * prev.2) := by rw [h]
      _ = prev.1 * k.2 * frameDen k rest * prev.2 := by poly_omega

/-- Frame closure: from home's frame, through any legs, back to home's frame, the
composed frame change is `1`. -/
theorem frame_loop_closes (ks : List DFrame) : frameNum (1, 1) ks = frameDen (1, 1) ks := by
  have h := frame_changes_telescope (1, 1) ks
  simp only [Int.mul_one] at h
  exact h

/-- Product of the leg Doppler factors (numerator, denominator). -/
def legProduct (ks : List DFrame) : Int × Int :=
  ks.foldl (fun acc k => (acc.1 * k.1, acc.2 * k.2)) (1, 1)

/-- The reviewer's trip: legs `(k, τ) = (2, 16), (1/3, 9)` move `(32, 8)` and
`(3, 27)`, reunite at `(35, 35)`, have leg product `2/3`, and frame loop `1`. -/
theorem frame_loop_not_leg_product :
    (32 + 3, 8 + 27) = ((35 : Int), (35 : Int)) ∧
    2 * 16 = (32 : Int) ∧ 16 = 2 * (8 : Int) ∧ 9 = 3 * (3 : Int) ∧ 3 * 9 = (27 : Int) ∧
    legProduct [(2, 1), (1, 3)] = (2, 3) ∧
    frameNum (1, 1) [(2, 1), (1, 3)] = 6 ∧ frameDen (1, 1) [(2, 1), (1, 3)] = 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Twice the light-cone area between home's leg and `B`'s two legs:
`(a+b)(a-b)` with `a = k^2 j`, `b = j`. -/
def area2 (k j : Int) : Int := (k * k * j + j) * (k * k * j - j)

theorem mismatch_linear_area_quadratic (k j l : Int) :
    homeTicks k (l * j) - travTicks k (l * j) = l * (homeTicks k j - travTicks k j) ∧
    area2 k (l * j) = l * l * area2 k j := by
  unfold homeTicks travTicks area2
  constructor <;> poly_omega

/-- No law `mismatch = c * area` holds: `k = 2` at `j = 1` and `j = 2` gives
mismatch `1, 2` against twice-area `15, 60`, and `1 * 60 ≠ 2 * 15`. -/
theorem no_area_law_witness :
    homeTicks 2 1 - travTicks 2 1 = 1 ∧ homeTicks 2 2 - travTicks 2 2 = 2 ∧
    area2 2 1 = 15 ∧ area2 2 2 = 60 ∧
    (homeTicks 2 1 - travTicks 2 1) * area2 2 2 ≠ (homeTicks 2 2 - travTicks 2 2) * area2 2 1 := by
  decide

/-- A general two-leg trip in null coordinates: corner `(pu, pv)`, reunion `(U, U)`,
leg ticks `t1, t2` with `t1^2 = pu pv`, `t2^2 = (U-pu)(U-pv)`. -/
def tripOk (pu pv U t1 t2 : Int) : Bool :=
  decide (t1 * t1 = pu * pv) && decide (t2 * t2 = (U - pu) * (U - pv)) && decide (0 < t1)
    && decide (0 < t2)

/-- Twice the light-cone area of the triangle `(0,0), (pu,pv), (U,U)`. -/
def tripArea2 (pu pv U : Int) : Int := U * (pu - pv)

/-- No law `mismatch = f(area)` at all: two reunions (coordinates times 6) with
Doppler legs `(4/3, 10), (2/3, 7)` and `(3/2, 9), (1/4, 2)` enclose the same area
`3780` and differ by `6` and `18` ticks. -/
theorem equal_area_unequal_mismatch :
    tripOk 80 45 108 60 42 = true ∧ tripOk 81 36 84 54 12 = true ∧
    tripArea2 80 45 108 = 3780 ∧ tripArea2 81 36 84 = 3780 ∧
    108 - (60 + 42) = (6 : Int) ∧ 84 - (54 + 12) = (18 : Int) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- One hour against a year. With `k = 17532`, `j = 1`: the traveller counts
`35064` ticks (one hour at `3600/35064` s per tick), home counts `307371025`
(8766.00003 hours, one Julian year to five digits). -/
theorem hour_and_year :
    travTicks 17532 1 = 35064 ∧ homeTicks 17532 1 = 307371025 ∧
    bFilmsOut 17532 1 = 1 ∧ bFilmsBack 17532 1 = 307371024 ∧
    homeTicks 17532 1 - travTicks 17532 1 = 307335961 := by
  decide

/-! ## Bell tables on both ships -/

/-- One trial: settings `x y`, outcomes `a b`. -/
abbrev Trial := Bool × Bool × Bool × Bool

/-- Count table entry `N(x,y,a,b)`. -/
def count (r : List Trial) (t : Trial) : Nat := r.count t

/-- With the trial-ID join fixed, reordering the joined rows (a video's clock map,
a different reading order) keeps every table entry. Re-pairing the two ships'
records differently is not a reordering; see `join_matters`. -/
theorem chsh_table_perm_invariant {r s : List Trial} (h : r.Perm s) (t : Trial) :
    count r t = count s t := h.count_eq t

/-- Correlator numerator for one setting pair: agreements minus disagreements. -/
def corr (r : List Trial) (x y : Bool) : Int :=
  (count r (x, y, false, false) : Int) + count r (x, y, true, true)
    - count r (x, y, false, true) - count r (x, y, true, false)

/-- `10 * S` when every setting pair has ten trials. -/
def chsh10 (r : List Trial) : Int :=
  corr r false false + corr r false true + corr r true false - corr r true true

/-- Ten trials per setting pair from the `η = 3/5` table `(4,1,1,4)`
(PR-compatible pairs `a ⊕ b = x y` weighted 4). -/
def block (x y : Bool) : List Trial :=
  let agree : Bool := !(x && y)   -- a = b is PR-compatible unless x = y = 1
  let same  : List Trial := [(x, y, false, false), (x, y, true, true)]
  let diff  : List Trial := [(x, y, false, true), (x, y, true, false)]
  let good := if agree then same else diff
  let bad  := if agree then diff else same
  good ++ good ++ good ++ good ++ bad ++ good ++ good ++ good ++ good ++ bad
    |>.take 10

def etaTable : List Trial :=
  block false false ++ block false true ++ block true false ++ block true true

theorem eta_table_chsh : chsh10 etaTable = 24 := by decide

/-! ### A rational quantum realization of the table

The `η = 3/5` table is a quantum table with rational entries, no `√2`:
`ρ = 7/8 |Φ+⟩⟨Φ+| + 1/8 |Φ-⟩⟨Φ-|`, Alice measures `Z` or `X`, Bob measures
`(3Z ± 4X)/5`. Then `E00 = E01 = E10 = 3/5`, `E11 = -3/5`, every marginal is `1/2`,
and `p(a,b|x,y) = 2/5` or `1/10`, which is `(4,1,1,4)` out of `10`. Matrices are kept
as integers: `16 ρ`, `2 P` for Alice's projectors, `10 Q` for Bob's, so a probability
is a trace divided by `320`. Basis order `|00⟩, |01⟩, |10⟩, |11⟩`; outcome `false`
is eigenvalue `+1`. -/

abbrev M2 := Fin 2 → Fin 2 → Int
abbrev M4 := Fin 4 → Fin 4 → Int

def mul4 (m n : M4) : M4 := fun i k => (List.finRange 4).foldl (fun s j => s + m i j * n j k) 0
def trace4 (m : M4) : Int := m 0 0 + m 1 1 + m 2 2 + m 3 3
def kron (p q : M2) : M4 := fun i k =>
  p ⟨i.val / 2, by omega⟩ ⟨k.val / 2, by omega⟩ * q ⟨i.val % 2, by omega⟩ ⟨k.val % 2, by omega⟩
def m2 (a b c d : Int) : M2 := fun i k =>
  if i.val = 0 then (if k.val = 0 then a else b) else (if k.val = 0 then c else d)
def m4 (r : List (List Int)) : M4 := fun i k => (r.getD i.val []).getD k.val 0

/-- `2 |Φ±⟩⟨Φ±|`. -/
def phiPlus2 : M4 := m4 [[1,0,0,1],[0,0,0,0],[0,0,0,0],[1,0,0,1]]
def phiMinus2 : M4 := m4 [[1,0,0,-1],[0,0,0,0],[0,0,0,0],[-1,0,0,1]]
/-- `16 ρ = 7 (2 Φ+) + 1 (2 Φ-)`. -/
def rho16 : M4 := fun i k => 7 * phiPlus2 i k + phiMinus2 i k

/-- Alice's `2 P`: setting `x = false` is `Z`, `x = true` is `X`. -/
def alice2 (x a : Bool) : M2 :=
  match x, a with
  | false, false => m2 2 0 0 0
  | false, true  => m2 0 0 0 2
  | true,  false => m2 1 1 1 1
  | true,  true  => m2 1 (-1) (-1) 1

/-- Bob's `10 Q` for `(3Z + 4X)/5` (`y = false`) and `(3Z - 4X)/5` (`y = true`). -/
def bob10 (y b : Bool) : M2 :=
  match y, b with
  | false, false => m2 8 4 4 2
  | false, true  => m2 2 (-4) (-4) 8
  | true,  false => m2 8 (-4) (-4) 2
  | true,  true  => m2 2 4 4 8

/-- `320 p(a, b | x, y)`. -/
def prob320 (x y a b : Bool) : Int := trace4 (mul4 rho16 (kron (alice2 x a) (bob10 y b)))

theorem rho_is_mixture_of_projectors :
    mul4 phiPlus2 phiPlus2 = (fun i k => 2 * phiPlus2 i k) ∧
    mul4 phiMinus2 phiMinus2 = (fun i k => 2 * phiMinus2 i k) ∧
    trace4 rho16 = 16 := by
  refine ⟨?_, ?_, by decide⟩ <;> funext i k <;> revert i k <;> decide

theorem measurements_are_projective (x y : Bool) :
    (∀ a i k, (List.finRange 2).foldl (fun s j => s + alice2 x a i j * alice2 x a j k) 0
        = 2 * alice2 x a i k) ∧
    (∀ i k, alice2 x false i k + alice2 x true i k = if i = k then 2 else 0) ∧
    (∀ b i k, (List.finRange 2).foldl (fun s j => s + bob10 y b i j * bob10 y b j k) 0
        = 10 * bob10 y b i k) ∧
    (∀ i k, bob10 y false i k + bob10 y true i k = if i = k then 10 else 0) := by
  revert x y; decide

/-- The quantum table is the `η = 3/5` count table: `320 p = 32 N` in every cell. -/
theorem eta_table_is_quantum (x y a b : Bool) :
    prob320 x y a b = 32 * (count etaTable (x, y, a, b) : Int) := by
  revert x y a b; decide

/-- A tagged record: each joined trial carries the own-tick at which it ran. -/
def tagged (ticks : List Int) (r : List Trial) : List (Int × Trial) := ticks.zip r

/-- Changing any timestamps, with the join fixed, keeps the joined trials. -/
theorem chsh_table_retimestamp (f : Int → Int) (r : List (Int × Trial)) :
    (r.map fun p => (f p.1, p.2)).map Prod.snd = r.map Prod.snd := by
  induction r with
  | nil => rfl
  | cons p rest ih => simp only [List.map_cons, ih]

/-- Alice's local row `(x, a)` and Bob's `(y, b)`. -/
def alice (t : Trial) : Bool × Bool := (t.1, t.2.2.1)
def bob (t : Trial) : Bool × Bool := (t.2.1, t.2.2.2)

/-- `etaTable` with Bob's outcomes swapped between its first `(0,0,0,0)` row and its
first `(0,0,1,1)` row. -/
def etaBroken : List Trial :=
  (false, false, false, true) :: (false, false, true, false) :: etaTable.drop 2

/-- Breaking the join changes the table. Alice's log is unchanged row by row, Bob's
log keeps every count, and `10 S` drops from `24` to `20` (`S = 2`). -/
theorem join_matters :
    etaTable.take 2 = [(false, false, false, false), (false, false, true, true)] ∧
    etaBroken.map alice = etaTable.map alice ∧
    [(false, false), (false, true), (true, false), (true, true)].map
      (fun yb => (etaBroken.map bob).count yb) =
    [(false, false), (false, true), (true, false), (true, true)].map
      (fun yb => (etaTable.map bob).count yb) ∧
    chsh10 etaBroken = 20 ∧ chsh10 etaTable = 24 := by
  decide

/-- The Bell table cannot see who aged. On the trip `k = 2`, `j = 40` home counts
`200` ticks and the traveller `160`. Home runs trial `i` at tick `5 i`, the traveller
at tick `4 i`, all inside the trip. With the trial-ID join fixed, both give the
same 40 joined trials and `10 S = 24`, while the clock records differ. -/
theorem chsh_blind_to_aging :
    let n := etaTable.length
    let home := tagged ((List.range n).map fun (i : Nat) => (i : Int) * 5) etaTable
    let trav := tagged ((List.range n).map fun (i : Nat) => (i : Int) * 4) etaTable
    homeTicks 2 40 = 200 ∧ travTicks 2 40 = 160 ∧
    (home.map Prod.fst).all (· < homeTicks 2 40) = true ∧
    (trav.map Prod.fst).all (· < travTicks 2 40) = true ∧
    chsh10 (home.map Prod.snd) = 24 ∧ chsh10 (trav.map Prod.snd) = 24 ∧
    home.map Prod.fst ≠ trav.map Prod.fst := by
  decide

end Aleph.TwoShipsVideos
