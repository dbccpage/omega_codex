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
* `tick_cochain_not_exact`: on the triangle `O → turn → R → O` the elapsed-tick
  cochain has period `-(k-1)^2 j`, so it has no potential (`CyclePeriod`). The
  mismatch is a holonomy in the cochain sense.
* `loop_closes`: the displacements close (`(k^2+1) j` both ways), so the whole
  record lives on one flat lattice: the holonomy above needs no curvature.
* `mismatch_linear_area_quadratic`, `no_area_law_witness`: scaling the loop by `l`
  scales the mismatch by `l` and the enclosed light-cone area by `l^2`, so no
  constant-curvature area law fits.
* `equal_area_unequal_mismatch`: two reunions with the same enclosed area and
  different mismatch, so the mismatch is not any function of area.
* `chsh_table_perm_invariant`, `chsh_blind_to_aging`: the Bell count table survives
  any re-pairing of trials, and two joint records with different aging have equal
  tables (`S = 12/5` on both ships).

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

/-- Same comparison read the other way: at `k = 1` both fractions are one half. -/
theorem switch_fractions_equal_without_motion (j : Int) :
    halfTrip 1 j * homeTicks 1 j = aWatchesOut 1 j * travTicks 1 j := by
  unfold halfTrip homeTicks aWatchesOut travTicks; poly_omega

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

/-- The loop closes on one flat lattice: no translation defect, no frame defect. -/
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
`35064` ticks (one hour at about a tenth of a second per tick), home counts
`307371025` (8766.00003 hours, one Julian year to five digits). -/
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

/-- Re-pairing trials by any reordering (a video's clock map, a different
reading order, a different ship's tick labels) keeps every table entry. -/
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

/-- A tagged record: each trial carries the own-tick at which it ran. -/
def tagged (ticks : List Int) (r : List Trial) : List (Int × Trial) := ticks.zip r

/-- The Bell table cannot see who aged: home tags trial `i` with tick
`i * (k^2+1)` and the traveller with `i * 2k` (`k = 2`, ticks `5 i` and `4 i`);
forgetting tags gives the same 40 trials, hence `10 S = 24` on both ships, while
the two clock records differ by the mismatch. -/
theorem chsh_blind_to_aging :
    let n := etaTable.length
    let home := tagged ((List.range n).map fun (i : Nat) => (i : Int) * homeTicks 2 1) etaTable
    let trav := tagged ((List.range n).map fun (i : Nat) => (i : Int) * travTicks 2 1) etaTable
    chsh10 (home.map Prod.snd) = 24 ∧ chsh10 (trav.map Prod.snd) = 24 ∧
    home.map Prod.fst ≠ trav.map Prod.fst := by
  decide

end Aleph.TwoShipsVideos
