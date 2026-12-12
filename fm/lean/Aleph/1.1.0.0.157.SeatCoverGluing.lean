import WitnessedDifference.ComponentReports
import WitnessedDifference.F2WitnessTrichotomy

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/SeatCoverGluing.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Woland seat cover: function glue, gauge glue, nerve separator, transfer

Proposal: `dag/derivations/integration/woland_seat_cover_2026-11-16/PROPOSAL.md`
(Woland seat-cover model v0, sprint wo_001 in anomalon
`omega_engine_ppo/plans/sprints/wo_001/`). AuthorityEffect: None. Lean 4.33 core only.

Sources. Codex `WitnessedDifference.ComponentReports` (`glue_exists_unique`, the general
function lemma, which assumes a cover-index selector) and
`WitnessedDifference.F2WitnessTrichotomy` (`findOne`, `bsum`, `apply`, gauge boards,
`separator_not_exact`, `separator_exists`, `image_iff_no_separator`). Neither is edited. The
anomalon Rust objects these statements describe (`omega_homology/src/graph_f2.rs`
`solve_coboundary`, `parity_certificate`; `omega_sheaf_theory/src/finite_report_gluing.rs`
`FunctionCover`) are named in the proposal and are not claimed to implement these proofs.

Admissions. The Lean core host; a seat cover is read through `Nat → Nat → Bool` tables
inside the declared bounds `nS`, `nX` (values outside the bounds are never read); F2 is
`Bool` with `xor`; the nerve edge list is declared by the caller (`NerveEdges` states what it
must satisfy).

Content.
* `finite_seat_cover_glues_uniquely` (WSC-04): finite seats with decidable contexts build the
  selector that `glue_exists_unique` assumes, so compatible seat sections glue to exactly one
  global table without a choice principle.
* `gauge_glues_iff_overlap_coboundary` (WSC-08): with one flip per seat, gauge sections glue
  exactly when one seat gauge explains every overlap difference.
* `conflicting_overlap_forbids_glue` (WSC-07): an overlap on which the difference of two seats
  is not constant forbids glue, whatever the gauge.
* `gauge_glue_fails_iff_nerve_separator` (WSC-08 with WSC-09): on a declared nerve with
  constant overlap differences `c`, glue fails exactly when the nerve graph carries a
  separator for `c` (an even subgraph with odd pairing).
* `separator_forbids_seat_glue` (WSC-10, the transfer lemma, one direction): if every edge of
  a sign instance lies inside some seat and every seat is locally valid, a glue is a
  coboundary of the instance, so an instance separator forbids glue.
* `seat_no_glue_is_not_instance_obstruction` (countermodel to the reverse direction without
  a connectedness hypothesis): on the path `0 - 1 - 2` with signs `0`, three edge-covering,
  locally valid seats fail to glue although the instance is a coboundary. A seat no-glue is
  therefore not an instance obstruction.
* Fixtures: the twisted three-seat cover has the all-ones nerve separator and does not
  glue; an untwisted three-seat cover with nonzero signs glues.

Not claimed. No general presheaf; no statement about swarm behaviour, seat replies or a
parser (WSC-18); no optimizer (WSC-15); no quorum (WSC-16). The converse of the transfer
lemma under connected contexts (WSC-11) is not proved here and stays open (gap G4). The
ambiguity count (WSC-12) is not proved here.
-/

set_option autoImplicit false

namespace WitnessedDifference.SeatCoverGluing

open WitnessedDifference.ComponentReports (Compatible Restricts glue_exists_unique)
open WitnessedDifference.F2WitnessTrichotomy
  (Vec Board IsSeparator GaugeExact Agree apply bsum bsum_congr bsum_xor findOne
   separator_not_exact separator_exists)

/-! ## L1: finite function covers glue without choice -/

/-- The seats whose context holds `x`, as a Bool vector over `0..n-1`. -/
def seatIndicator {X : Type} (n : Nat) (U : Fin n → X → Prop) [∀ i x, Decidable (U i x)]
    (x : X) : Vec :=
  fun i => if h : i < n then decide (U ⟨i, h⟩ x) else false

/-- The first seat whose context holds a covered point. The search is `findOne`; the
covering existential is used only to refute the empty branch. -/
def selector {X : Type} (n : Nat) (U : Fin n → X → Prop) [∀ i x, Decidable (U i x)]
    (y : ComponentReports.Union U) : Sigma (fun i : Fin n => PLift (U i y.1)) :=
  match findOne (seatIndicator n U y.1) n with
  | PSum.inr ⟨i, hi, hu⟩ =>
    ⟨⟨i, hi⟩, ⟨by
      unfold seatIndicator at hu
      rw [dif_pos hi] at hu
      exact of_decide_eq_true hu⟩⟩
  | PSum.inl hz =>
    False.elim (y.2.elim fun i hi => by
      have h0 := hz i.val i.isLt
      unfold seatIndicator at h0
      rw [dif_pos i.isLt] at h0
      exact absurd hi (of_decide_eq_false h0))

/-- L1 (WSC-04). Finite seats with decidable contexts glue uniquely when compatible. -/
theorem finite_seat_cover_glues_uniquely {X B : Type} (n : Nat)
    (U : Fin n → X → Prop) [∀ i x, Decidable (U i x)]
    (s : (i : Fin n) → {x // U i x} → B) (hc : Compatible U s) :
    ∃ g, Restricts U s g ∧ ∀ g', Restricts U s g' → g' = g :=
  glue_exists_unique U s (selector n U) hc

/-! ## L2: gauge sections -/

/-- A finite seat cover over points `0..nX-1`; `mem s x` reads `x ∈ U_s`. -/
structure SeatCover where
  nS : Nat
  nX : Nat
  mem : Nat → Nat → Bool

/-- Gauge sections glue: one flip `g s` per seat and one global `Λ`. -/
def GaugeGlues (C : SeatCover) (σ : Nat → Nat → Bool) : Prop :=
  ∃ g Λ : Vec, ∀ s x, s < C.nS → x < C.nX → C.mem s x = true → Λ x = xor (σ s x) (g s)

/-- One seat gauge explains every overlap difference. -/
def OverlapCoboundary (C : SeatCover) (σ : Nat → Nat → Bool) (g : Vec) : Prop :=
  ∀ s t x, s < C.nS → t < C.nS → x < C.nX →
    C.mem s x = true → C.mem t x = true → xor (σ s x) (σ t x) = xor (g s) (g t)

/-- The glued section built from a seat gauge: read the first seat holding `x`. -/
def glueSection (C : SeatCover) (σ : Nat → Nat → Bool) (g : Vec) : Vec := fun x =>
  match findOne (fun s => C.mem s x) C.nS with
  | PSum.inl _ => false
  | PSum.inr ⟨s, _, _⟩ => xor (σ s x) (g s)

theorem glueSection_restricts (C : SeatCover) (σ : Nat → Nat → Bool) (g : Vec)
    (hg : OverlapCoboundary C σ g) :
    ∀ s x, s < C.nS → x < C.nX → C.mem s x = true →
      glueSection C σ g x = xor (σ s x) (g s) := by
  intro s x hs hx hm
  unfold glueSection
  split
  · next hz _ =>
    have h0 : C.mem s x = false := hz s hs
    rw [hm] at h0
    exact absurd h0 Bool.noConfusion
  · next s0 hs0 hm0 _ =>
    have h1 := hg s0 s x hs0 hs hx hm0 hm
    revert h1
    cases σ s0 x <;> cases σ s x <;> cases g s0 <;> cases g s <;> decide

/-- L2 (WSC-08). Gauge glue iff one seat gauge explains every overlap difference. -/
theorem gauge_glues_iff_overlap_coboundary (C : SeatCover) (σ : Nat → Nat → Bool) :
    GaugeGlues C σ ↔ ∃ g : Vec, OverlapCoboundary C σ g := by
  constructor
  · rintro ⟨g, Λ, h⟩
    refine ⟨g, ?_⟩
    intro s t x hs ht hx hms hmt
    have e1 := h s x hs hx hms
    have e2 := h t x ht hx hmt
    rw [e1] at e2
    revert e2
    cases σ s x <;> cases σ t x <;> cases g s <;> cases g t <;> decide
  · rintro ⟨g, hg⟩
    exact ⟨g, glueSection C σ g, glueSection_restricts C σ g hg⟩

/-- WSC-07. A conflicting overlap (the difference of two seats takes both values on their
common points) forbids glue under every gauge. -/
theorem conflicting_overlap_forbids_glue (C : SeatCover) (σ : Nat → Nat → Bool)
    (s t x y : Nat) (hs : s < C.nS) (ht : t < C.nS) (hx : x < C.nX) (hy : y < C.nX)
    (hsx : C.mem s x = true) (htx : C.mem t x = true)
    (hsy : C.mem s y = true) (hty : C.mem t y = true)
    (hconf : xor (σ s x) (σ t x) ≠ xor (σ s y) (σ t y)) :
    ¬ GaugeGlues C σ := by
  intro hgl
  obtain ⟨g, hg⟩ := (gauge_glues_iff_overlap_coboundary C σ).mp hgl
  exact hconf ((hg s t x hs ht hx hsx htx).trans (hg s t y hs ht hy hsy hty).symm)

/-! ## Graph boards and the nerve -/

/-- A graph as a gauge board: `nV` vertices, edge `e` joins `p e` and `q e`, no faces. -/
def graphBoard (nV nE : Nat) (p q : Nat → Nat) : Board :=
  ⟨nV, nE, 0, fun e v => decide (v = p e) || decide (v = q e), fun _ _ => false⟩

theorem bsum_point (a : Nat) (l : Vec) :
    ∀ m, bsum m (fun v => decide (v = a) && l v) = (decide (a < m) && l a)
  | 0 => by
    show false = (decide (a < 0) && l a)
    rw [decide_eq_false (Nat.not_lt_zero a)]
    rfl
  | m + 1 => by
    show xor (bsum m (fun v => decide (v = a) && l v)) (decide (m = a) && l m) = _
    rw [bsum_point a l m]
    rcases Nat.lt_trichotomy a m with h | h | h
    · rw [decide_eq_false (show ¬ m = a by omega), decide_eq_true h,
        decide_eq_true (show a < m + 1 by omega)]
      cases l a <;> rfl
    · subst h
      rw [decide_eq_true (rfl : a = a), decide_eq_false (Nat.lt_irrefl a),
        decide_eq_true (Nat.lt_succ_self a)]
      cases l a <;> rfl
    · rw [decide_eq_false (show ¬ m = a by omega), decide_eq_false (show ¬ a < m by omega),
        decide_eq_false (show ¬ a < m + 1 by omega)]
      rfl

/-- On a graph board, the coboundary of a vertex gauge on edge `e` is the xor of its ends. -/
theorem graphBoard_apply (nV nE : Nat) (p q : Nat → Nat) (l : Vec) (e : Nat)
    (hp : p e < nV) (hq : q e < nV) (hpq : p e ≠ q e) :
    apply (graphBoard nV nE p q).d0 nV l e = xor (l (p e)) (l (q e)) := by
  show bsum nV (fun v => (decide (v = p e) || decide (v = q e)) && l v) = _
  have hsplit : ∀ v, v < nV → ((decide (v = p e) || decide (v = q e)) && l v)
      = xor (decide (v = p e) && l v) (decide (v = q e) && l v) := by
    intro v _
    by_cases h1 : v = p e
    · have h2 : ¬ v = q e := fun h2 => hpq (h1 ▸ h2)
      rw [decide_eq_true h1, decide_eq_false h2]
      cases l v <;> rfl
    · rw [decide_eq_false h1]
      cases decide (v = q e) <;> cases l v <;> rfl
  rw [bsum_congr nV _ _ hsplit, bsum_xor, bsum_point, bsum_point,
    decide_eq_true hp, decide_eq_true hq]
  cases l (p e) <;> cases l (q e) <;> rfl

/-- The declared nerve: each edge `e < nE` joins two different seats that share a point, and
every pair of different seats that share a point is joined by some edge. -/
def NerveEdges (C : SeatCover) (nE : Nat) (p q : Nat → Nat) : Prop :=
  (∀ e, e < nE → p e < C.nS ∧ q e < C.nS ∧ p e ≠ q e ∧
      ∃ x, x < C.nX ∧ C.mem (p e) x = true ∧ C.mem (q e) x = true) ∧
  (∀ s t x, s < C.nS → t < C.nS → s ≠ t → x < C.nX →
      C.mem s x = true → C.mem t x = true →
      ∃ e, e < nE ∧ ((p e = s ∧ q e = t) ∨ (p e = t ∧ q e = s)))

/-- The difference of the two seats of edge `e` is the constant `c e` on their overlap. -/
def OverlapConstant (C : SeatCover) (σ : Nat → Nat → Bool) (nE : Nat) (p q : Nat → Nat)
    (c : Vec) : Prop :=
  ∀ e x, e < nE → x < C.nX → C.mem (p e) x = true → C.mem (q e) x = true →
    xor (σ (p e) x) (σ (q e) x) = c e

/-- On a declared nerve with constant overlap differences, glue is exactly `c = d0 g`. -/
theorem gauge_glues_iff_nerve_exact (C : SeatCover) (σ : Nat → Nat → Bool)
    (nE : Nat) (p q : Nat → Nat) (c : Vec)
    (hedges : NerveEdges C nE p q) (hconst : OverlapConstant C σ nE p q c) :
    GaugeGlues C σ ↔ GaugeExact (graphBoard C.nS nE p q) c := by
  rw [gauge_glues_iff_overlap_coboundary]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g, ?_⟩
    intro e he
    obtain ⟨hp, hq, hpq, x, hx, hmp, hmq⟩ := hedges.1 e he
    show apply (graphBoard C.nS nE p q).d0 C.nS g e = c e
    rw [graphBoard_apply C.nS nE p q g e hp hq hpq, ← hconst e x he hx hmp hmq]
    exact (hg (p e) (q e) x hp hq hx hmp hmq).symm
  · rintro ⟨l, hl⟩
    refine ⟨l, ?_⟩
    intro s t x hs ht hx hms hmt
    by_cases hst : s = t
    · subst hst
      cases σ s x <;> cases l s <;> rfl
    · obtain ⟨e, he, hpe⟩ := hedges.2 s t x hs ht hst hx hms hmt
      obtain ⟨hp, hq, hpq, _⟩ := hedges.1 e he
      have hle := hl e he
      change apply (graphBoard C.nS nE p q).d0 C.nS l e = c e at hle
      rw [graphBoard_apply C.nS nE p q l e hp hq hpq] at hle
      rcases hpe with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1; subst h2
        rw [hconst e x he hx hms hmt, hle]
      · subst h1; subst h2
        have hc := hconst e x he hx hmt hms
        rw [← hle] at hc
        revert hc
        cases σ (p e) x <;> cases σ (q e) x <;> cases l (p e) <;> cases l (q e) <;> decide

/-- L2b (WSC-08 with WSC-09). On a declared nerve with constant overlap differences `c`,
glue fails exactly when the nerve carries a separator for `c`. -/
theorem gauge_glue_fails_iff_nerve_separator (C : SeatCover) (σ : Nat → Nat → Bool)
    (nE : Nat) (p q : Nat → Nat) (c : Vec)
    (hedges : NerveEdges C nE p q) (hconst : OverlapConstant C σ nE p q c) :
    ¬ GaugeGlues C σ ↔ ∃ z, IsSeparator (graphBoard C.nS nE p q) c z := by
  rw [gauge_glues_iff_nerve_exact C σ nE p q c hedges hconst]
  constructor
  · exact separator_exists _ c
  · rintro ⟨z, hz⟩
    exact separator_not_exact _ c z hz

/-! ## L3: the transfer lemma, one direction -/

/-- L3 (WSC-10). If every instance edge lies inside some seat and every seat is locally
valid, a glue gives `d0 Λ = a`; so an instance separator forbids glue. The reverse
direction is false without a connectedness hypothesis
(`seat_no_glue_is_not_instance_obstruction`). -/
theorem separator_forbids_seat_glue (C : SeatCover) (σ : Nat → Nat → Bool)
    (nE : Nat) (u v : Nat → Nat) (a z : Vec)
    (hends : ∀ e, e < nE → u e < C.nX ∧ v e < C.nX ∧ u e ≠ v e)
    (hcover : ∀ e, e < nE → ∃ s, s < C.nS ∧ C.mem s (u e) = true ∧ C.mem s (v e) = true)
    (hvalid : ∀ s e, s < C.nS → e < nE → C.mem s (u e) = true → C.mem s (v e) = true →
      xor (σ s (u e)) (σ s (v e)) = a e)
    (hz : IsSeparator (graphBoard C.nX nE u v) a z) :
    ¬ GaugeGlues C σ := by
  rintro ⟨g, Λ, h⟩
  apply separator_not_exact _ a z hz
  refine ⟨Λ, ?_⟩
  intro e he
  obtain ⟨hu, hv, huv⟩ := hends e he
  obtain ⟨s, hs, hmu, hmv⟩ := hcover e he
  show apply (graphBoard C.nX nE u v).d0 C.nX Λ e = a e
  rw [graphBoard_apply C.nX nE u v Λ e hu hv huv, h s (u e) hs hu hmu, h s (v e) hs hv hmv,
    ← hvalid s e hs he hmu hmv]
  cases σ s (u e) <;> cases σ s (v e) <;> cases g s <;> rfl

/-! ## Countermodel: a seat no-glue is not an instance obstruction -/

/-- Seats `{0, 1}`, `{1, 2}`, `{0, 2}` on the points `0, 1, 2`. -/
def pathSeats : SeatCover :=
  ⟨3, 3, fun s x => match s, x with
    | 0, 0 => true | 0, 1 => true
    | 1, 1 => true | 1, 2 => true
    | 2, 0 => true | 2, 2 => true
    | _, _ => false⟩

/-- Seats 0 and 1 answer `0` everywhere; seat 2 answers `0` at point 0 and `1` at point 2. -/
def pathSigns (s x : Nat) : Bool := s == 2 && x == 2

/-- The path `0 - 1 - 2`: edge 0 is `0 - 1`, edge 1 is `1 - 2`. -/
def pathU (e : Nat) : Nat := e
def pathV (e : Nat) : Nat := e + 1

/-- The instance signs: `0` on both path edges. -/
def pathInstance : Vec := fun _ => false

theorem path_bounded_cases (s e : Nat) (hs : s < 3) (he : e < 2) :
    (s = 0 ∨ s = 1 ∨ s = 2) ∧ (e = 0 ∨ e = 1) :=
  ⟨by omega, by omega⟩

/-- Reverse direction refuted without connected contexts. The seats cover both path edges
and are locally valid for the instance; the instance is a coboundary (no instance
obstruction); yet the seats do not glue (their nerve cocycle `(0, 1, 0)` pairs to `1` with
the triangle). Seat 2's context `{0, 2}` holds no path edge, so it is not connected. -/
theorem seat_no_glue_is_not_instance_obstruction :
    (∀ e, e < 2 → pathU e < pathSeats.nX ∧ pathV e < pathSeats.nX ∧ pathU e ≠ pathV e) ∧
    (∀ e, e < 2 → ∃ s, s < pathSeats.nS ∧
      pathSeats.mem s (pathU e) = true ∧ pathSeats.mem s (pathV e) = true) ∧
    (∀ s e, s < pathSeats.nS → e < 2 → pathSeats.mem s (pathU e) = true →
      pathSeats.mem s (pathV e) = true →
      xor (pathSigns s (pathU e)) (pathSigns s (pathV e)) = pathInstance e) ∧
    GaugeExact (graphBoard pathSeats.nX 2 pathU pathV) pathInstance ∧
    ¬ GaugeGlues pathSeats pathSigns := by
  refine ⟨?_, ?_, ?_, ⟨fun _ => false, by decide⟩, ?_⟩
  · intro e he
    rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl <;> decide
  · intro e he
    rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
    · exact ⟨0, by decide, rfl, rfl⟩
    · exact ⟨1, by decide, rfl, rfl⟩
  · intro s e hs he
    obtain ⟨hs', he'⟩ := path_bounded_cases s e hs he
    rcases hs' with rfl | rfl | rfl <;> rcases he' with rfl | rfl <;> decide
  · rintro ⟨g, Λ, h⟩
    have h00 := h 0 0 (by decide) (by decide) rfl
    have h01 := h 0 1 (by decide) (by decide) rfl
    have h11 := h 1 1 (by decide) (by decide) rfl
    have h12 := h 1 2 (by decide) (by decide) rfl
    have h20 := h 2 0 (by decide) (by decide) rfl
    have h22 := h 2 2 (by decide) (by decide) rfl
    simp only [pathSigns] at h00 h01 h11 h12 h20 h22
    revert h00 h01 h11 h12 h20 h22
    cases Λ 0 <;> cases Λ 1 <;> cases Λ 2 <;> cases g 0 <;> cases g 1 <;> cases g 2 <;> decide

/-! ## Fixtures: twisted and untwisted three-seat covers -/

/-- Three seats on three points; seat `s` holds the points `s` and `s + 1 mod 3`. -/
def threeSeats : SeatCover :=
  ⟨3, 3, fun s x => match s, x with
    | 0, 0 => true | 0, 1 => true
    | 1, 1 => true | 1, 2 => true
    | 2, 2 => true | 2, 0 => true
    | _, _ => false⟩

/-- Nerve edges of `threeSeats`: `0 - 1`, `1 - 2`, `0 - 2`. -/
def tri0 (e : Nat) : Nat := match e with | 0 => 0 | 1 => 1 | _ => 0
def tri1 (e : Nat) : Nat := match e with | 0 => 1 | 1 => 2 | _ => 2

/-- Difference `1` on the edge `0 - 2` only. -/
def twist : Vec := fun e => e == 2

/-- The twisted signs: seat 2 flips its answer at point 0 only, so the overlap `{0}` of
seats 0 and 2 carries difference `1` and the other overlaps carry `0`. -/
def twistedSigns (s x : Nat) : Bool := s == 2 && x == 0

/-- Signs that are a gauge transform of the global section `Λ = (0, 1, 0)` with seat flips
`(1, 0, 1)`: nonzero, yet they glue. -/
def untwistedGlobal : Vec := fun x => x == 1
def untwistedFlips : Vec := fun s => s != 1
def untwistedSigns (s x : Nat) : Bool := xor (untwistedGlobal x) (untwistedFlips s)

/-- The twisted nerve cocycle has the all-ones separator (closed by `decide`). -/
theorem twisted_three_seat_nerve_separator :
    IsSeparator (graphBoard 3 3 tri0 tri1) twist (fun _ => true) := by
  decide

/-- The twisted cover does not glue, by L2b applied to the declared nerve. -/
theorem twisted_three_seat_cover_does_not_glue : ¬ GaugeGlues threeSeats twistedSigns := by
  have hedges : NerveEdges threeSeats 3 tri0 tri1 := by
    refine ⟨?_, ?_⟩
    · intro e he
      rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl
      · exact ⟨by decide, by decide, by decide, 1, by decide, rfl, rfl⟩
      · exact ⟨by decide, by decide, by decide, 2, by decide, rfl, rfl⟩
      · exact ⟨by decide, by decide, by decide, 0, by decide, rfl, rfl⟩
    · intro s t x hs ht hst hx hms hmt
      have hs3 : s < 3 := hs
      have ht3 : t < 3 := ht
      have hx3 : x < 3 := hx
      rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hst
        | exact absurd hms Bool.noConfusion
        | exact absurd hmt Bool.noConfusion
        | exact ⟨0, by decide, Or.inl ⟨rfl, rfl⟩⟩
        | exact ⟨0, by decide, Or.inr ⟨rfl, rfl⟩⟩
        | exact ⟨1, by decide, Or.inl ⟨rfl, rfl⟩⟩
        | exact ⟨1, by decide, Or.inr ⟨rfl, rfl⟩⟩
        | exact ⟨2, by decide, Or.inl ⟨rfl, rfl⟩⟩
        | exact ⟨2, by decide, Or.inr ⟨rfl, rfl⟩⟩
  have hconst : OverlapConstant threeSeats twistedSigns 3 tri0 tri1 twist := by
    intro e x he hx hmp hmq
    have hx3 : x < 3 := hx
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl <;>
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl | rfl | rfl <;>
    first
      | exact absurd hmp Bool.noConfusion
      | exact absurd hmq Bool.noConfusion
      | rfl
  exact (gauge_glue_fails_iff_nerve_separator threeSeats twistedSigns 3 tri0 tri1 twist
    hedges hconst).mpr ⟨fun _ => true, twisted_three_seat_nerve_separator⟩

/-- The untwisted cover glues, with the explicit seat flips and global section. -/
theorem untwisted_three_seat_cover_glues : GaugeGlues threeSeats untwistedSigns := by
  refine ⟨untwistedFlips, untwistedGlobal, ?_⟩
  intro s x hs hx
  have hs3 : s < 3 := hs
  have hx3 : x < 3 := hx
  rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;>
  rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl | rfl | rfl <;>
  decide

end WitnessedDifference.SeatCoverGluing
