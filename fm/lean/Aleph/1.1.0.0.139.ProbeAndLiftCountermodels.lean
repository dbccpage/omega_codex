import Aleph.«1.1.0.0.140.ProbeAndLiftSelection»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/ProbeAndLiftCountermodels.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


namespace WitnessedDifference.ProbeAndLiftCountermodels

open ProbeAndLiftSelection (keepsSharedSetting handoff_changes_both_settings settings
  followsCover sharedEndpoint address)
open BridgeObligationReductions (step4Triv step4Sheet)
open OmegaCodex.ProfilePreorderAndGenerator (IntertwinesCounterpart Stick3 Stick10
  stick3Left reflectIndex3 reflectIndex10 reflect10)
open Aleph.Unpointed.LocalDifference (prCover prSupport)

/-! N05–N20. Extend the actual partner operation to two sheets, without
selecting an endpoint or using the name of either sheet. -/

def split (p : Aleph.Unpointed.Unpointed) (s : p.H × Bool) : p.H × Bool := (p.ends.swap s.1, s.2)

theorem split_commutes_with_maps {p q : Aleph.Unpointed.Unpointed} (m : Aleph.Unpointed.Map p q)
    (s : p.H × Bool) :
    Prod.map m.f id (split p s) = split q (Prod.map m.f id s) :=
  Prod.ext (m.commutes s.1) rfl

/-- With visible parity, changing visible partner is equivalent to retaining
exactly one of the settings. Either setting may be the one retained. -/
theorem visible_flip_iff_one_shared_setting : ∀ p q : Bool × Bool,
    q.1 = !p.1 ↔
      ((settings q).1 = (settings p).1 ∧ (settings q).2 ≠ (settings p).2) ∨
      ((settings q).2 = (settings p).2 ∧ (settings q).1 ≠ (settings p).1) := by
  rintro ⟨b, s⟩ ⟨c, t⟩
  cases b <;> cases s <;> cases c <;> cases t <;> decide

/-- A single two-step return already obstructs every readout into the directed C4 cover. -/
theorem two_step_return_excludes_directed_handoff {State : Type} (f : State → State)
    (s : State) (returns : f (f s) = s) :
    ¬ ∃ read : State → Bool × Bool, ∀ t, keepsSharedSetting (read t) (read (f t)) := by
  rintro ⟨read, handoff⟩
  have twice := handoff_changes_both_settings f read handoff s
  rw [returns] at twice
  have eq := congrArg Prod.fst twice
  change (read s).1 = !(read s).1 at eq
  cases h : (read s).1 <;> simp [h] at eq

theorem split_lift_over_primitive_pair (p : Aleph.Unpointed.Unpointed) :
    (∀ s, (split p s).1 = p.ends.swap s.1 ∧ split p s ≠ s ∧ split p (split p s) = s) ∧
    ¬ ∃ read : p.H × Bool → Bool × Bool,
      ∀ s, keepsSharedSetting (read s) (read (split p s)) := by
  have closes (s : p.H × Bool) : split p (split p s) = s := Prod.ext (p.ends.invol s.1) rfl
  refine ⟨fun s => ⟨rfl, fun e => p.ends.free s.1 (congrArg Prod.fst e), closes s⟩, ?_⟩
  obtain ⟨a, _⟩ := p.ends.oneOrbit
  exact two_step_return_excludes_directed_handoff (split p) (a, false) (closes _)

/-- Each split step uses a real C4 overlap. Both restrictions even agree at
every local outcome on that overlap, in either direction of travel. -/
theorem split_uses_supported_cover_edges (p : Bool × Bool) :
    ∃ o : prCover.Overlap,
      ((prCover.left o = settings p ∧ prCover.right o = settings (step4Triv p)) ∨
       (prCover.right o = settings p ∧ prCover.left o = settings (step4Triv p))) ∧
      ∀ a : Bool, (prSupport.restrictLeft o).f a = (prSupport.restrictRight o).f a := by
  refine ⟨(p.2, p.2), ?_⟩
  rcases p with ⟨b,s⟩
  constructor
  · cases b <;> cases s <;> first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
  · intro a
    cases s <;> rfl

theorem split_matches_original_trace :
    IntertwinesCounterpart step4Triv ∧
    (∀ p n, TraceAndGluing.trace step4Triv p n = TraceAndGluing.trace step4Sheet p n) ∧
    ¬ followsCover step4Triv := by
  refine ⟨fun _ => rfl, fun p n => ?_, ProbeAndLiftSelection.trivial_keeps_one_setting_but_fails_cover.2⟩
  exact (BridgeObligationReductions.base_projection_indistinguishable_across_all_16_lifts
    false false false false n p).2.symm

/-! N18–N19. Use the original ten-slot board and its physical reversal.
At one end the three windows start at 0, 1 and 2. Their views from the
other end are transported by the original three- and ten-slot reversals. -/

def probe (p t : Fin 3) : Fin 10 := ⟨p.val + t.val, by omega⟩

def oppositeProbe (p t : Fin 3) : Fin 10 := reflectIndex10 (probe p (reflectIndex3 t))

theorem rail_reflection_transports_readings (board : Stick10) (p t : Fin 3) :
    reflect10 board (oppositeProbe p t) = board (probe p (reflectIndex3 t)) :=
  congrArg board (OmegaCodex.ProfilePreorderAndGenerator.reflectIndex10_involutive _)

theorem rail_has_distinct_starts_and_anchor :
    (∀ p t u, probe p t = probe p u → t = u) ∧
    (∀ p q, probe p 0 = probe q 0 → p = q) ∧
    (∀ p t, probe p t ≠ 5) ∧ (∀ p t, oppositeProbe p t ≠ reflectIndex10 5) := by decide

/-- Any local pattern has a board at the specified probe, with either anchor value. -/
theorem each_probe_can_read_any_pattern (p : Fin 3) (pattern : Stick3) (anchor : Bool) :
    ∃ board : Stick10, board 5 = anchor ∧ ∀ t, board (probe p t) = pattern t := by
  let offset (i : Fin 10) : Fin 3 := ⟨(i.val - p.val) % 3, Nat.mod_lt _ (by decide)⟩
  have recovers (t : Fin 3) : offset (probe p t) = t := by
    apply Fin.ext
    change (p.val + t.val - p.val) % 3 = t.val
    rw [Nat.add_sub_cancel_left, Nat.mod_eq_of_lt t.isLt]
  refine ⟨fun i => if i = 5 then anchor else pattern (offset i), if_pos rfl, fun t => ?_⟩
  exact (if_neg (rail_has_distinct_starts_and_anchor.2.2.1 p t)).trans (congrArg pattern (recovers t))

abbrev Reading := Bool × Fin 3 × Fin 3

def position (r : Reading) : Fin 10 :=
  if r.1 then oppositeProbe r.2.1 r.2.2 else probe r.2.1 r.2.2

private def readingAt (i : Fin 10) : Reading :=
  ([(false,0,0),(false,0,1),(false,0,2),(false,1,2),(false,2,2),
    (true,2,0),(true,1,0),(true,0,0),(true,0,1),(true,0,2)] : List Reading)[i.val]'i.isLt

private theorem covers_rail : ∀ i, position (readingAt i) = i := by decide

/-- On both charts together every physical slot is covered. Every family that
agrees on shared slots glues uniquely, for any type of recorded values. -/
theorem rail_unique_glue_iff_agreement {Value : Type} (records : Reading → Value) :
    (∃ board : Fin 10 → Value, (∀ r, board (position r) = records r) ∧
      ∀ other : Fin 10 → Value, (∀ r, other (position r) = records r) → other = board) ↔
      Descent.FiberConstant position records := by
  have iffGlue := Descent.function_descends_iff_fiber_constant position records readingAt covers_rail
  constructor
  · rintro ⟨board, reads, _⟩
    exact iffGlue.mp ⟨board, reads⟩
  · intro agree
    obtain ⟨board, reads⟩ := iffGlue.mpr agree
    exact ⟨board, reads, fun other h => Descent.factor_unique_of_surjective position records
      (fun i => ⟨readingAt i, covers_rail i⟩) other board h reads⟩

/-- Repeating a triple in all three left windows is possible exactly for a
constant triple. Slot 1 identifies its first two bits and slot 2 its last two. -/
theorem same_triple_iff_constant (pattern : Stick3) :
    (∃ board : Stick10, ∀ p t, board (probe p t) = pattern t) ↔
      ∀ t, pattern t = pattern 0 := by
  constructor
  · rintro ⟨board, reads⟩ t
    have one : pattern 1 = pattern 0 := (reads 0 1).symm.trans (reads 1 0)
    have two : pattern 2 = pattern 1 := (reads 0 2).symm.trans (reads 1 1)
    have cases3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases cases3 t with rfl | rfl | rfl
    · rfl
    · exact one
    · exact two.trans one
  · intro constant
    exact ⟨fun _ => pattern 0, fun _ t => (constant t).symm⟩

theorem rail_cannot_show_three_endpoints : ¬ sharedEndpoint probe := by
  rintro ⟨board, reads⟩
  have constant := (same_triple_iff_constant stick3Left).mp ⟨board, fun p t => reads (p,t)⟩
  exact (by decide : stick3Left 1 ≠ stick3Left 0) (constant 1)

/-- On any finite Boolean board, the joint 100 exists exactly when no start
is also a middle or an end. Marking just the starts gives the board. -/
theorem shared_endpoint_iff_starts_avoid_zero_addresses {n : Nat} (w : Fin 3 → Fin 3 → Fin n) :
    sharedEndpoint w ↔ ∀ p q t, t ≠ 0 → w p 0 ≠ w q t := by
  have zeroAt : ∀ t : Fin 3, t ≠ 0 → stick3Left t = false := by decide
  constructor
  · rintro ⟨board, reads⟩ p q t off same
    have one : board (w p 0) = true := reads (p, 0)
    have zero : board (w q t) = false := (reads (q, t)).trans (zeroAt t off)
    exact Bool.noConfusion (one.symm.trans ((congrArg board same).trans zero))
  · intro separated
    let board (i : Fin n) := decide (∃ p : Fin 3, w p 0 = i)
    refine ⟨board, ?_⟩
    rintro ⟨q, t⟩
    by_cases atStart : t = 0
    · subst t
      exact decide_eq_true (show ∃ p : Fin 3, w p 0 = w q 0 from ⟨q, rfl⟩)
    · change board (w q t) = stick3Left t
      rw [zeroAt t atStart]
      apply decide_eq_false
      rintro ⟨p, same⟩
      exact separated p q t atStart same

/-- DER-25's single-stick sector also cannot supply a joint specimen at
distinct starts, even when the windows are disjoint. -/
theorem one_mark_cannot_supply_joint_endpoint {n : Nat} (w : Fin 3 → Fin 3 → Fin n)
    (starts : Function.Injective (fun p => w p 0)) (mark : Fin n) :
    ¬ ∀ p t, decide (w p t = mark) = stick3Left t := by
  intro reads
  have atStart (p : Fin 3) : w p 0 = mark := of_decide_eq_true (reads p 0)
  exact (by decide : (0 : Fin 3) ≠ 1) (starts ((atStart 0).trans (atStart 1).symm))

/-- A set of readings determines every Boolean board exactly when it reaches
every physical slot. A missing slot is distinguished by a single mark there. -/
theorem readings_determine_board_iff_cover {m n : Nat} (slots : Fin m → Fin n) :
    Function.Injective (fun board : Fin n → Bool => board ∘ slots) ↔ Function.Surjective slots := by
  constructor
  · intro determines v
    by_cases hit : ∃ r, slots r = v
    · exact hit
    · let single (i : Fin n) := decide (i = v)
      have same : single ∘ slots = (fun _ => false) ∘ slots :=
        funext fun r => decide_eq_false (fun e => hit ⟨r,e⟩)
      have clash := congrFun (determines same) v
      simp [single] at clash
  · intro covers first second same
    funext v
    obtain ⟨r, rfl⟩ := covers v
    exact congrFun same r

/-- Importing uniqueness for exactly these ten readings on the full ten-bit
board suffices, independently of the order or geometry of the probes. -/
theorem ten_determining_readings_force_writes (slots : Fin 10 → Fin 10)
    (determines : Function.Injective (fun board : Stick10 => board ∘ slots)) :
    TraceAndGluing.independentlyWritable slots ∧ sharedEndpoint (fun p t => slots (address p t)) := by
  have covers := (readings_determine_board_iff_cover slots).mp determines
  have injective : Function.Injective slots := by
    intro i j equal
    by_cases same : i = j
    · exact same
    · let rest := (List.finRange 10).filter (fun k => decide (k ≠ i))
      have nine : rest.length = 9 :=
        (show ∀ v : Fin 10, ((List.finRange 10).filter (fun k => decide (k ≠ v))).length = 9 by decide) i
      have remaining (v : Fin 10) : v ∈ rest.map slots := by
        obtain ⟨k, rfl⟩ := covers v
        by_cases removed : k = i
        · subst k
          exact List.mem_map.mpr ⟨j, List.mem_filter.mpr
            ⟨List.mem_finRange j, decide_eq_true (Ne.symm same)⟩, equal.symm⟩
        · exact List.mem_map.mpr ⟨k, List.mem_filter.mpr
            ⟨List.mem_finRange k, decide_eq_true removed⟩, rfl⟩
      have count := RungIso.length_le_of_nodup_sub (List.finRange 10) (rest.map slots)
        (List.nodup_finRange 10) (fun v _ => remaining v)
      simp [nine] at count
  have writable := (TraceAndGluing.independent_iff_disjoint slots).mpr injective
  obtain ⟨labels, endpoint⟩ := ProbeAndLiftSelection.ten_attains_both_board_tasks.2.2.2.1
  obtain ⟨board, reads⟩ := writable labels
  exact ⟨writable, board, fun a => (reads (address a.1 a.2)).trans (endpoint a)⟩

/-- The same ten roles cover the six-slot countermodel completely. -/
def sixRoles (r : Fin 10) : Fin 6 :=
  ([0,1,2,1,2,3,2,3,4,5] : List (Fin 6))[r.val]'r.isLt

theorem six_determined_with_no_joint_endpoint :
    (∀ p t, sixRoles (address p t) = TraceAndGluing.window p t) ∧ sixRoles 9 = 5 ∧
    Function.Injective (fun board : Fin 6 → Bool => board ∘ sixRoles) ∧
    ¬ sharedEndpoint TraceAndGluing.window := by
  refine ⟨by decide, rfl, (readings_determine_board_iff_cover sixRoles).mpr ?_,
    ProbeAndLiftSelection.six_allows_each_endpoint_separately.2⟩
  exact (by decide : ∀ v : Fin 6, ∃ r : Fin 10, sixRoles r = v)

/-- The same visible law and same physical board allow all four outcomes of
the two proposed tests, by choosing the step and probe placement independently. -/
theorem handoff_and_readout_vary_independently :
    (followsCover step4Sheet ∧ ¬ followsCover step4Triv) ∧
    (sharedEndpoint address ∧ ¬ sharedEndpoint probe) :=
  ⟨⟨(ProbeAndLiftSelection.cover_rule_selects_sheet _).mpr rfl, split_matches_original_trace.2.2⟩,
   ProbeAndLiftSelection.ten_attains_both_board_tasks.2.2.2.1, rail_cannot_show_three_endpoints⟩

/-! N17's one-object criterion can hold on this very rail. An observer of
board equality distinguishes the all-zero and all-one boards through reflection. -/

open FamilyClosureNaturality (PresIso Bij HSec HIsNatural)
open NaturalSectionHolonomy (eqObs mkPair oneObject section_iff_fixed_pair)
open OmegaCodex.ProfilePreorderAndGenerator (reflect10_involutive hamming10 reflResidual10)

local instance : DecidableEq Stick10 := fun b c =>
  decidable_of_iff (∀ i, b i = c i) ⟨funext, congrFun⟩

def railReflection : PresIso (eqObs Stick10) (eqObs Stick10) where
  car := ⟨reflect10, reflect10, fun b => funext (reflect10_involutive b),
    fun b => funext (reflect10_involutive b)⟩
  res := Bij.rfl' Bool
  delta_transport b c := by
    apply decide_eq_decide.mpr
    refine ⟨congrArg reflect10, fun h => ?_⟩
    exact (funext (reflect10_involutive b)).symm.trans
      ((congrArg reflect10 h).trans (funext (reflect10_involutive c)))
  zero_transport _ := Iff.rfl

theorem rail_natural_section_without_joint_endpoint :
    (∃ s : HSec (oneObject (eqObs Stick10) railReflection), HIsNatural _ s) ∧
    hamming10 (fun _ => false) (fun _ => true) = 10 ∧
    reflResidual10 (fun _ => false) (fun _ => true) = 10 ∧ ¬ sharedEndpoint probe := by
  refine ⟨(section_iff_fixed_pair _ _).mpr ?_, by decide, by decide, rail_cannot_show_three_endpoints⟩
  have distinct : (fun _ : Fin 10 => false) ≠ (fun _ => true) :=
    fun h => Bool.noConfusion (congrFun h 0)
  exact ⟨mkPair _ _ distinct, Subtype.ext rfl⟩

#print axioms split_commutes_with_maps
#print axioms visible_flip_iff_one_shared_setting
#print axioms two_step_return_excludes_directed_handoff
#print axioms split_lift_over_primitive_pair
#print axioms split_uses_supported_cover_edges
#print axioms split_matches_original_trace
#print axioms rail_reflection_transports_readings
#print axioms rail_has_distinct_starts_and_anchor
#print axioms each_probe_can_read_any_pattern
#print axioms rail_unique_glue_iff_agreement
#print axioms same_triple_iff_constant
#print axioms rail_cannot_show_three_endpoints
#print axioms shared_endpoint_iff_starts_avoid_zero_addresses
#print axioms one_mark_cannot_supply_joint_endpoint
#print axioms readings_determine_board_iff_cover
#print axioms ten_determining_readings_force_writes
#print axioms six_determined_with_no_joint_endpoint
#print axioms handoff_and_readout_vary_independently
#print axioms rail_natural_section_without_joint_endpoint

end WitnessedDifference.ProbeAndLiftCountermodels
