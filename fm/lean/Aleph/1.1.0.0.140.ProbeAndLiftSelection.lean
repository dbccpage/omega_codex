import Aleph.«1.2.0.0.53.ProfilePreorderBridge»
import WitnessedDifference.Descent
import Aleph.«1.1.0.0.171.TraceAndGluing»
import Contextuality.ContextualModels

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/ProbeAndLiftSelection.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


namespace WitnessedDifference.ProbeAndLiftSelection

open BridgeObligationReductions (step4Sheet step4Triv)
open TraceAndGluing (Lift window independentlyWritable independent_iff_disjoint independent_ten_slot_floor)
open OmegaCodex.ProfilePreorderAndGenerator (reflectIndex3 stick3Left)
open Aleph.Unpointed.LocalDifference (prNext sharedIsAlice pr_overlap_is_shared)

/-! A step in the C4 context cover preserves its designated shared setting.
The visible bit below is the parity of the two settings. -/

def keepsSharedSetting (c d : Bool × Bool) : Prop :=
  if sharedIsAlice c then d.1 = c.1 ∧ d.2 ≠ c.2 else d.2 = c.2 ∧ d.1 ≠ c.1

theorem shared_setting_determines_successor (c d : Bool × Bool) :
    keepsSharedSetting c d ↔ d = prNext c.1 c.2 := by
  constructor
  · rcases c with ⟨x,y⟩
    rcases d with ⟨u,v⟩
    cases x <;> cases y <;> cases u <;> cases v <;> simp [keepsSharedSetting, sharedIsAlice, prNext]
  · rintro rfl
    exact pr_overlap_is_shared c.1 c.2

/-- Any readout carrying the handoff changes both settings after two steps. -/
theorem handoff_changes_both_settings {State : Type} (f : State → State)
    (read : State → Bool × Bool) (handoff : ∀ s, keepsSharedSetting (read s) (read (f s))) (s : State) :
    read (f (f s)) = (!(read s).1, !(read s).2) := by
  have one (t : State) := (shared_setting_determines_successor _ _).mp (handoff t)
  rw [one (f s), one s]
  rfl

def settings (p : Bool × Bool) : Bool × Bool := (p.2, p.1 ^^ p.2)
def sheetCoordinates (c : Bool × Bool) : Bool × Bool := (c.1 ^^ c.2, c.1)

theorem setting_coordinates_inverse :
    (∀ p, sheetCoordinates (settings p) = p) ∧
    (∀ c, settings (sheetCoordinates c) = c) := by
  constructor <;> rintro ⟨x,y⟩ <;> cases x <;> cases y <;> rfl

def followsCover (f : Lift) : Prop := ∀ p, keepsSharedSetting (settings p) (settings (f p))

theorem cover_rule_selects_sheet (f : Lift) : followsCover f ↔ f = step4Sheet := by
  have atStep : ∀ p q, settings q = prNext (settings p).1 (settings p).2 ↔ q = step4Sheet p := by
    rintro ⟨x,y⟩ ⟨u,v⟩
    cases x <;> cases y <;> cases u <;> cases v <;> decide
  constructor
  · intro h
    exact funext fun p => (atStep p _).mp ((shared_setting_determines_successor _ _).mp (h p))
  · rintro rfl p
    exact (shared_setting_determines_successor _ _).mpr ((atStep p _).mpr rfl)

theorem trivial_keeps_one_setting_but_fails_cover :
    (∀ p, (settings (step4Triv p)).1 = (settings p).1 ∧
      (settings (step4Triv p)).2 ≠ (settings p).2) ∧ ¬ followsCover step4Triv := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨x,y⟩
    cases x <;> cases y <;> decide
  · have same := congrFun ((cover_rule_selects_sheet _).mp h) (true, false)
    exact (by decide : step4Triv (true, false) ≠ step4Sheet (true, false)) same

/-! A single board map must give the same reflected address to two readings
of a shared slot. The probe permutation specifies which probe is read back. -/

def reflectionDescends {n : Nat} (w : Fin 3 → Fin 3 → Fin n) (onProbe : Fin 3 → Fin 3) : Prop :=
  Descent.FactorsThrough (fun a : Fin 3 × Fin 3 => w a.1 a.2)
    (fun a => w (onProbe a.1) (reflectIndex3 a.2))

theorem six_cannot_reflect_each_named_probe : ¬ reflectionDescends window id := by
  rintro ⟨r, hr⟩
  have alias := TraceAndGluing.overlapping_allocation.2.2.2
  have collision := (hr (0, 1)).symm.trans ((congrArg r alias).trans (hr (1, 0)))
  exact (by decide : window 0 (reflectIndex3 1) ≠ window 1 (reflectIndex3 0)) collision

def reverseSix (i : Fin 6) : Fin 6 := if i = 5 then 5 else ⟨4 - i.val, by omega⟩

theorem six_can_reflect_with_probe_exchange :
    reflectionDescends window reflectIndex3 ∧ reverseSix 5 = 5 ∧
      ∀ i, reverseSix (reverseSix i) = i := by
  refine ⟨⟨reverseSix, ?_⟩, rfl, by decide⟩
  rintro ⟨p,t⟩
  revert p t
  decide

private theorem equality_of_reflected_windows {n : Nat} (w : Fin 3 → Fin 3 → Fin n)
    (straight : ∀ p t, (w p t).val = (w p 0).val + t.val)
    (starts : Function.Injective (fun p => w p 0))
    (reversal : reflectionDescends w id) {p q t u : Fin 3} (same : w p t = w q u) :
    p = q ∧ t = u := by
  obtain ⟨r, hr⟩ := reversal
  have flipped : w p (reflectIndex3 t) = w q (reflectIndex3 u) :=
    (hr (p, t)).symm.trans ((congrArg r same).trans (hr (q, u)))
  have before := congrArg Fin.val same
  have after := congrArg Fin.val flipped
  rw [straight p t, straight q u] at before
  rw [straight p (reflectIndex3 t), straight q (reflectIndex3 u)] at after
  change (w p 0).val + (2 - t.val) = (w q 0).val + (2 - u.val) at after
  have ht := t.isLt
  have hu := u.isLt
  have sameStart : (w p 0).val = (w q 0).val := by omega
  exact ⟨starts (Fin.ext sameStart), Fin.ext (by omega)⟩

/-- The nine probe addresses in row order. Address 9 is the anchor. -/
def address (p t : Fin 3) : Fin 10 := ⟨3 * p.val + t.val, by omega⟩

private theorem writes_of_separated_windows {n : Nat} (slots : Fin 10 → Fin n)
    (anchor : ∀ p t, slots (address p t) ≠ slots 9)
    (separate : ∀ {p q t u}, slots (address p t) = slots (address q u) → p = q ∧ t = u) :
    independentlyWritable slots ∧ 10 ≤ n := by
  have covers : ∀ i : Fin 10, i = 9 ∨ ∃ p t, i = address p t := by decide
  have writable := (independent_iff_disjoint slots).mpr (by
    intro i j same
    rcases covers i with rfl | ⟨p,t,rfl⟩ <;> rcases covers j with rfl | ⟨q,u,rfl⟩
    · rfl
    · exact (anchor _ _ same.symm).elim
    · exact (anchor _ _ same).elim
    · obtain ⟨rfl, rfl⟩ := separate same
      rfl)
  exact ⟨writable, independent_ten_slot_floor slots writable⟩

theorem named_reflection_forces_independent_writes {n : Nat} (slots : Fin 10 → Fin n)
    (straight : ∀ p t, (slots (address p t)).val = (slots (address p 0)).val + t.val)
    (starts : Function.Injective (fun p => slots (address p 0)))
    (anchor : ∀ p t, slots (address p t) ≠ slots 9)
    (reversal : reflectionDescends (fun p t => slots (address p t)) id) :
    independentlyWritable slots ∧ 10 ≤ n :=
  writes_of_separated_windows slots anchor (equality_of_reflected_windows _ straight starts reversal)

/-- One board on which every probe reads DER-25's same endpoint specimen. -/
def sharedEndpoint {n : Nat} (w : Fin 3 → Fin 3 → Fin n) : Prop :=
  Descent.FactorsThrough (fun a : Fin 3 × Fin 3 => w a.1 a.2) (fun a => stick3Left a.2)

theorem six_allows_each_endpoint_separately :
    (∀ p, ∃ b : Fin 6 → Bool, ∀ t, b (window p t) = stick3Left t) ∧ ¬ sharedEndpoint window := by
  constructor
  · intro p
    refine ⟨fun i => decide (i = window p 0), ?_⟩
    revert p
    decide
  · rintro ⟨b, hb⟩
    have alias := TraceAndGluing.overlapping_allocation.2.2.2
    have same := (hb (0, 1)).symm.trans ((congrArg b alias).trans (hb (1, 0)))
    exact (by decide : stick3Left 1 ≠ stick3Left 0) same

theorem shared_endpoint_forces_independent_writes {n : Nat} (slots : Fin 10 → Fin n)
    (straight : ∀ p t, (slots (address p t)).val = (slots (address p 0)).val + t.val)
    (starts : Function.Injective (fun p => slots (address p 0)))
    (anchor : ∀ p t, slots (address p t) ≠ slots 9)
    (display : sharedEndpoint (fun p t => slots (address p t))) :
    independentlyWritable slots ∧ 10 ≤ n := by
  let start (p : Fin 3) := (slots (address p 0)).val
  obtain ⟨board, read⟩ := display
  have gap (p q : Fin 3) (later : start p < start q) : start p + 2 < start q := by
    apply Nat.lt_of_not_ge
    intro overlap
    let v : Fin 3 := ⟨start q - start p, by omega⟩
    have same : slots (address p v) = slots (address q 0) := by
      apply Fin.ext
      rw [straight p v]
      change start p + (start q - start p) = start q
      omega
    have mark : stick3Left v = stick3Left 0 :=
      (read (p, v)).symm.trans ((congrArg board same).trans (read (q, 0)))
    have zero := (show ∀ t : Fin 3, stick3Left t = stick3Left 0 → t = 0 by decide) v mark
    have diff := congrArg Fin.val zero
    change start q - start p = 0 at diff
    omega
  apply writes_of_separated_windows slots anchor
  intro p q t u collision
  have equalPos := congrArg Fin.val collision
  rw [straight p t, straight q u] at equalPos
  change start p + t.val = start q + u.val at equalPos
  have ht := t.isLt
  have hu := u.isLt
  have equalStart : start p = start q := by
    rcases Nat.lt_trichotomy (start p) (start q) with lt | eq | gt
    · have := gap p q lt
      omega
    · exact eq
    · have := gap q p gt
      omega
  exact ⟨starts (Fin.ext equalStart), Fin.ext (by omega)⟩

theorem shared_endpoint_iff_independent_writes {n : Nat} (slots : Fin 10 → Fin n)
    (straight : ∀ p t, (slots (address p t)).val = (slots (address p 0)).val + t.val)
    (starts : Function.Injective (fun p => slots (address p 0)))
    (anchor : ∀ p t, slots (address p t) ≠ slots 9) :
    sharedEndpoint (fun p t => slots (address p t)) ↔ independentlyWritable slots := by
  refine ⟨fun h => (shared_endpoint_forces_independent_writes slots straight starts anchor h).1, ?_⟩
  intro writable
  obtain ⟨board, read⟩ := writable (fun i => decide (i.val % 3 = 0))
  refine ⟨board, ?_⟩
  rintro ⟨p,t⟩
  have labels : ∀ p t, decide ((address p t).val % 3 = 0) = stick3Left t := by decide
  exact (read (address p t)).trans (labels p t)

def reverseTen (i : Fin 10) : Fin 10 :=
  if h : i.val < 9 then ⟨3 * (i.val / 3) + (2 - i.val % 3), by omega⟩ else 9

theorem ten_attains_both_board_tasks :
    reflectionDescends address id ∧ reverseTen 9 = 9 ∧
      (∀ i, reverseTen (reverseTen i) = i) ∧ sharedEndpoint address ∧
      independentlyWritable (id : Fin 10 → Fin 10) := by
  refine ⟨⟨reverseTen, ?_⟩, rfl, by decide, ⟨fun i => decide (i.val % 3 = 0), ?_⟩,
    (independent_iff_disjoint id).mpr (fun _ _ h => h)⟩
  all_goals rintro ⟨p,t⟩; revert p t; decide

theorem lift_and_board_controls :
    (followsCover step4Sheet ∧ ¬ sharedEndpoint window ∧ ¬ reflectionDescends window id) ∧
    (¬ followsCover step4Triv ∧ sharedEndpoint address ∧ reflectionDescends address id) :=
  ⟨⟨(cover_rule_selects_sheet _).mpr rfl, six_allows_each_endpoint_separately.2,
      six_cannot_reflect_each_named_probe⟩,
    ⟨trivial_keeps_one_setting_but_fails_cover.2, ten_attains_both_board_tasks.2.2.2.1,
      ten_attains_both_board_tasks.1⟩⟩

/-- Three triples with distinct endpoints and one shared middle, on eight slots including anchor 7. -/
def sharedMiddle (p t : Fin 3) : Fin 8 :=
  if t = 1 then 0 else if t = 0 then ⟨2 * p.val + 1, by omega⟩ else ⟨2 * p.val + 2, by omega⟩

theorem nonconsecutive_triples_pass_both_board_tasks :
    (∀ p t u, sharedMiddle p t = sharedMiddle p u → t = u) ∧
    (∀ p q, sharedMiddle p 0 = sharedMiddle q 0 → p = q) ∧
    (∀ p t, sharedMiddle p t ≠ 7) ∧ sharedMiddle 0 1 = sharedMiddle 1 1 ∧
    sharedEndpoint sharedMiddle ∧ reflectionDescends sharedMiddle id := by
  let exchange (i : Fin 8) : Fin 8 := ([0,2,1,4,3,6,5,7] : List (Fin 8))[i.val]'i.isLt
  refine ⟨by decide, by decide, by decide, rfl, ⟨fun i => decide (i = 1 ∨ i = 3 ∨ i = 5), ?_⟩,
    ⟨exchange, ?_⟩⟩
  all_goals rintro ⟨p,t⟩; revert p t; decide

#print axioms shared_setting_determines_successor
#print axioms handoff_changes_both_settings
#print axioms setting_coordinates_inverse
#print axioms cover_rule_selects_sheet
#print axioms trivial_keeps_one_setting_but_fails_cover
#print axioms six_cannot_reflect_each_named_probe
#print axioms six_can_reflect_with_probe_exchange
#print axioms named_reflection_forces_independent_writes
#print axioms six_allows_each_endpoint_separately
#print axioms shared_endpoint_forces_independent_writes
#print axioms shared_endpoint_iff_independent_writes
#print axioms ten_attains_both_board_tasks
#print axioms lift_and_board_controls
#print axioms nonconsecutive_triples_pass_both_board_tasks

end WitnessedDifference.ProbeAndLiftSelection
