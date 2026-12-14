/- OWE-08 bounded advance. AuthorityEffect: None.
   Owners already proved (DER-16040, DER-56, DER-25, follow-up
   ProbeAndLiftSelection): trace indistinguishability, 6-slot overlap,
   independent writes iff injectivity, 10-slot floor, C4 selection,
   joint-specimen forcing. This file does NOT re-claim those as new
   owners; it reconstructs the concrete countermodels standalone
   (repo checkout unavailable, GitHub 429) and proves the new
   corner-square necessity / axis-separation / weakest-forcing
   characterization of the exact extra Terms still owed. -/
namespace Owe08

abbrev Lift := Bool × Bool → Bool × Bool
abbrev Slot := Fin 10 → Nat

def sheet : Lift := fun s => (!s.1, if s.1 then !s.2 else s.2)
def triv  : Lift := fun s => (!s.1, s.2)

def iter (f : Lift) : Nat → Bool × Bool → Bool × Bool
  | 0, s => s
  | n + 1, s => f (iter f n s)

def trace (f : Lift) (s : Bool × Bool) (n : Nat) : Bool := (iter f n s).1
def Irrefl2 (f : Lift) : Prop := ∀ s, iter f 2 s ≠ s
def Intertwines (f : Lift) : Prop := ∀ s, (f s).1 = !s.1

theorem intertwines_sheet : Intertwines sheet := fun _ => rfl
theorem intertwines_triv : Intertwines triv := fun _ => rfl

/-- Reconstruction of DER-16040's trace equality (owner: no_trace_classifier). -/
theorem trace_sheet_eq_triv : ∀ s n, trace sheet s n = trace triv s n := by
  intro s n; induction n with
  | zero => rfl
  | succ n ih =>
    show (sheet (iter sheet n s)).1 = (triv (iter triv n s)).1
    simp only [sheet, triv]
    have ih' : (iter sheet n s).1 = (iter triv n s).1 := ih
    rw [ih']

theorem irrefl2_sheet : Irrefl2 sheet := by
  intro s; cases s with | mk a b => cases a <;> cases b <;> decide
theorem not_irrefl2_triv : ¬ Irrefl2 triv := fun h => h (false, false) rfl

/-- No predicate of the visible trace alone classifies Irrefl2.
    (General factorisation form; concrete owner DER-16040.) -/
theorem no_trace_classifier
    (P : (Bool × Bool → Nat → Bool) → Prop)
    (h : ∀ f, Intertwines f → (P (trace f) ↔ Irrefl2 f)) : False := by
  have htr : trace sheet = trace triv :=
    funext fun s => funext fun n => trace_sheet_eq_triv s n
  have hP : P (trace triv) := by
    rw [← htr]; exact (h sheet intertwines_sheet).mpr irrefl2_sheet
  exact not_irrefl2_triv ((h triv intertwines_triv).mp hP)

/-! ## Slots: 6-slot overlap vs 10-slot identity -/

def slot6 : Slot := fun i => [0,1,2,1,2,3,2,3,4,5].getD i.val 0
def slot10 : Slot := fun i => i.val
def addr (p t : Fin 3) : Fin 10 := ⟨3 * p.val + t.val, by have := p.isLt; have := t.isLt; omega⟩
def anchor : Fin 10 := ⟨9, by omega⟩

/-- Local probe data, computable form. -/
def localCheck (slot : Slot) : Bool :=
  ((List.finRange 3).all fun p => (List.finRange 3).all fun t =>
    (List.finRange 3).all fun u =>
      !(decide (slot (addr p t) = slot (addr p u))) || decide (t = u)) &&
  ((List.finRange 3).all fun p => (List.finRange 3).all fun q =>
      !(decide (slot (addr p ⟨0, by omega⟩) = slot (addr q ⟨0, by omega⟩))) || decide (p = q)) &&
  ((List.finRange 3).all fun p => (List.finRange 3).all fun t =>
      !(decide (slot (addr p t) = slot anchor)))
def Local (slot : Slot) : Prop := localCheck slot = true

theorem local_slot6 : Local slot6 := rfl
theorem local_slot10 : Local slot10 := rfl
theorem slot6_bounded : ∀ i, slot6 i < 6 := by decide
theorem not_injective_slot6 : ¬ Function.Injective slot6 := by
  intro h
  have h1 : slot6 ⟨1, by omega⟩ = slot6 ⟨3, by omega⟩ := by decide
  have := h h1; simp at this
theorem injective_slot10 : Function.Injective slot10 := fun _a _b h => Fin.ext h

/-- Independent writes, no-conflict form: every Boolean labelling is
    compatible with the slot assignment. (Board-existence form is
    DER-16040's independent_iff_disjoint; here the equivalence with
    injectivity is proved constructively without choice.) -/
def Independent (slot : Slot) : Prop :=
  ∀ (w : Fin 10 → Bool) (i j : Fin 10), slot i = slot j → w i = w j

theorem independent_iff_injective (slot : Slot) :
    Independent slot ↔ Function.Injective slot := by
  constructor
  · intro h i j hij
    by_cases hne : i = j
    · exact hne
    · exfalso
      have hw := h (fun k => decide (k = i)) i j hij
      simp at hw; exact hne hw.symm
  · intro h w i j hij; rw [h hij]

/-- Constructive pigeonhole for Nat lists (avoids Classical.choice
    in List.Nodup.length_le_of_subset). -/
theorem nodup_all_eq_length_le_one {l : List Nat} {n : Nat}
    (hnd : l.Nodup) (hall : ∀ x ∈ l, x = n) : l.length ≤ 1 := by
  cases l with
  | nil => simp
  | cons a t =>
    cases t with
    | nil => simp
    | cons b t =>
      exfalso
      have ha : a = n := hall a (by simp)
      have hb : b = n := hall b (by simp)
      have h := hnd; simp [List.Nodup] at h
      exact h.1.1 (by rw [ha, hb])

theorem length_filter_partition (l : List Nat) (n : Nat) :
    l.length = (l.filter (fun x => x < n)).length +
      (l.filter (fun x => !(x < n))).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases ha : a < n <;> simp [ha, ih] <;> omega

theorem nodup_nat_bound : ∀ (n : Nat) (l : List Nat),
    l.Nodup → (∀ x ∈ l, x < n) → l.length ≤ n := by
  intro n; induction n with
  | zero =>
    intro l _ hall
    cases l with
    | nil => simp
    | cons a t => exact absurd (hall a (by simp)) (by omega)
  | succ n ih =>
    intro l hnd hall
    have h1 := ih (l.filter (fun x => x < n)) (hnd.filter _)
      (fun x hx => by
        have h2 := (List.mem_filter.mp hx).2
        simpa using h2)
    have h2 : (l.filter (fun x => !(x < n))).length ≤ 1 :=
      nodup_all_eq_length_le_one (n := n) (hnd.filter _) (fun x hx => by
        have hmem := (List.mem_filter.mp hx).1
        have hge := (List.mem_filter.mp hx).2
        have hlt := hall x hmem
        simp at hge; omega)
    have hpart := length_filter_partition l n
    omega

/-- Ten-slot floor: an injective assignment into Fin n needs n ≥ 10.
    (Owner DER-16040 independent_ten_slot_floor; reconstruction.) -/
theorem ten_slot_floor {n : Nat} (slot : Fin 10 → Fin n)
    (h : Function.Injective slot) : 10 ≤ n := by
  have hnd : ((List.finRange 10).map (fun i => (slot i).val)).Nodup :=
    List.Pairwise.map _ (fun a b hab heq =>
      hab (h (Fin.ext heq))) (List.nodup_finRange 10)
  have hbound := nodup_nat_bound n _ hnd (fun x hx => by
    simp at hx; obtain ⟨i, _, rfl⟩ := hx; exact (slot i).isLt)
  simpa using hbound

/-! ## C4 handoff: a concrete non-circular sufficient Term on the lift axis
    (owner: follow-up ProbeAndLiftSelection followsCover; reconstruction). -/

def coverStep : Bool × Bool → Bool × Bool := fun p => (p.2, !p.1)
/-- Setting coordinates: sheet bit x, second setting y = visible XOR sheet. -/
def toSettings (s : Bool × Bool) : Bool × Bool := (s.2, xor s.1 s.2)

theorem sheet_follows_cover :
    ∀ s, toSettings (sheet s) = coverStep (toSettings s) := by
  intro s; cases s with | mk a b => cases a <;> cases b <;> rfl
theorem triv_not_follows_cover :
    ¬ ∀ s, toSettings (triv s) = coverStep (toSettings s) :=
  fun h => by have h1 := h (true, false); simp [toSettings, triv, coverStep] at h1

/-- Any lift following the C4 handoff in setting coordinates is
    two-step irreflexive: two handoffs send (x,y) to (!x,!y), and
    toSettings is injective (it is its own inverse up to swap; here
    checked directly on the four states after unfolding the rule). -/
theorem follows_cover_irrefl2 (f : Lift)
    (h : ∀ s, toSettings (f s) = coverStep (toSettings s)) : Irrefl2 f := by
  intro s hs
  have h2 : toSettings (f (f s)) =
      (!(toSettings s).1, !(toSettings s).2) := by
    rw [h (f s), h s]; rfl
  have h3 : toSettings (f (f s)) = toSettings s := by
    have : iter f 2 s = f (f s) := rfl
    rw [← this, hs]
  rw [h2] at h3
  cases s with
  | mk a b => cases a <;> cases b <;> simp [toSettings] at h3

/-! ## NEW: corner-square necessity and exact extra Terms -/

/-- Original terms available before any endogenous forcing:
    base intertwining (visible counterpart law) + local probe data. -/
def Original (f : Lift) (slot : Slot) : Prop := Intertwines f ∧ Local slot

theorem original_corners :
    Original sheet slot10 ∧ Original sheet slot6 ∧
    Original triv slot10 ∧ Original triv slot6 :=
  ⟨⟨intertwines_sheet, local_slot10⟩, ⟨intertwines_sheet, local_slot6⟩,
   ⟨intertwines_triv, local_slot10⟩, ⟨intertwines_triv, local_slot6⟩⟩

/-- A forcing Term: extra predicate E which, with Original, yields both
    conclusions (hidden irreflexivity and slot injectivity). -/
def Forces (E : Lift → Slot → Prop) : Prop :=
  ∀ f slot, Original f slot → E f slot → Irrefl2 f ∧ Function.Injective slot

/-- NECESSITY (exact on the corner square): any forcing Term that is
    non-vacuous at the good corner must fail at all three bad corners.
    Hence it must separate sheet from triv AND slot10 from slot6;
    no Term constant on either axis, and no Term factoring through
    (visible trace, local-probe truth), can force both conclusions. -/
theorem forcing_must_separate_both_axes (E : Lift → Slot → Prop)
    (hE : Forces E) :
    ¬ E triv slot10 ∧ ¬ E sheet slot6 ∧ ¬ E triv slot6 := by
  obtain ⟨o1, o2, o3, o4⟩ := original_corners
  refine ⟨fun h => not_irrefl2_triv (hE triv slot10 o3 h).1,
          fun h => not_injective_slot6 (hE sheet slot6 o2 h).2,
          fun h => not_irrefl2_triv (hE triv slot6 o4 h).1⟩

/-- Lift-axis-only Terms cannot force allocation. -/
theorem lift_only_cannot_force (E : Lift → Prop) (hgood : E sheet) :
    ¬ Forces (fun f _ => E f) := by
  intro hE
  exact not_injective_slot6
    (hE sheet slot6 original_corners.2.1 hgood).2

/-- Slot-axis-only Terms cannot force the hidden distinction. -/
theorem slot_only_cannot_force (E : Slot → Prop) (hgood : E slot10) :
    ¬ Forces (fun _ slot => E slot) := by
  intro hE
  exact not_irrefl2_triv
    (hE triv slot10 original_corners.2.2.1 hgood).1

/-- Terms factoring through the visible trace and the local-probe
    summary cannot force either conclusion. -/
theorem trace_local_factor_cannot_force
    (G : (Bool × Bool → Nat → Bool) → Bool → Prop)
    (hgood : G (trace sheet) true) :
    ¬ Forces (fun f slot => G (trace f) (localCheck slot)) := by
  intro hE
  have htr : trace triv = trace sheet :=
    funext fun s => funext fun n => (trace_sheet_eq_triv s n).symm
  have hloc : localCheck slot10 = true := rfl
  exact not_irrefl2_triv
    (hE triv slot10 original_corners.2.2.1 (by show G (trace triv) (localCheck slot10); rw [htr, hloc]; exact hgood)).1

/-- WEAKEST forcing Term: E₀ = Irrefl2 ∧ Injective is itself forcing,
    and every forcing Term implies E₀ on Original inputs. So the
    abstractly weakest extra Term is the conclusion pair itself;
    endogenous content cannot be a weaker abstract predicate — it
    must be a non-circular rule (e.g. C4 handoff on the lift axis,
    independent writes / joint specimen on the slot axis) whose
    upstream provenance supplies the two separations above. -/
theorem weakest_forcing :
    Forces (fun f slot => Irrefl2 f ∧ Function.Injective slot) ∧
    ∀ E, Forces E → ∀ f slot, Original f slot → E f slot →
      Irrefl2 f ∧ Function.Injective slot :=
  ⟨fun _ _ _ h => h, fun _ hE => hE⟩

/-- SUFFICIENCY of the two concrete axis Terms, jointly:
    C4 handoff (lift axis) + independent writes (slot axis) force
    both conclusions, with no appeal to trace or overlap. -/
theorem c4_and_independent_force :
    Forces (fun f slot =>
      (∀ s, toSettings (f s) = coverStep (toSettings s)) ∧ Independent slot) := by
  intro f slot _ h
  exact ⟨follows_cover_irrefl2 f h.1, (independent_iff_injective slot).mp h.2⟩

/-- Each concrete axis Term alone is insufficient (controls):
    C4 holds at (sheet, slot6) where injectivity fails;
    independent writes hold at (triv, slot10) where irreflexivity fails. -/
theorem axis_terms_individually_insufficient :
    (∀ s, toSettings (sheet s) = coverStep (toSettings s)) ∧
      ¬ Function.Injective slot6 ∧
    Independent slot10 ∧ ¬ Irrefl2 triv :=
  ⟨sheet_follows_cover, not_injective_slot6,
   (independent_iff_injective slot10).mpr injective_slot10, not_irrefl2_triv⟩

/-- Period form: sheet has exact period 4 at every state, triv period 2.
    (Owner DER-25 period_four_iff_sheet_flip_holonomy; concrete check.) -/
theorem sheet_period_four : ∀ s, iter sheet 4 s = s ∧ iter sheet 2 s ≠ s := by
  intro s; cases s with | mk a b => cases a <;> cases b <;> decide
theorem triv_period_two : ∀ s, iter triv 2 s = s := by
  intro s; cases s with | mk a b => cases a <;> cases b <;> rfl

end Owe08

#print axioms Owe08.no_trace_classifier
#print axioms Owe08.independent_iff_injective
#print axioms Owe08.ten_slot_floor
#print axioms Owe08.follows_cover_irrefl2
#print axioms Owe08.forcing_must_separate_both_axes
#print axioms Owe08.lift_only_cannot_force
#print axioms Owe08.slot_only_cannot_force
#print axioms Owe08.trace_local_factor_cannot_force
#print axioms Owe08.weakest_forcing
#print axioms Owe08.c4_and_independent_force
#print axioms Owe08.axis_terms_individually_insufficient
