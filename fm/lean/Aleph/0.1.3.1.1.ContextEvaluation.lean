import Aleph.«0.1.3.0.1.DerivationBasic»

/-!
# Exhaustive evaluation of contexts on registered data

AuthorityEffect: None.

Context enumeration lists all well-formed contexts. The computed view
keeps the answer of each context in that order.
-/

set_option autoImplicit false

namespace Ignition

open Derivation

/-- The admissible slots over `n` data: a hole, or an admitted datum. -/
def slotOptions (n : Nat) : List (Option Nat) := none :: (List.range n).map some

theorem mem_slotOptions {n : Nat} {s : Option Nat} :
    s ∈ slotOptions n ↔ slotOk n s := by
  cases s with
  | none => simp [slotOptions, slotOk]
  | some x => simp [slotOptions, slotOk]

/-- All lists of a given length over a list of options. -/
def tuples {α : Type} (opts : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => opts.flatMap (fun o => (tuples opts n).map (fun l => o :: l))

theorem mem_tuples {α : Type} (opts : List α) :
    ∀ (n : Nat) (l : List α), l ∈ tuples opts n ↔ l.length = n ∧ ∀ x ∈ l, x ∈ opts
  | 0, l => by
      constructor
      · intro h
        have hl : l = [] := List.mem_singleton.mp h
        subst hl
        exact ⟨rfl, fun x hx => absurd hx List.not_mem_nil⟩
      · rintro ⟨hl, _⟩
        cases l with
        | nil => exact List.mem_singleton.mpr rfl
        | cons a t => exact absurd hl (Nat.succ_ne_zero _)
  | n + 1, l => by
      constructor
      · intro h
        have h' : l ∈ opts.flatMap (fun o => (tuples opts n).map (fun l => o :: l)) := h
        simp only [List.mem_flatMap, List.mem_map] at h'
        obtain ⟨o, ho, l', hl', rfl⟩ := h'
        obtain ⟨hlen, hall⟩ := (mem_tuples opts n l').mp hl'
        refine ⟨by show l'.length + 1 = n + 1; rw [hlen], ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ho
        · exact hall x hx
      · rintro ⟨hlen, hall⟩
        cases l with
        | nil => exact absurd hlen.symm (Nat.succ_ne_zero n)
        | cons o l' =>
            show o :: l' ∈ opts.flatMap (fun o => (tuples opts n).map (fun l => o :: l))
            simp only [List.mem_flatMap, List.mem_map]
            refine ⟨o, hall o List.mem_cons_self, l', ?_, rfl⟩
            exact (mem_tuples opts n l').mpr
              ⟨Nat.succ.inj hlen, fun x hx => hall x (List.mem_cons_of_mem _ hx)⟩

/-- The finite list of well-formed contexts of a regime. -/
def ctxList (r : Regime) : List Ctx :=
  (List.range r.forms.length).flatMap fun f =>
    ((tuples (slotOptions r.data) (r.forms.getD f 0)).filter
        (fun s => decide (none ∈ s))).map (fun s => ⟨f, s⟩)

theorem mem_ctxList {r : Regime} {c : Ctx} : c ∈ ctxList r ↔ wfCtx r c := by
  unfold ctxList wfCtx
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨f, hf, s, ⟨hs, hhole⟩, rfl⟩
    obtain ⟨hlen, hall⟩ := (mem_tuples _ _ s).mp hs
    exact ⟨hf, hlen, hhole, fun x hx => mem_slotOptions.mp (hall x hx)⟩
  · rintro ⟨hf, hlen, hhole, hok⟩
    exact ⟨c.form, hf, c.slots,
      ⟨(mem_tuples _ _ _).mpr ⟨hlen, fun x hx => mem_slotOptions.mpr (hok x hx)⟩, hhole⟩, rfl⟩

/-- The question asked by one context: is the plug derivable? -/
def question (r : Regime) (c : Ctx) : Nat → Nat :=
  fun d => if derivable r (plug c d) then 1 else 0

/-- The declared question family of a regime: one question per well-formed
context.  This is the profile presentation, as represented data. -/
def questions (r : Regime) : List (Nat → Nat) := (ctxList r).map (question r)

theorem question_eq_iff (r : Regime) (c : Ctx) (d d' : Nat) :
    question r c d = question r c d' ↔
      (derivable r (plug c d) ↔ derivable r (plug c d')) := by
  unfold question
  by_cases h1 : derivable r (plug c d) <;> by_cases h2 : derivable r (plug c d') <;>
    simp [h1, h2]

end Ignition

namespace OmegaCodex.Genesis.GenesisReadings

open Derivation

/-- Only the data registered in the regime enter a compiled column. -/
def contextColumn (r : Regime) (c : Ctx) : List Nat :=
  (List.range r.data).filter fun d => decide (derivable r (plug c d))

theorem mem_contextColumn (r : Regime) (c : Ctx) (d : Fin r.data) :
    d.val ∈ contextColumn r c ↔ derivable r (plug c d.val) := by
  simp [contextColumn, d.isLt]

def contextColumns (r : Regime) : List (List Nat) :=
  (Ignition.ctxList r).map (contextColumn r)

/-- An actual context separating the two registrations can be returned to the reader. -/
def separatingContext (r : Regime) (i j : Fin r.data) : Option Ctx :=
  (Ignition.ctxList r).find? fun c => decide (Ignition.question r c i.val ≠ Ignition.question r c j.val)

/-- The particular returned context is well formed and gives opposite verdicts. -/
theorem returned_context_sound {r : Regime} {i j : Fin r.data} {c : Ctx}
    (found : separatingContext r i j = some c) :
    wfCtx r c ∧ ¬ (derivable r (plug c i.val) ↔ derivable r (plug c j.val)) := by
  unfold separatingContext at found
  refine ⟨Ignition.mem_ctxList.mp (List.mem_of_find?_eq_some found), ?_⟩
  have split : decide (Ignition.question r c i.val ≠ Ignition.question r c j.val) = true :=
    List.find?_some (p := fun key => decide (Ignition.question r key i.val ≠ Ignition.question r key j.val)) found
  exact fun equiv => (of_decide_eq_true split) ((Ignition.question_eq_iff ..).mpr equiv)

theorem separatingContext_spec (r : Regime) (i j : Fin r.data) :
    (separatingContext r i j).isSome = true ↔ separable r i.val j.val := by
  cases found : separatingContext r i j with
  | some c => exact ⟨fun _ => ⟨c, returned_context_sound found⟩, fun _ => rfl⟩
  | none =>
    refine ⟨fun yes => Bool.noConfusion yes, ?_⟩
    rintro ⟨c, valid, split⟩
    unfold separatingContext at found
    have denied := List.find?_eq_none.mp found c (Ignition.mem_ctxList.mpr valid)
    exact (denied (decide_eq_true (fun eq => split ((Ignition.question_eq_iff ..).mp eq)))).elim

/-- The Boolean membership readings for the ordered context columns. -/
def contextView (r : Regime) (i : Fin r.data) : List Bool :=
  (contextColumns r).map fun column => column.contains i.val

theorem collapsed_iff_view (r : Regime) (i j : Fin r.data) :
    collapsed r i.val j.val ↔ contextView r i = contextView r j := by
  constructor
  · intro same
    apply List.map_inj_left.mpr
    intro column member
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp member
    have h := same c (Ignition.mem_ctxList.mp hc)
    exact Bool.eq_iff_iff.mpr
      ((List.contains_iff_mem).trans
        ((mem_contextColumn r c i).trans
          (h.trans ((mem_contextColumn r c j).symm.trans List.contains_iff_mem.symm))))
  · intro equal c hc
    have present : contextColumn r c ∈ contextColumns r :=
      List.mem_map.mpr ⟨c, Ignition.mem_ctxList.mpr hc, rfl⟩
    have h := List.map_inj_left.mp equal _ present
    exact (mem_contextColumn r c i).symm.trans
      (List.contains_iff_mem.symm.trans ((Bool.eq_iff_iff.mp h).trans
        (List.contains_iff_mem.trans (mem_contextColumn r c j))))

end OmegaCodex.Genesis.GenesisReadings

/-! ## Public theorem axiom census -/

#print axioms Ignition.mem_ctxList
#print axioms Ignition.mem_slotOptions
#print axioms Ignition.mem_tuples
#print axioms Ignition.question_eq_iff
#print axioms OmegaCodex.Genesis.GenesisReadings.collapsed_iff_view
#print axioms OmegaCodex.Genesis.GenesisReadings.mem_contextColumn
#print axioms OmegaCodex.Genesis.GenesisReadings.returned_context_sound
#print axioms OmegaCodex.Genesis.GenesisReadings.separatingContext_spec
