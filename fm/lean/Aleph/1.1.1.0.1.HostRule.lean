/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/Batch01/HostRule.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
`LGGR-C32`, `LGGR-C33`, and `LGGR-C34` on a finite hypothesis list.

The host accepts when every survivor passes, rejects when every survivor fails,
and defers on a mix. An empty survivor list is a model mismatch.
-/

namespace WitnessedDifference.LggrRecovery.Batch01.HostRule

inductive Decision where
  | accept
  | reject
  | defer
  | modelMismatch
  deriving DecidableEq

def survivesB (pred : Nat → Nat → Bool) (obs : List (Nat × Bool)) (h : Nat) : Bool :=
  obs.all fun cr => pred h cr.1 == cr.2

def alive (pred : Nat → Nat → Bool) (hyps : List Nat) (obs : List (Nat × Bool)) : List Nat :=
  hyps.filter (survivesB pred obs)

def host (pass : Nat → Bool) (live : List Nat) : Decision :=
  if live.length = 0 then .modelMismatch
  else
    let winners := (live.filter pass).length
    if winners = live.length then .accept
    else if winners = 0 then .reject
    else .defer

def verdictPairs (pass : Nat → Bool) (live : List Nat) : Nat :=
  let p := (live.filter pass).length
  p * (live.length - p)

theorem filter_false_of_nil {α : Type} (p : α → Bool) :
    ∀ l : List α, List.filter p l = [] → ∀ a, a ∈ l → p a = false := by
  intro l
  induction l with
  | nil =>
    intro _ a hmem
    cases hmem
  | cons b bs ih =>
    intro hnil a hmem
    cases hp : p b with
    | true =>
      unfold List.filter at hnil
      rw [hp] at hnil
      cases hnil
    | false =>
      have htail : List.filter p bs = [] := by
        unfold List.filter at hnil
        rw [hp] at hnil
        exact hnil
      cases hmem with
      | head => exact hp
      | tail _ h => exact ih htail a h

theorem filter_nil_of_false {α : Type} (p : α → Bool) :
    ∀ l : List α, (∀ a, a ∈ l → p a = false) → List.filter p l = [] := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons b bs ih =>
    intro h
    have hp : p b = false := h b List.mem_cons_self
    unfold List.filter
    rw [hp]
    exact ih (fun a ha => h a (List.mem_cons_of_mem b ha))

/-- `LGGR-C32`. Faithful observations are the true hypothesis's own predictions,
so that hypothesis survives. -/
theorem host_sound_in_model
    (pred : Nat → Nat → Bool) (pass : Nat → Bool) (hyps : List Nat) (obs : List (Nat × Bool))
    (truth : Nat) (hin : truth ∈ hyps)
    (hfaith : ∀ c r, (c, r) ∈ obs → pred truth c = r) :
    survivesB pred obs truth = true ∧
      truth ∈ alive pred hyps obs ∧
      (host pass (alive pred hyps obs) = .accept → pass truth = true) ∧
      (host pass (alive pred hyps obs) = .reject → pass truth = false) := by
  have hsurv : survivesB pred obs truth = true := by
    unfold survivesB
    induction obs with
    | nil => rfl
    | cons cr rest ih =>
      rw [List.all_cons, Bool.and_eq_true_iff]
      refine ⟨?_, ?_⟩
      · have hpred : pred truth cr.1 = cr.2 :=
          hfaith cr.1 cr.2 (List.mem_cons_self)
        rw [hpred]
        exact beq_self_eq_true _
      · exact ih (fun c r hmem => hfaith c r (List.mem_cons_of_mem cr hmem))
  have hlive : truth ∈ alive pred hyps obs := by
    simp only [alive, List.mem_filter, hin, hsurv]
    exact ⟨trivial, trivial⟩
  refine ⟨hsurv, hlive, ?_, ?_⟩
  · intro hacc
    have hpos : 0 < (alive pred hyps obs).length := List.length_pos_of_mem hlive
    have hne0 : (alive pred hyps obs).length ≠ 0 := by omega
    unfold host at hacc
    rw [if_neg hne0] at hacc
    by_cases hall : ((alive pred hyps obs).filter pass).length = (alive pred hyps obs).length
    · exact (List.length_filter_eq_length_iff.mp hall) truth hlive
    · rw [if_neg hall] at hacc
      by_cases hzero : ((alive pred hyps obs).filter pass).length = 0
      · rw [if_pos hzero] at hacc
        cases hacc
      · rw [if_neg hzero] at hacc
        cases hacc
  · intro hrej
    have hpos : 0 < (alive pred hyps obs).length := List.length_pos_of_mem hlive
    have hne0 : (alive pred hyps obs).length ≠ 0 := by omega
    unfold host at hrej
    rw [if_neg hne0] at hrej
    by_cases hall : ((alive pred hyps obs).filter pass).length = (alive pred hyps obs).length
    · rw [if_pos hall] at hrej
      cases hrej
    · rw [if_neg hall] at hrej
      by_cases hzero : ((alive pred hyps obs).filter pass).length = 0
      · rw [if_pos hzero] at hrej
        have hempty : (alive pred hyps obs).filter pass = [] := List.eq_nil_of_length_eq_zero hzero
        exact filter_false_of_nil pass _ hempty truth hlive
      · rw [if_neg hzero] at hrej
        cases hrej

/-- `LGGR-C33`: the true index `2` is outside `[0, 1]`, fails, and the observation
keeps only the passing hypothesis. -/
theorem host_false_accept_out_of_model :
    let pred : Nat → Nat → Bool := fun h _ => decide (h = 0)
    let pass : Nat → Bool := fun h => decide (h = 0)
    host pass (alive pred [0, 1] [(0, true)]) = .accept ∧
      pass 2 = false ∧
      survivesB pred [(0, true)] 2 = false := by
  decide

/-- `LGGR-C34`. The empty-list case is a model mismatch of `host`, not this equivalence. -/
theorem verdict_pairs_zero_iff_resolved (pass : Nat → Bool) (live : List Nat) (_hne : live ≠ []) :
    verdictPairs pass live = 0 ↔
      (∀ h, h ∈ live → pass h = true) ∨ (∀ h, h ∈ live → pass h = false) := by
  unfold verdictPairs
  constructor
  · intro hz
    rcases Nat.mul_eq_zero.mp hz with h0 | h0
    · right
      have hempty : live.filter pass = [] := List.eq_nil_of_length_eq_zero h0
      intro z hzmem
      exact filter_false_of_nil pass live hempty z hzmem
    · left
      have hle : (live.filter pass).length ≤ live.length := List.length_filter_le pass live
      have hlen : (live.filter pass).length = live.length := by omega
      exact List.length_filter_eq_length_iff.mp hlen
  · intro h
    cases h with
    | inl hall =>
      have heq : live.filter pass = live := List.filter_eq_self.mpr hall
      simp only [heq, Nat.sub_self, Nat.mul_zero]
    | inr hall =>
      have heq : live.filter pass = [] :=
        filter_nil_of_false pass live (fun z hzmem => hall z hzmem)
      simp only [heq, List.length_nil, Nat.zero_mul]

end WitnessedDifference.LggrRecovery.Batch01.HostRule
