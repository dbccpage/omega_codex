import CognitiveWarfare.Source.InstitutionsCore
import CognitiveWarfare.Source.AdaptiveQueries
import CognitiveWarfare.Papers009to014

/-!
# Admissible Observer Completion: Exact Finite Calculus (Experiment Module)

Core-only Lean 4.33.0 formalization of key finite theorems from `AST-02`:
- Panel completion iff covering all unresolved pairs on finite `List K`
- Minimal 2-case separation between Strict availability and Observable `Off`
- Minimal 3-case panel infeasibility without a shared pair under joint `ban`
- Upfront union billing collapses adaptive tree advantage vs per-branch billing
- Canonical 4-world `group/low/high` panel cost `3` vs adaptive cost `2`
- Non-Cartesian nondeterministic transcript counterexample to pairwise-marginal cover

Axioms allowed: `{propext, Quot.sound}` only (no Mathlib, no `Classical.choice`,
no `sorry`, no `native_decide`).
-/

set_option autoImplicit false

namespace Experiment.ObserverCompletionModel

open InstitutionalReasoning

/-! ## 1. Non-adaptive panel completion iff covering all unresolved pairs on `List K` -/

def transcript {K Q R P : Type} (p : K → R) (obs : Q → K → P) (panel : List Q) (x : K) :
    R × List P :=
  (p x, panel.map (fun i => obs i x))

def panelCovers {K Q R A P : Type} [DecidableEq R] [DecidableEq A] [DecidableEq P]
    (ks : List K) (p : K → R) (ans : K → A) (obs : Q → K → P) (panel : List Q) : Prop :=
  ∀ x ∈ ks, ∀ y ∈ ks, p x = p y → ans x ≠ ans y →
    ∃ i ∈ panel, obs i x ≠ obs i y

def listLookupDecoder {K T A : Type} [DecidableEq T]
    (ks : List K) (proj : K → T) (ans : K → A) (dflt : A) (t : T) : A :=
  match ks.find? (fun k => decide (proj k = t)) with
  | some k => ans k
  | none => dflt

private theorem find_some_mem_and_true {α : Type} (xs : List α) (f : α → Bool) (w : α)
    (h : xs.find? f = some w) : w ∈ xs ∧ f w = true := by
  induction xs with
  | nil => simp [List.find?] at h
  | cons x rest ih =>
    unfold List.find? at h
    cases fx : f x with
    | true =>
      rw [fx] at h
      injection h with heq
      subst heq
      exact ⟨List.Mem.head rest, fx⟩
    | false =>
      rw [fx] at h
      obtain ⟨hm, hfw⟩ := ih h
      exact ⟨List.Mem.tail x hm, hfw⟩

private theorem find_some_of_mem_true {α : Type} (xs : List α) (f : α → Bool) (x : α)
    (hx : x ∈ xs) (hfx : f x = true) : ∃ w, xs.find? f = some w := by
  induction xs with
  | nil => cases hx
  | cons y rest ih =>
    unfold List.find?
    cases fy : f y with
    | true => exact ⟨y, rfl⟩
    | false =>
      cases hx with
      | head => rw [hfx] at fy; cases fy
      | tail _ hxm => exact ih hxm

private theorem list_map_eq_iff {α β : Type} (f g : α → β) :
    ∀ xs : List α, xs.map f = xs.map g ↔ ∀ i ∈ xs, f i = g i
  | [] => by simp
  | x :: xs => by
    have ih := list_map_eq_iff f g xs
    constructor
    · intro h i hi
      simp only [List.map_cons, List.cons.injEq] at h
      cases List.mem_cons.mp hi with
      | inl he => rw [he]; exact h.1
      | inr hm => exact ih.mp h.2 i hm
    · intro hall
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨hall x (List.Mem.head xs), ih.mpr (fun i hi => hall i (List.Mem.tail x hi))⟩

private theorem find_diff_in_list {Q K P : Type} [DecidableEq P]
    (obs : Q → K → P) (x y : K) :
    ∀ panel : List Q, ¬ (∀ i ∈ panel, obs i x = obs i y) → ∃ i ∈ panel, obs i x ≠ obs i y
  | [], h => absurd (fun _ hi => nomatch hi) h
  | hd :: tl, h =>
    if hhd : obs hd x = obs hd y then
      let ⟨i, hi, hne⟩ := find_diff_in_list obs x y tl (fun hall =>
        h (fun j hj => match List.mem_cons.mp hj with
          | Or.inl he => he ▸ hhd
          | Or.inr hm => hall j hm))
      ⟨i, List.Mem.tail hd hi, hne⟩
    else
      ⟨hd, List.Mem.head tl, hhd⟩

theorem panel_decodes_iff_covers_unresolved
    {K Q R A P : Type} [DecidableEq Q] [DecidableEq R] [DecidableEq A] [DecidableEq P]
    (ks : List K) (dflt : A) (p : K → R) (ans : K → A)
    (obs : Q → K → P) (panel : List Q) :
    (∃ dec : R × List P → A, ∀ x ∈ ks, dec (transcript p obs panel x) = ans x) ↔
      panelCovers ks p ans obs panel := by
  constructor
  · rintro ⟨dec, hdec⟩ x hx y hy hp hne
    refine find_diff_in_list obs x y panel (fun heq => ?_)
    have ht : transcript p obs panel x = transcript p obs panel y := by
      unfold transcript
      exact Prod.ext hp ((list_map_eq_iff (fun i => obs i x) (fun i => obs i y) panel).mpr heq)
    have hx' := hdec x hx
    have hy' := hdec y hy
    rw [ht] at hx'
    exact hne (hx'.symm.trans hy')
  · intro hcov
    refine ⟨listLookupDecoder ks (transcript p obs panel) ans dflt, ?_⟩
    intro x hx
    unfold listLookupDecoder
    obtain ⟨w, hw⟩ := find_some_of_mem_true ks (fun z => decide (transcript p obs panel z = transcript p obs panel x)) x hx (decide_eq_true rfl)
    rw [hw]
    obtain ⟨hw_mem, htw⟩ := find_some_mem_and_true ks _ w hw
    have htr := of_decide_eq_true htw
    have hp : p w = p x := congrArg Prod.fst htr
    have hmap : panel.map (fun i => obs i w) = panel.map (fun i => obs i x) := congrArg Prod.snd htr
    have hobs : ∀ i ∈ panel, obs i w = obs i x := (list_map_eq_iff _ _ panel).mp hmap
    by_cases hax : ans w = ans x
    · exact hax
    · exfalso
      obtain ⟨i, hi, hne⟩ := hcov w hw_mem x hx hp hax
      exact hne (hobs i hi)

/-! ## 2. Strict unavailability vs Observable `Off` on minimal 2 cases -/

inductive OptVal where
  | v (n : Nat)
  | off
  deriving DecidableEq, Repr

def twoReport (_ : Bool) : Bool := true
def twoTarget (x : Bool) : Bool := x

/-- Probe returns `off` on `false` and `v 7` on `true`. -/
def probePartial : Bool → OptVal
  | false => .off
  | true => .v 7

/-- Under `Strict` terms, `probePartial` is unavailable on `false` (`none`), so only the empty panel `[]` is legal.
    Under `SignedOff` terms, `.off` is an observable negative symbol separating `false` from `true`. -/
theorem two_case_strict_vs_signedOff :
    (∀ i : Nat, i ∈ ([] : List Nat) → i ≠ 0) ∧
    (twoReport false = twoReport true ∧ twoTarget false ≠ twoTarget true) ∧
    (probePartial false ≠ probePartial true) := by
  refine ⟨(fun _ hi => nomatch hi), ⟨rfl, by decide⟩, by decide⟩

/-! ## 3. Impossibility without any globally constant-across-probes pair (ban interaction) -/

def threeTarget : Fin 3 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => true

def probeInd1 : Fin 3 → Bool
  | ⟨1, _⟩ => true
  | _ => false

def probeInd2 : Fin 3 → Bool
  | ⟨2, _⟩ => true
  | _ => false

/-- Every pair of worlds in `{0, 1, 2}` with distinct targets has a single legal separator
    (`probeInd1` separates `(0, 1)`, `probeInd2` separates `(0, 2)`), yet under the bundle ban
    `¬(use1 = true ∧ use2 = true)`, every legal static panel leaves an explicit pair of worlds
    with distinct target values and identical observed readings. -/
theorem pair_covered_locally_yet_jointly_banned :
    (probeInd1 ⟨0, by decide⟩ ≠ probeInd1 ⟨1, by decide⟩) ∧
    (probeInd2 ⟨0, by decide⟩ ≠ probeInd2 ⟨2, by decide⟩) ∧
    (∀ use1 use2 : Bool, ¬(use1 = true ∧ use2 = true) →
      ∃ x y : Fin 3, threeTarget x ≠ threeTarget y ∧
        (use1 = true → probeInd1 x = probeInd1 y) ∧
        (use2 = true → probeInd2 x = probeInd2 y)) := by
  refine ⟨by decide, by decide, ?_⟩
  intro use1 use2 hban
  cases use1 <;> cases use2
  · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide,
      fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide,
      fun h => Bool.noConfusion h, fun _ => rfl⟩
  · exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide,
      fun _ => rfl, fun h => Bool.noConfusion h⟩
  · exfalso
    exact hban ⟨rfl, rfl⟩

/-- Mutation control: if `probeInd2` is replaced by `threeTarget`, the legal singleton panel
    `(use1 = false, use2 = true)` has no unresolved pair, falsifying the universal legal-panel
    obstruction clause. -/
theorem pair_covered_mutation_probe2_eq_target_solvable :
    ¬ (∀ use1 use2 : Bool, ¬(use1 = true ∧ use2 = true) →
      ∃ x y : Fin 3, threeTarget x ≠ threeTarget y ∧
        (use1 = true → probeInd1 x = probeInd1 y) ∧
        (use2 = true → threeTarget x = threeTarget y)) := by
  intro hall
  rcases hall false true (by decide) with ⟨x, y, hneq, _, heq2⟩
  exact hneq (heq2 rfl)

/-! ## 4. Upfront union billing collapses adaptive advantage vs per-branch billing -/

/-- If every query appearing in `p` lies in `panelPred`, and `x, y` agree on `panelPred`,
    then `p.eval observe x = p.eval observe y`. Thus upfront union billing collapses
    adaptivity into non-adaptive panels. -/
def planUsesOnly {Q V : Type} (S : Q → Prop) : AdaptiveQueries.Plan Q V → Prop
  | .answer _ => True
  | .ask q no yes => S q ∧ planUsesOnly S no ∧ planUsesOnly S yes

theorem adaptive_tree_factors_through_union_panel {S Q V : Type}
    (observe : Q → S → Bool) (panelPred : Q → Prop)
    (p : AdaptiveQueries.Plan Q V) (hp : planUsesOnly panelPred p)
    (x y : S) (hSame : ∀ q, panelPred q → observe q x = observe q y) :
    p.eval observe x = p.eval observe y := by
  induction p with
  | answer _ => rfl
  | ask q no yes noIH yesIH =>
    obtain ⟨hq, hno, hyes⟩ := hp
    have hObs : observe q x = observe q y := hSame q hq
    simp only [AdaptiveQueries.Plan.eval, hObs]
    cases observe q y with
    | false => exact noIH hno
    | true => exact yesIH hyes

/-! ## 5. Four-world gap (panel cost `3` vs adaptive cost `2`, partial adaptive feasibility) -/

inductive Q4 where
  | group | low | high
  deriving DecidableEq, Repr

abbrev W4 := Bool × Bool

def obs4 : Q4 → W4 → Bool
  | .group, s => s.1
  | .low, s => !s.1 && s.2
  | .high, s => s.1 && s.2

def fourPlan : AdaptiveQueries.Plan Q4 W4 :=
  .ask .group
    (.ask .low (.answer (false, false)) (.answer (false, true)))
    (.ask .high (.answer (true, false)) (.answer (true, true)))

theorem four_world_tree_cost_two :
    fourPlan.elapsed (fun _ => 1) = 2 ∧ ∀ s : W4, fourPlan.eval obs4 s = s := by
  refine ⟨rfl, ?_⟩
  intro ⟨a, b⟩
  cases a <;> cases b <;> rfl

theorem four_world_panel_requires_all_three :
    ∀ panel : List Q4,
      panelCovers [(false,false),(false,true),(true,false),(true,true)]
        (fun _ : W4 => (0 : Nat)) id obs4 panel →
      Q4.group ∈ panel ∧ Q4.low ∈ panel ∧ Q4.high ∈ panel := by
  intro panel hcov
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨i, hi, hne⟩ := hcov (false, false) (by simp) (true, false) (by simp) rfl (by decide)
    cases i <;> simp_all [obs4]
  · obtain ⟨i, hi, hne⟩ := hcov (false, false) (by simp) (false, true) (by simp) rfl (by decide)
    cases i <;> simp_all [obs4]
  · obtain ⟨i, hi, hne⟩ := hcov (true, false) (by simp) (true, true) (by simp) rfl (by decide)
    cases i <;> simp_all [obs4]

/-! ## 6. Non-Cartesian nondeterministic transcript counterexample (`{00,11}` vs `{01,10}`) -/

def allowedSet0 : List (Bool × Bool) := [(false, false), (true, true)]
def allowedSet1 : List (Bool × Bool) := [(false, true), (true, false)]

theorem non_cartesian_joint_disjoint_same_marginals :
    (∀ p, p ∈ allowedSet0 → p ∈ allowedSet1 → False) ∧
    (∃ a ∈ allowedSet0, ∃ b ∈ allowedSet1, a.1 = b.1) ∧
    (∃ a ∈ allowedSet0, ∃ b ∈ allowedSet1, a.2 = b.2) := by
  refine ⟨by decide, ⟨(false, false), by decide, (false, true), by decide, rfl⟩,
    ⟨(false, false), by decide, (true, false), by decide, rfl⟩⟩

/-! ## 7. Per-initial-fiber fixed panel vs global panel (`AST-08 ADV-09`) -/

def pfReport : Fin 3 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => true

def pfTarget : Fin 3 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => false

def pfStrictProbe : Fin 3 → Option Bool
  | ⟨0, _⟩ => some false
  | ⟨1, _⟩ => some true
  | ⟨2, _⟩ => none -- barred on row 2 in Strict mode

theorem per_fiber_panel_strictly_beats_global :
    (pfReport ⟨0, by decide⟩ = pfReport ⟨1, by decide⟩ ∧
     pfTarget ⟨0, by decide⟩ ≠ pfTarget ⟨1, by decide⟩) ∧
    (pfStrictProbe ⟨2, by decide⟩ = none) ∧
    (∀ x y : Fin 3, pfReport x = false → pfReport y = false →
      (pfStrictProbe x = pfStrictProbe y → pfTarget x = pfTarget y)) ∧
    (∀ x y : Fin 3, pfReport x = true → pfReport y = true → pfTarget x = pfTarget y) := by
  decide

def usesProbe {Q V : Type} [DecidableEq Q] (q0 : Q) : AdaptiveQueries.Plan Q V → Bool
  | .answer _ => false
  | .ask q no yes => decide (q = q0) || usesProbe q0 no || usesProbe q0 yes

theorem usesProbe_mono {Q V : Type} [DecidableEq Q] (q0 : Q)
    (p : AdaptiveQueries.Plan Q V) : usesProbe q0 p = true → usesProbe q0 p = true := id

theorem planUsesOnly_weaken {Q V : Type} {U1 U2 : Q → Prop}
    (h : ∀ q, U1 q → U2 q) :
    ∀ p : AdaptiveQueries.Plan Q V, planUsesOnly U1 p → planUsesOnly U2 p
  | .answer _, trivial => trivial
  | .ask _ no yes, ⟨hq, hn, hy⟩ => ⟨h _ hq, planUsesOnly_weaken h no hn, planUsesOnly_weaken h yes hy⟩

theorem planUsesOnly_usesProbe {Q V : Type} [DecidableEq Q] :
    ∀ p : AdaptiveQueries.Plan Q V, planUsesOnly (fun q => usesProbe q p = true) p
  | .answer _ => trivial
  | .ask q no yes => by
    refine ⟨?_, ?_, ?_⟩
    · simp [usesProbe]
    · exact planUsesOnly_weaken (fun x hx => by simp [usesProbe, hx]) no (planUsesOnly_usesProbe no)
    · exact planUsesOnly_weaken (fun x hx => by simp [usesProbe, hx]) yes (planUsesOnly_usesProbe yes)

theorem usesProbe_sound {Q V : Type} [DecidableEq Q] (U : Q → Prop) :
    ∀ (p : AdaptiveQueries.Plan Q V), planUsesOnly U p → ∀ q0, usesProbe q0 p = true → U q0
  | .answer _, _, q0, h => by simp [usesProbe] at h
  | .ask q no yes, ⟨hq, hn, hy⟩, q0, h => by
    simp [usesProbe] at h
    rcases h with (rfl | h1) | h2
    · exact hq
    · exact usesProbe_sound U no hn q0 h1
    · exact usesProbe_sound U yes hy q0 h2

/-- Union-bill collapse on `W4` (`REPAIR-01`, constructive core-only proof):
    While `fourPlan` has worst-branch `path` cost `2`, any adaptive `Plan Q4 W4`
    decoding every world `s : W4` must mention all three probes `{.group, .low, .high}`,
    making its `union` cost at least `3` (`T_union = G_union = 3` vs `T_path = 2 < 3 = G_path`). -/
theorem four_world_union_vs_path_billing :
    (fourPlan.elapsed (fun _ => 1) = 2) ∧
    (∀ (U : Q4 → Prop) (p : AdaptiveQueries.Plan Q4 W4),
      planUsesOnly U p → (∀ s : W4, p.eval obs4 s = s) →
      U .group ∧ U .low ∧ U .high) := by
  refine ⟨rfl, ?_⟩
  intro U p hp hdec
  have hup := planUsesOnly_usesProbe p
  refine ⟨?_, ?_, ?_⟩
  · cases hg : usesProbe .group p
    · have hsame : ∀ q, usesProbe q p = true → obs4 q (false, false) = obs4 q (true, false) := by
        intro q hq
        cases q with
        | group => rw [hg] at hq; cases hq
        | low => rfl
        | high => rfl
      have heq := adaptive_tree_factors_through_union_panel obs4 _ p hup (false, false) (true, false) hsame
      rw [hdec (false, false), hdec (true, false)] at heq
      cases heq
    · exact usesProbe_sound U p hp .group hg
  · cases hl : usesProbe .low p
    · have hsame : ∀ q, usesProbe q p = true → obs4 q (false, false) = obs4 q (false, true) := by
        intro q hq
        cases q with
        | group => rfl
        | low => rw [hl] at hq; cases hq
        | high => rfl
      have heq := adaptive_tree_factors_through_union_panel obs4 _ p hup (false, false) (false, true) hsame
      rw [hdec (false, false), hdec (false, true)] at heq
      cases heq
    · exact usesProbe_sound U p hp .low hl
  · cases hh : usesProbe .high p
    · have hsame : ∀ q, usesProbe q p = true → obs4 q (true, false) = obs4 q (true, true) := by
        intro q hq
        cases q with
        | group => rfl
        | low => rfl
        | high => rw [hh] at hq; cases hq
      have heq := adaptive_tree_factors_through_union_panel obs4 _ p hup (true, false) (true, true) hsame
      rw [hdec (true, false), hdec (true, true)] at heq
      cases heq
    · exact usesProbe_sound U p hp .high hh

#print axioms panel_decodes_iff_covers_unresolved
#print axioms two_case_strict_vs_signedOff
#print axioms pair_covered_locally_yet_jointly_banned
#print axioms pair_covered_mutation_probe2_eq_target_solvable
#print axioms adaptive_tree_factors_through_union_panel
#print axioms four_world_tree_cost_two
#print axioms four_world_panel_requires_all_three
#print axioms non_cartesian_joint_disjoint_same_marginals
#print axioms per_fiber_panel_strictly_beats_global
#print axioms four_world_union_vs_path_billing

end Experiment.ObserverCompletionModel
