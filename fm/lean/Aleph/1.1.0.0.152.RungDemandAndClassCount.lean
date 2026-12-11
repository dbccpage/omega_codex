import Aleph.«1.1.0.0.153.RungIso»
import Aleph.«1.1.0.0.176.UnaryCheckConverse»
import Aleph.«1.1.0.0.174.TwoNessFloor»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/RungDemandAndClassCount.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# RungDemandAndClassCount: Constructive Discharges of `OWE-21` and `OWE-27` (`DER-14851`)

Layer: formal distinction and constructive decision procedures on `WdpBatch9.RungRegime`,
`RungIso` (`DER-106`), `UnaryCheckConverse` (`DER-14802`), and `TwoNessFloor` (`DER-137`).
Nothing here makes physical execution or empirical claims.

Context (`R7`, Stage 9 Problem 2, retiring `OWE-21` `demand_decidability_terms` and
`OWE-27` `class_count_representative_length_terms` as `DISCHARGED_BY DER-14851` with
`holds_on: ["S0_lean_core_host"]`):
1. **General Multi-Arity Well-Formed Context Enumerator & Demand Decider (`OWE-21`):**
   - `allWfContexts (r : RungRegime) : List RungCtx` enumerates every `c : RungCtx` with
     `c.form < r.forms.length`, `c.slots.length = r.forms.getD c.form 0`, `none ∈ c.slots`,
     and `∀ s ∈ c.slots, slotOk r.data s` (`mem_allWfContexts_iff : c ∈ allWfContexts r ↔ wfCtx r c`,
     for every `r : RungRegime`).
   - `separableGeneralBool` and `collapsedGeneralBool` constructively decide `separable` and
     `collapsed` over all forms and arities, providing constructive `Decidable` instances.
   - `hasDemandGeneralBool (S : Stake) (r : RungRegime) : Bool` constructively decides
     `HasDemand S r` for every `S` and every `r` (`hasDemandGeneralBool_iff_hasDemand`),
     with `firstDemandIndexGeneralOpt` matching `IsFirstDemandIndex (DemandAt S base h)`
     without arity, symmetry, or well-formedness restrictions.
2. **Class Count Representative-List Length Invariance (`OWE-27`):**
   - `collapsed_equivalence` establishes reflexivity, symmetry, and transitivity of
     `RungIso.collapsed r` for every `RungRegime`.
   - `reps_length_le` and `class_rep_list_length_eq` construct explicit mutual injections via
     `collapsedGeneralBool` and `RungIso.length_le_of_nodup_sub` to establish
     `xs.length = ys.length` for any two `TwoNessFloor.Reps r xs` and `Reps r ys` (and
     equivalently for duplicate-free complete representative lists `NoDupCompleteReps`).
   - `canonReps (r : RungRegime)` constructs the canonical representative list, defining
     `classCount (r : RungRegime) : Nat := (canonReps r).length` with `classCount_iso`
     (`Iso r s → classCount r = classCount s`) and `holdsTwo_iff_two_le_classCount`.
3. **Sharp Separation Controls and Mixed-Arity Finite Censuses:**
   - Separates `hasDemandGeneralBool` from `UnaryCheckConverse.orderedHasDemandBool` on
     `RungIso.binaryForm` (`forms = [2]`) in both polarities (false positive under
     `allApartStake`, false negative under `allSameStake`).
   - Exhaustive `data = 3, forms = [2]` (`512`-table) general separability census and
     `data = 2, forms = [1, 2]` (`256`-regime) mixed-arity demand & class-count census.

Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.RungDemandAndClassCount

open WitnessedDifference.WdpBatch9
open WitnessedDifference.WdpBatch10
open WitnessedDifference.RungIso
open WitnessedDifference.UnaryCheckConverse
open WitnessedDifference.TwoNessFloor

/-! ## 1. Finite Context Enumeration and General Demand Decidability (`OWE-21` Discharge) -/

theorem mem_foldr_append_ctx {α β : Type} (xs : List α) (g : α → List β) (y : β) :
    y ∈ xs.foldr (fun x acc => g x ++ acc) [] ↔ ∃ x ∈ xs, y ∈ g x := by
  induction xs with
  | nil =>
      simp only [List.foldr_nil, List.not_mem_nil, false_iff]
      intro ⟨_, hx, _⟩
      cases hx
  | cons a as ih =>
      simp only [List.foldr_cons, List.mem_append, List.mem_cons]
      constructor
      · intro h
        cases h with
        | inl hy => exact ⟨a, Or.inl rfl, hy⟩
        | inr hy =>
            obtain ⟨x, hx, hgx⟩ := ih.mp hy
            exact ⟨x, Or.inr hx, hgx⟩
      · rintro ⟨x, rfl | hx, hgx⟩
        · exact Or.inl hgx
        · exact Or.inr (ih.mpr ⟨x, hx, hgx⟩)

/-- All valid slot entries over `0..n-1`: either a hole `none` or a filled datum `some d` (`d < n`). -/
def allSlotOptions (n : Nat) : List (Option Nat) :=
  none :: (List.range n).map some

theorem mem_allSlotOptions_iff (n : Nat) (s : Option Nat) :
    s ∈ allSlotOptions n ↔ slotOk n s := by
  unfold allSlotOptions
  cases s with
  | none =>
      simp [slotOk]
  | some x =>
      simp [slotOk, List.mem_map, List.mem_range]

/-- All slot lists of length `k` whose entries satisfy `slotOk n`. -/
def allSlotLists (n : Nat) : Nat → List (List (Option Nat))
  | 0 => [[]]
  | k + 1 =>
      (allSlotOptions n).foldr
        (fun s acc => (allSlotLists n k).map (fun rest => s :: rest) ++ acc) []

theorem mem_allSlotLists_iff (n k : Nat) (slots : List (Option Nat)) :
    slots ∈ allSlotLists n k ↔ slots.length = k ∧ ∀ s ∈ slots, slotOk n s := by
  induction k generalizing slots with
  | zero =>
      cases slots with
      | nil => simp [allSlotLists]
      | cons _ _ => simp [allSlotLists]
  | succ k ih =>
      unfold allSlotLists
      rw [mem_foldr_append_ctx]
      constructor
      · rintro ⟨s, hs, hmem⟩
        obtain ⟨rest, hrest, rfl⟩ := List.mem_map.mp hmem
        obtain ⟨hlen, hall⟩ := (ih rest).mp hrest
        have hsok : slotOk n s := (mem_allSlotOptions_iff n s).mp hs
        refine ⟨by simp [hlen], fun x hx => ?_⟩
        cases List.mem_cons.mp hx with
        | inl h => rw [h]; exact hsok
        | inr h => exact hall x h
      · rintro ⟨hlen, hall⟩
        cases slots with
        | nil => cases hlen
        | cons s rest =>
            have hlen' : rest.length = k := by simpa using hlen
            have hs : s ∈ allSlotOptions n :=
              (mem_allSlotOptions_iff n s).mpr (hall s (List.Mem.head _))
            have hrest : rest ∈ allSlotLists n k :=
              (ih rest).mpr ⟨hlen', fun x hx => hall x (List.Mem.tail _ hx)⟩
            exact ⟨s, hs, List.mem_map.mpr ⟨rest, hrest, rfl⟩⟩

/-- Explicit finite enumeration of all well-formed contexts of `r : RungRegime`. -/
def allWfContexts (r : RungRegime) : List RungCtx :=
  (List.range r.forms.length).foldr (fun f acc =>
    (((allSlotLists r.data (r.forms.getD f 0)).filter (fun slots => decide (none ∈ slots))).map
      (fun slots => (⟨f, slots⟩ : RungCtx))) ++ acc) []

/-- Soundness and completeness of `allWfContexts`: `c ∈ allWfContexts r ↔ wfCtx r c`. -/
theorem mem_allWfContexts_iff (r : RungRegime) (c : RungCtx) :
    c ∈ allWfContexts r ↔ wfCtx r c := by
  rcases c with ⟨f, slots⟩
  unfold allWfContexts wfCtx
  rw [mem_foldr_append_ctx]
  constructor
  · rintro ⟨f', hf', hmem⟩
    obtain ⟨slots', hfilt, hceq⟩ := List.mem_map.mp hmem
    obtain ⟨rfl, rfl⟩ := RungCtx.mk.inj hceq
    obtain ⟨hsl, hnone⟩ := List.mem_filter.mp hfilt
    obtain ⟨hlen, hall⟩ := (mem_allSlotLists_iff r.data (r.forms.getD f' 0) slots').mp hsl
    exact ⟨List.mem_range.mp hf', hlen, of_decide_eq_true hnone, hall⟩
  · rintro ⟨hf, hlen, hnone, hall⟩
    refine ⟨f, List.mem_range.mpr hf, ?_⟩
    apply List.mem_map.mpr
    refine ⟨slots, List.mem_filter.mpr ⟨?_, decide_eq_true hnone⟩, rfl⟩
    exact (mem_allSlotLists_iff r.data (r.forms.getD f 0) slots).mpr ⟨hlen, hall⟩

/-- General Boolean separability decision over all well-formed contexts of `r`. -/
def separableGeneralBool (r : RungRegime) (d d' : Nat) : Bool :=
  (allWfContexts r).any (fun c =>
    decide (derivableRung r (plugCtx c d)) != decide (derivableRung r (plugCtx c d')))

/-- General Boolean collapse decision over all well-formed contexts of `r`. -/
def collapsedGeneralBool (r : RungRegime) (d d' : Nat) : Bool :=
  !separableGeneralBool r d d'

theorem bne_decide_iff_not_iff {P Q : Prop} [Decidable P] [Decidable Q] :
    (decide P != decide Q) = true ↔ ¬ (P ↔ Q) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

/-- `separableGeneralBool r d d' = true ↔ separable r d d'` for all `r, d, d'`. -/
theorem separableGeneralBool_iff_separable (r : RungRegime) (d d' : Nat) :
    separableGeneralBool r d d' = true ↔ separable r d d' := by
  unfold separableGeneralBool separable
  rw [List.any_eq_true]
  constructor
  · rintro ⟨c, hc, hdiff⟩
    exact ⟨c, (mem_allWfContexts_iff r c).mp hc, bne_decide_iff_not_iff.mp hdiff⟩
  · rintro ⟨c, hc, hdiff⟩
    exact ⟨c, (mem_allWfContexts_iff r c).mpr hc, bne_decide_iff_not_iff.mpr hdiff⟩

/-- `collapsedGeneralBool r d d' = true ↔ collapsed r d d'` for all `r, d, d'`. -/
theorem collapsedGeneralBool_iff_collapsed (r : RungRegime) (d d' : Nat) :
    collapsedGeneralBool r d d' = true ↔ collapsed r d d' := by
  unfold collapsedGeneralBool
  rw [Bool.not_eq_true', Bool.eq_false_iff, collapsed_iff_not_separable]
  exact not_congr (separableGeneralBool_iff_separable r d d')

instance decSeparableGeneral (r : RungRegime) (d d' : Nat) : Decidable (separable r d d') :=
  decidable_of_iff (separableGeneralBool r d d' = true) (separableGeneralBool_iff_separable r d d')

instance decCollapsedGeneral (r : RungRegime) (d d' : Nat) : Decidable (collapsed r d d') :=
  decidable_of_iff (collapsedGeneralBool r d d' = true) (collapsedGeneralBool_iff_collapsed r d d')

/-- General Boolean label-honour test matching `RungIso.honour` over all contexts and arities. -/
def honourGeneralBool (r : RungRegime) (lbl : StakeLabel) (i j : Nat) : Bool :=
  match lbl with
  | .free => true
  | .apart => separableGeneralBool r i j
  | .same => collapsedGeneralBool r i j

theorem honourGeneralBool_iff_honour (r : RungRegime) (lbl : StakeLabel) (i j : Nat) :
    honourGeneralBool r lbl i j = true ↔ honour r lbl i j := by
  cases lbl with
  | free => simp [honourGeneralBool, honour]
  | apart => exact separableGeneralBool_iff_separable r i j
  | same => exact collapsedGeneralBool_iff_collapsed r i j

/-- General Boolean demand test at ordered pair `(i, j)` matching `RungIso.Demand`. -/
def demandAtPairGeneralBool (S : Stake) (r : RungRegime) (i j : Nat) : Bool :=
  decide (i < j ∧ j < r.data) && !honourGeneralBool r (S i j) i j

theorem demandAtPairGeneralBool_iff_demand (S : Stake) (r : RungRegime) (i j : Nat) :
    demandAtPairGeneralBool S r i j = true ↔ Demand S r i j := by
  unfold demandAtPairGeneralBool Demand
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.eq_false_iff]
  constructor
  · rintro ⟨⟨hij, hj⟩, hnh⟩
    exact ⟨hij, hj, fun hh => hnh ((honourGeneralBool_iff_honour r (S i j) i j).mpr hh)⟩
  · rintro ⟨hij, hj, hnh⟩
    exact ⟨⟨hij, hj⟩, fun hh => hnh ((honourGeneralBool_iff_honour r (S i j) i j).mp hh)⟩

/-- **Discharge of `OWE-21`:** Constructive Boolean decider for `RungIso.HasDemand S r` across
    every `S : Stake` and every `r : RungRegime` (arbitrary arity, with or without `wf r`). -/
def hasDemandGeneralBool (S : Stake) (r : RungRegime) : Bool :=
  (List.range r.data).any (fun j =>
    (List.range j).any (fun i => demandAtPairGeneralBool S r i j))

theorem hasDemandGeneralBool_iff_hasDemand (S : Stake) (r : RungRegime) :
    hasDemandGeneralBool S r = true ↔ HasDemand S r := by
  unfold hasDemandGeneralBool HasDemand
  rw [List.any_eq_true]
  constructor
  · rintro ⟨j, hj, hinner⟩
    obtain ⟨i, hi, hdem⟩ := List.any_eq_true.mp hinner
    exact ⟨i, j, (demandAtPairGeneralBool_iff_demand S r i j).mp hdem⟩
  · rintro ⟨i, j, hdem⟩
    have hij : i < j := hdem.1
    have hj : j < r.data := hdem.2.1
    refine ⟨j, List.mem_range.mpr hj, List.any_eq_true.mpr ?_⟩
    exact ⟨i, List.mem_range.mpr hij, (demandAtPairGeneralBool_iff_demand S r i j).mpr hdem⟩

instance decHasDemandGeneral (S : Stake) (r : RungRegime) : Decidable (HasDemand S r) :=
  decidable_of_iff (hasDemandGeneralBool S r = true) (hasDemandGeneralBool_iff_hasDemand S r)

/-- General first-demand index finder using `hasDemandGeneralBool` (works for all arities,
    stakes, and histories). -/
def firstDemandIndexGeneralOpt (S : Stake) (base : RungRegime) (h : List RungEvent) : Option Nat :=
  (List.range (h.length + 1)).find? (fun k =>
    match replayRung (h.take k) base with
    | some r => hasDemandGeneralBool S r
    | none => false)

theorem firstDemandIndexGeneralOpt_eq_some_iff_isFirstDemandIndex
    (S : Stake) (base : RungRegime) (h : List RungEvent) (k : Nat) :
    firstDemandIndexGeneralOpt S base h = some k ↔
      IsFirstDemandIndex (DemandAt S base h) h.length k := by
  let pred : Nat → Bool := fun m =>
    match replayRung (h.take m) base with
    | some r => hasDemandGeneralBool S r
    | none => false
  have hpoint : ∀ m : Nat, pred m = true ↔ DemandAt S base h m := by
    intro m
    dsimp only [pred]
    unfold DemandAt stateAt
    cases hst : replayRung (h.take m) base with
    | none => simp
    | some r =>
        simp only [Option.some.injEq, exists_eq_left']
        exact hasDemandGeneralBool_iff_hasDemand S r
  show (List.range (h.length + 1)).find? pred = some k ↔
    IsFirstDemandIndex (DemandAt S base h) h.length k
  unfold IsFirstDemandIndex
  rw [findOpt_range_eq_some_iff (h.length + 1) pred k]
  constructor
  · rintro ⟨hk, hpk, hmin⟩
    refine ⟨by omega, (hpoint k).mp hpk, ?_⟩
    intro j hj hdj
    have hpj : pred j = true := (hpoint j).mpr hdj
    rw [hmin j hj] at hpj
    cases hpj
  · rintro ⟨hk, hdk, hmin⟩
    refine ⟨by omega, (hpoint k).mpr hdk, ?_⟩
    intro j hj
    apply Bool.eq_false_iff.mpr
    intro hpj
    exact hmin j hj ((hpoint j).mp hpj)

/-- On well-formed arity-one regimes, `hasDemandGeneralBool` agrees with `orderedHasDemandBool`. -/
theorem hasDemandGeneralBool_eq_orderedHasDemandBool_of_allUnary
    {r : RungRegime} (hwf : wf r) (hu : AllUnaryForms r) (S : Stake) :
    hasDemandGeneralBool S r = orderedHasDemandBool S r := by
  rw [Bool.eq_iff_iff, hasDemandGeneralBool_iff_hasDemand, orderedHasDemandBool_iff_hasDemand hwf hu]

/-- Under a `SymmetricStake` on a well-formed arity-one regime, `hasDemandGeneralBool` agrees
    with `WdpBatch10.hasDemandBool`. -/
theorem hasDemandGeneralBool_eq_hasDemandBool_of_symmetric
    {r : RungRegime} (hwf : wf r) (hu : AllUnaryForms r) {S : Stake} (hsym : SymmetricStake S) :
    hasDemandGeneralBool S r = hasDemandBool S r := by
  rw [Bool.eq_iff_iff, hasDemandGeneralBool_iff_hasDemand,
    hasDemandBool_iff_hasDemand_of_symmetric hwf hu hsym]

/-! ## 2. Representative-List Length Invariance and `classCount` (`OWE-27` Discharge) -/

/-- Observational collapse `RungIso.collapsed r` is an equivalence relation on `Nat` for every
    `RungRegime` (without `wf r`). -/
theorem collapsed_equivalence (r : RungRegime) :
    (∀ d : Nat, collapsed r d d) ∧
    (∀ d d' : Nat, collapsed r d d' → collapsed r d' d) ∧
    (∀ d1 d2 d3 : Nat, collapsed r d1 d2 → collapsed r d2 d3 → collapsed r d1 d3) :=
  ⟨fun _ _ _ => Iff.rfl,
   fun _ _ h c hc => (h c hc).symm,
   fun _ _ _ h12 h23 c hc => (h12 c hc).trans (h23 c hc)⟩

/-- Duplicate-free complete representative list predicate for `r : RungRegime`. -/
def NoDupCompleteReps (r : RungRegime) (xs : List Nat) : Prop :=
  (∀ x ∈ xs, x < r.data) ∧
  xs.Nodup ∧
  (∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → separable r x y) ∧
  (∀ d, d < r.data → ∃ x ∈ xs, collapsed r d x ∧ ∀ y ∈ xs, collapsed r d y → y = x)

theorem pairwise_separable_iff {r : RungRegime} :
    ∀ {xs : List Nat}, xs.Pairwise (separable r) ↔
      xs.Nodup ∧ (∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → separable r x y)
  | [] => ⟨fun _ => ⟨List.nodup_nil, fun _ h => by cases h⟩, fun _ => List.Pairwise.nil⟩
  | a :: t => by
      rw [List.pairwise_cons, List.nodup_cons, pairwise_separable_iff]
      constructor
      · rintro ⟨ha, hnd, hsep⟩
        refine ⟨⟨fun hm => separable_ne (ha a hm) rfl, hnd⟩, ?_⟩
        intro x hx y hy hxy
        cases List.mem_cons.mp hx with
        | inl hxa =>
            subst hxa
            cases List.mem_cons.mp hy with
            | inl hya => exact absurd hya.symm hxy
            | inr hyt => exact ha y hyt
        | inr hxt =>
            cases List.mem_cons.mp hy with
            | inl hya => subst hya; exact separable_symm.mp (ha x hxt)
            | inr hyt => exact hsep x hxt y hyt hxy
      · rintro ⟨⟨hna, hnd⟩, hsep⟩
        refine ⟨fun y hy => hsep a (List.Mem.head _) y (List.Mem.tail _ hy) (fun e => hna (e ▸ hy)),
          hnd, fun x hx y hy hxy => hsep x (List.Mem.tail _ hx) y (List.Mem.tail _ hy) hxy⟩

/-- Equivalence between `TwoNessFloor.Reps r xs` and `NoDupCompleteReps r xs`. -/
theorem reps_iff_noDupCompleteReps (r : RungRegime) (xs : List Nat) :
    Reps r xs ↔ NoDupCompleteReps r xs := by
  unfold Reps NoDupCompleteReps
  constructor
  · rintro ⟨hlt, hpw, hcov⟩
    obtain ⟨hnd, hsep⟩ := pairwise_separable_iff.mp hpw
    refine ⟨hlt, hnd, hsep, fun d hd => ?_⟩
    obtain ⟨x, hx, hcol⟩ := hcov d hd
    refine ⟨x, hx, hcol, fun y hy hcoly => ?_⟩
    cases Nat.decEq x y with
    | isTrue h => exact h.symm
    | isFalse hne =>
        exfalso
        have hs := hsep y hy x hx (fun e => hne e.symm)
        have hcyx : collapsed r y x :=
          (collapsed_equivalence r).2.2 y d x ((collapsed_equivalence r).2.1 d y hcoly) hcol
        exact (collapsed_iff_not_separable r y x).mp hcyx hs
  · rintro ⟨hlt, hnd, hsep, hcov⟩
    refine ⟨hlt, pairwise_separable_iff.mpr ⟨hnd, hsep⟩, fun d hd => ?_⟩
    obtain ⟨x, hx, hcol, _⟩ := hcov d hd
    exact ⟨x, hx, hcol⟩

/-- Constructive projection of datum `x` onto the first collapsed representative in `ys`. -/
def mapToRep (r : RungRegime) (ys : List Nat) (x : Nat) : Nat :=
  (ys.find? (fun y => collapsedGeneralBool r x y)).getD 0

theorem mapToRep_spec {r : RungRegime} {ys : List Nat} {x : Nat}
    (hex : ∃ y ∈ ys, collapsed r x y) :
    mapToRep r ys x ∈ ys ∧ collapsed r x (mapToRep r ys x) := by
  obtain ⟨y, hy, hcol⟩ := hex
  have hsome : (ys.find? (fun z => collapsedGeneralBool r x z)).isSome = true :=
    List.find?_isSome.mpr ⟨y, hy, (collapsedGeneralBool_iff_collapsed r x y).mpr hcol⟩
  unfold mapToRep
  cases hf : ys.find? (fun z => collapsedGeneralBool r x z) with
  | none => rw [hf] at hsome; cases hsome
  | some w =>
      have hw_mem := List.mem_of_find?_eq_some hf
      have hw_bool := List.find?_some hf
      exact ⟨hw_mem, (collapsedGeneralBool_iff_collapsed r x w).mp hw_bool⟩

theorem mapToRep_inj {r : RungRegime} {xs ys : List Nat} (hx : Reps r xs) (hy : Reps r ys) :
    ∀ x1 ∈ xs, ∀ x2 ∈ xs, mapToRep r ys x1 = mapToRep r ys x2 → x1 = x2 := by
  intro x1 hx1 x2 hx2 heq
  obtain ⟨_, hcol1⟩ := mapToRep_spec (hy.2.2 x1 (hx.1 x1 hx1))
  obtain ⟨_, hcol2⟩ := mapToRep_spec (hy.2.2 x2 (hx.1 x2 hx2))
  rw [← heq] at hcol2
  have hcol12 : collapsed r x1 x2 :=
    (collapsed_equivalence r).2.2 x1 (mapToRep r ys x1) x2 hcol1
      ((collapsed_equivalence r).2.1 x2 (mapToRep r ys x1) hcol2)
  cases Nat.decEq x1 x2 with
  | isTrue h => exact h
  | isFalse hne =>
      exfalso
      have hsep := (pairwise_separable_iff.mp hx.2.1).2 x1 hx1 x2 hx2 hne
      exact (collapsed_iff_not_separable r x1 x2).mp hcol12 hsep

theorem nodup_map_inj_on {α β : Type} (f : α → β) :
    ∀ {xs : List α}, xs.Nodup → (∀ x1 ∈ xs, ∀ x2 ∈ xs, f x1 = f x2 → x1 = x2) →
      (xs.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: t, hnd, hinj => by
      have hnd' := List.nodup_cons.mp hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, nodup_map_inj_on f hnd'.2
        (fun x1 hx1 x2 hx2 => hinj x1 (List.Mem.tail _ hx1) x2 (List.Mem.tail _ hx2))⟩
      obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
      have hba := hinj b (List.Mem.tail _ hb) a (List.Mem.head _) hfb
      exact hnd'.1 (hba ▸ hb)

/-- Mutual constructive length inequality between any two `Reps` lists of `r`. -/
theorem reps_length_le {r : RungRegime} {xs ys : List Nat} (hx : Reps r xs) (hy : Reps r ys) :
    xs.length ≤ ys.length := by
  have hnd_xs : xs.Nodup := (pairwise_separable_iff.mp hx.2.1).1
  have hnd_map : (xs.map (mapToRep r ys)).Nodup :=
    nodup_map_inj_on (mapToRep r ys) hnd_xs (mapToRep_inj hx hy)
  have hsub : xs.map (mapToRep r ys) ⊆ ys := by
    intro y hm
    obtain ⟨x, hx_m, rfl⟩ := List.mem_map.mp hm
    exact (mapToRep_spec (hy.2.2 x (hx.1 x hx_m))).1
  have hle := length_le_of_nodup_sub (xs.map (mapToRep r ys)) ys hnd_map hsub
  rw [List.length_map] at hle
  exact hle

/-- **Discharge of `OWE-27` (`TwoNessFloor.Reps` form):** Any two representative lists of a
    finite `RungRegime` have identical length. -/
theorem class_rep_list_length_eq {r : RungRegime} {xs ys : List Nat}
    (hx : Reps r xs) (hy : Reps r ys) :
    xs.length = ys.length :=
  Nat.le_antisymm (reps_length_le hx hy) (reps_length_le hy hx)

/-- **Discharge of `OWE-27` (duplicate-free unique-representative form):** -/
theorem nodup_complete_reps_length_eq {r : RungRegime} {xs ys : List Nat}
    (hx : NoDupCompleteReps r xs) (hy : NoDupCompleteReps r ys) :
    xs.length = ys.length :=
  class_rep_list_length_eq ((reps_iff_noDupCompleteReps r xs).mpr hx)
    ((reps_iff_noDupCompleteReps r ys).mpr hy)

/-- Helper: checks whether some `b < bound` is collapsed with `x` in `r`. -/
def hasEarlierCollapsedBool (r : RungRegime) (x : Nat) : Nat → Bool
  | 0 => false
  | b + 1 => collapsedGeneralBool r b x || hasEarlierCollapsedBool r x b

theorem hasEarlierCollapsedBool_iff (r : RungRegime) (x bound : Nat) :
    hasEarlierCollapsedBool r x bound = true ↔ ∃ b < bound, collapsed r b x := by
  induction bound with
  | zero =>
      simp only [hasEarlierCollapsedBool, Bool.false_eq_true, false_iff]
      rintro ⟨_, hb, _⟩
      exact Nat.not_lt_zero _ hb
  | succ b ih =>
      simp only [hasEarlierCollapsedBool, Bool.or_eq_true]
      constructor
      · rintro (hbx | hprev)
        · exact ⟨b, Nat.lt_succ_self b, (collapsedGeneralBool_iff_collapsed r b x).mp hbx⟩
        · obtain ⟨z, hz, hzx⟩ := ih.mp hprev
          exact ⟨z, Nat.lt_trans hz (Nat.lt_succ_self b), hzx⟩
      · rintro ⟨z, hz, hzx⟩
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hz) with
        | inl hlt => exact Or.inr (ih.mpr ⟨z, hlt, hzx⟩)
        | inr heq => subst heq; exact Or.inl ((collapsedGeneralBool_iff_collapsed r z x).mpr hzx)

theorem hasEarlierCollapsedBool_false_iff (r : RungRegime) (x bound : Nat) :
    hasEarlierCollapsedBool r x bound = false ↔ ∀ b < bound, separable r b x := by
  rw [Bool.eq_false_iff]
  constructor
  · intro hno b hb
    cases (decSeparableGeneral r b x) with
    | isTrue hs => exact hs
    | isFalse hns =>
        exfalso
        exact hno ((hasEarlierCollapsedBool_iff r x bound).mpr
          ⟨b, hb, (collapsed_iff_not_separable r b x).mpr hns⟩)
  · intro hall ht
    obtain ⟨b, hb, hcol⟩ := (hasEarlierCollapsedBool_iff r x bound).mp ht
    exact (collapsed_iff_not_separable r b x).mp hcol (hall b hb)

/-- Canonical first-representative list of `r : RungRegime` on `0..r.data-1`. -/
def canonReps (r : RungRegime) : List Nat :=
  (List.range r.data).filter (fun x => !hasEarlierCollapsedBool r x x)

/-- Canonical observational class count of `r : RungRegime`. -/
def classCount (r : RungRegime) : Nat :=
  (canonReps r).length

theorem exists_canonRep_le (r : RungRegime) :
    ∀ bound d : Nat, d < bound → d < r.data →
      ∃ x ≤ d, x ∈ canonReps r ∧ collapsed r d x
  | 0, _, hlt, _ => by omega
  | bound + 1, d, hlt, hd => by
      cases hprev : hasEarlierCollapsedBool r d d with
      | false =>
          refine ⟨d, Nat.le_refl d, ?_, (collapsed_equivalence r).1 d⟩
          unfold canonReps
          exact List.mem_filter.mpr ⟨List.mem_range.mpr hd, by simp [hprev]⟩
      | true =>
          obtain ⟨b, hbd, hcol⟩ := (hasEarlierCollapsedBool_iff r d d).mp hprev
          obtain ⟨x, hxb, hx_mem, hcol_bx⟩ :=
            exists_canonRep_le r bound b (by omega) (by omega)
          exact ⟨x, by omega, hx_mem,
            (collapsed_equivalence r).2.2 d b x ((collapsed_equivalence r).2.1 b d hcol) hcol_bx⟩

private theorem nodup_range_nat (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ m ih =>
      rw [List.range_succ, List.nodup_append]
      refine ⟨ih, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb heq
      subst heq
      rw [List.mem_singleton.mp hb] at ha
      exact absurd (List.mem_range.mp ha) (Nat.lt_irrefl m)

/-- `canonReps r` satisfies `TwoNessFloor.Reps r (canonReps r)`. -/
theorem reps_canonReps (r : RungRegime) : Reps r (canonReps r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    unfold canonReps at hx
    exact List.mem_range.mp (List.mem_filter.mp hx).1
  · apply pairwise_separable_iff.mpr
    refine ⟨?_, fun x hx y hy hxy => ?_⟩
    · unfold canonReps
      exact List.Pairwise.filter _ (nodup_range_nat r.data)
    · unfold canonReps at hx hy
      have hx' := List.mem_filter.mp hx
      have hy' := List.mem_filter.mp hy
      have hfx : hasEarlierCollapsedBool r x x = false := Bool.eq_false_iff.mpr (by
        intro ht; have h := hx'.2; simp [ht] at h)
      have hfy : hasEarlierCollapsedBool r y y = false := Bool.eq_false_iff.mpr (by
        intro ht; have h := hy'.2; simp [ht] at h)
      cases Nat.lt_or_gt_of_ne hxy with
      | inl hlt => exact (hasEarlierCollapsedBool_false_iff r y y).mp hfy x hlt
      | inr hgt => exact separable_symm.mp ((hasEarlierCollapsedBool_false_iff r x x).mp hfx y hgt)
  · intro d hd
    obtain ⟨x, _, hx_mem, hcol⟩ := exists_canonRep_le r r.data d hd hd
    exact ⟨x, hx_mem, hcol⟩

/-- Every representative list of `r` has length equal to `classCount r`. -/
theorem reps_length_eq_classCount {r : RungRegime} {xs : List Nat} (h : Reps r xs) :
    xs.length = classCount r :=
  class_rep_list_length_eq h (reps_canonReps r)

/-- Isomorphic regimes have equal `classCount`. -/
theorem classCount_iso {r s : RungRegime} (σ : Iso r s) :
    classCount r = classCount s := by
  obtain ⟨hreps, hlen⟩ := reps_iso σ (reps_canonReps r)
  have h1 := reps_length_eq_classCount hreps
  rw [hlen] at h1
  exact h1

theorem classCount_le_data (r : RungRegime) : classCount r ≤ r.data := by
  unfold classCount canonReps
  have hle := List.length_filter_le (fun x => !hasEarlierCollapsedBool r x x) (List.range r.data)
  rw [List.length_range] at hle
  exact hle

theorem classCount_pos_of_pos {r : RungRegime} (hd : 0 < r.data) : 1 ≤ classCount r := by
  obtain ⟨x, hx, _⟩ := (reps_canonReps r).2.2 0 hd
  exact List.length_pos_of_mem hx

theorem holdsTwo_iff_two_le_classCount (r : RungRegime) :
    HoldsTwo r ↔ 2 ≤ classCount r := by
  constructor
  · rintro ⟨d, d', hd, hd', hsep⟩
    obtain ⟨x, hx, hcx⟩ := (reps_canonReps r).2.2 d hd
    obtain ⟨y, hy, hcy⟩ := (reps_canonReps r).2.2 d' hd'
    have hxy : x ≠ y := by
      intro heq
      subst heq
      have hcol : collapsed r d d' :=
        (collapsed_equivalence r).2.2 d x d' hcx ((collapsed_equivalence r).2.1 d' x hcy)
      exact (collapsed_iff_not_separable r d d').mp hcol hsep
    have hnd : (canonReps r).Nodup := (pairwise_separable_iff.mp (reps_canonReps r).2.1).1
    have hsub : [x, y] ⊆ canonReps r := by
      intro z hz
      cases List.mem_cons.mp hz with
      | inl h1 => rw [h1]; exact hx
      | inr h2 => rw [List.mem_singleton.mp h2]; exact hy
    have hnd2 : ([x, y] : List Nat).Nodup :=
      List.nodup_cons.mpr ⟨fun hm => hxy (List.mem_singleton.mp hm), List.pairwise_singleton _ _⟩
    have hle := length_le_of_nodup_sub [x, y] (canonReps r) hnd2 hsub
    exact hle
  · intro h2
    exact holdsTwo_of_reps (reps_canonReps r) h2

/-! ## 3. Sharp Separation Controls and Mixed-Arity Finite Censuses -/

/-- All-same stake: assigns `.same` to every distinct pair `i ≠ j`, `.free` on the diagonal. -/
def allSameStake : Stake := fun i j => if i == j then .free else .same

/-- Negative control separating `hasDemandGeneralBool` from `UnaryCheckConverse.orderedHasDemandBool`
    on `RungIso.binaryForm` (`forms = [2]`) in both polarities:
    - Under `allApartStake`: `binaryForm` separates `(0, 1)` so `¬ HasDemand` and
      `hasDemandGeneralBool = false`, whereas `orderedHasDemandBool = true` (false positive).
    - Under `allSameStake`: `binaryForm` separates `(0, 1)` so `HasDemand` and
      `hasDemandGeneralBool = true`, whereas `orderedHasDemandBool = false` (false negative). -/
theorem binary_form_separates_general_from_unary_demand :
    wf binaryForm ∧
    separableGeneralBool binaryForm 0 1 = true ∧
    classCount binaryForm = 2 ∧
    hasDemandGeneralBool allApartStake binaryForm = false ∧
    ¬ HasDemand allApartStake binaryForm ∧
    orderedHasDemandBool allApartStake binaryForm = true ∧
    hasDemandGeneralBool allSameStake binaryForm = true ∧
    HasDemand allSameStake binaryForm ∧
    orderedHasDemandBool allSameStake binaryForm = false := by
  have hwf : wf binaryForm := by decide
  have hap : hasDemandGeneralBool allApartStake binaryForm = false := by decide
  have hsa : hasDemandGeneralBool allSameStake binaryForm = true := by decide
  refine ⟨hwf, by decide, by decide, hap, ?_, by decide, hsa,
    (hasDemandGeneralBool_iff_hasDemand allSameStake binaryForm).mp hsa, by decide⟩
  intro hd
  have ht := (hasDemandGeneralBool_iff_hasDemand allApartStake binaryForm).mpr hd
  rw [hap] at ht
  cases ht

/-- Executable mixed-arity `[1, 2]` census on `data = 2` (`2^6 = 64` rule-free instance tables
    × `4` rule subsets = `256` regimes):
    counts `(total, holdsTwoCount, apartDemandCount, sameDemandCount, unaryDivergences)`. -/
def mixedArityInstsData2 : List (Nat × List Nat) :=
  [(0, [0]), (0, [1]), (1, [0, 0]), (1, [0, 1]), (1, [1, 0]), (1, [1, 1])]

def mixedArityRules2 : List Nat := [0, 1]

def mixedArityData2Step (im rm : Nat) (acc : Nat × Nat × Nat × Nat × Nat) :
    Nat × Nat × Nat × Nat × Nat :=
  let (tot, twoC, apC, smC, divC) := acc
  let r : RungRegime := ⟨2, [1, 2], maskSublist mixedArityInstsData2 im,
    maskSublist mixedArityRules2 rm, []⟩
  let sep := separableGeneralBool r 0 1
  let cc := classCount r
  let hasAp := hasDemandGeneralBool allApartStake r
  let hasSm := hasDemandGeneralBool allSameStake r
  let unSep := unarySeparatedBool r 0 1
  let twoOk := decide (cc = 2) == sep
  ( tot + 1
  , if twoOk && sep then twoC + 1 else twoC
  , if hasAp then apC + 1 else apC
  , if hasSm then smC + 1 else smC
  , if sep != unSep then divC + 1 else divC )

def mixedArityData2Census : Nat × Nat × Nat × Nat × Nat :=
  (List.range 64).foldl (fun acc im =>
    (List.range 4).foldl (fun acc2 rm => mixedArityData2Step im rm acc2) acc) (0, 0, 0, 0, 0)

/-- General-context `data = 3, forms = [2]` (`512`-table) census using `separableGeneralBool`
    directly (`16` collapsed on `(0, 1)`, `496` separated on `(0, 1)`, matching
    `UnaryCheckConverse.binary_form_data3_census_512`). -/
def stepGenBinaryData3Mask (mask : Nat) (acc : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let (tot, col01, sep01) := acc
  let r : RungRegime := ⟨3, [2], maskSublist allBinaryInstsData3 mask, [], []⟩
  let s := separableGeneralBool r 0 1
  (tot + 1, if s then col01 else col01 + 1, if s then sep01 + 1 else sep01)

def genBinaryData3Inner : Nat → Nat → (Nat × Nat × Nat) → (Nat × Nat × Nat)
  | 0, _, acc => acc
  | k + 1, mask, acc => genBinaryData3Inner k (mask + 1) (stepGenBinaryData3Mask mask acc)

def genBinaryData3Outer : Nat → Nat → (Nat × Nat × Nat) → (Nat × Nat × Nat)
  | 0, _, acc => acc
  | b + 1, base, acc => genBinaryData3Outer b (base + 32) (genBinaryData3Inner 32 base acc)

def genBinaryData3Census : Nat × Nat × Nat :=
  genBinaryData3Outer 16 0 (0, 0, 0)

/-- Representative-list length invariance concrete fixture on `data = 3, forms = [1]` with
    `[(0, [0])]`, where `[0, 1]` and `[0, 2]` are distinct complete representative lists of
    identical length `2 = classCount`. -/
def repPairRegime : RungRegime := ⟨3, [1], [(0, [0])], [], []⟩

theorem rep_list_length_invariance_fixture :
    Reps repPairRegime [0, 1] ∧
    Reps repPairRegime [0, 2] ∧
    classCount repPairRegime = 2 ∧
    ([0, 1] : List Nat).length = ([0, 2] : List Nat).length := by
  refine ⟨?_, ?_, by decide, rfl⟩
  · rw [reps_iff_noDupCompleteReps]
    refine ⟨by decide, by decide, ?_, ?_⟩
    · intro x hx y hy hxy
      rw [← separableGeneralBool_iff_separable]
      revert x hx y hy hxy
      decide
    · intro d hd
      change d < 3 at hd
      have hcases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · refine ⟨0, by decide, (collapsedGeneralBool_iff_collapsed _ _ _).mp (by decide), ?_⟩
        intro y hy hcol
        have hcb := (collapsedGeneralBool_iff_collapsed _ _ _).mpr hcol
        revert y hy hcb; decide
      · refine ⟨1, by decide, (collapsedGeneralBool_iff_collapsed _ _ _).mp (by decide), ?_⟩
        intro y hy hcol
        have hcb := (collapsedGeneralBool_iff_collapsed _ _ _).mpr hcol
        revert y hy hcb; decide
      · refine ⟨1, by decide, (collapsedGeneralBool_iff_collapsed _ _ _).mp (by decide), ?_⟩
        intro y hy hcol
        have hcb := (collapsedGeneralBool_iff_collapsed _ _ _).mpr hcol
        revert y hy hcb; decide
  · rw [reps_iff_noDupCompleteReps]
    refine ⟨by decide, by decide, ?_, ?_⟩
    · intro x hx y hy hxy
      rw [← separableGeneralBool_iff_separable]
      revert x hx y hy hxy
      decide
    · intro d hd
      change d < 3 at hd
      have hcases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · refine ⟨0, by decide, (collapsedGeneralBool_iff_collapsed _ _ _).mp (by decide), ?_⟩
        intro y hy hcol
        have hcb := (collapsedGeneralBool_iff_collapsed _ _ _).mpr hcol
        revert y hy hcb; decide
      · refine ⟨2, by decide, (collapsedGeneralBool_iff_collapsed _ _ _).mp (by decide), ?_⟩
        intro y hy hcol
        have hcb := (collapsedGeneralBool_iff_collapsed _ _ _).mpr hcol
        revert y hy hcb; decide
      · refine ⟨2, by decide, (collapsedGeneralBool_iff_collapsed _ _ _).mp (by decide), ?_⟩
        intro y hy hcol
        have hcb := (collapsedGeneralBool_iff_collapsed _ _ _).mpr hcol
        revert y hy hcb; decide

theorem mixed_arity_and_binary_data3_censuses :
    genBinaryData3Census = (512, 16, 496) ∧
    mixedArityData2Census.1 = 256 ∧
    mixedArityData2Census.2.1 + mixedArityData2Census.2.2.1 = 256 := by
  decide +kernel

end WitnessedDifference.RungDemandAndClassCount
