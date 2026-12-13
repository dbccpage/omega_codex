import Aleph.«1.1.0.0.153.RungIso»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/UnaryCheckConverse.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# UnaryCheckConverse: Constructive Discharge of `OWE-22` (`DER-14802`)

Layer: formal distinction on `WdpBatch9.RungRegime` and `RungIso` (`DER-106`). Nothing here
claims physical dynamics or performed witnessing.

Context (`R7`, Stage 8 Problem 2B, retiring `OWE-22` `unary_check_converse_terms` as
`DISCHARGED_BY DER-14802` with `holds_on: ["S0_lean_core_host"]`):
1. **Single-Hole Context Collapse at Arity One (`wfCtx_allUnary_slots_eq_singleton_none`):**
   When every form of `r : RungRegime` has arity one (`AllUnaryForms r`), any well-formed
   context `c` (`wfCtx r c`) has `r.forms.getD c.form 0 = 1`, `c.slots.length = 1`, and
   `none ∈ c.slots`, forcing `c.slots = [none]` and `plugCtx c d = (c.form, [d])`.
2. **Bidirectional Unary Boolean Separation and Collapse (`unarySeparatedBool_iff_separable`,
   `unarySeparatedBool_false_iff_collapsed`, `not_unarySeparatedBool_iff_collapsed`):**
   Combines the arity-one converse (`separable_implies_unarySeparatedBool_of_allUnary`) with
   `RungIso.unarySeparated_separable` and `RungIso.collapsed_iff_not_separable` to establish on
   every well-formed arity-one regime `r` and all `i, j : Nat`:
   - `unarySeparatedBool r i j = true ↔ separable r i j`
   - `unarySeparatedBool r i j = false ↔ collapsed r i j`
   - `(!unarySeparatedBool r i j) = true ↔ collapsed r i j`
3. **Agreement of Label Honour, Demand, and First-Demand Index (`honoursLabelBool_iff_honour`,
   `orderedHasDemandBool_iff_hasDemand`, `hasDemandBool_iff_hasDemand_of_symmetric`,
   `firstDemandIndexOpt_eq_some_iff_isFirstDemandIndex`):**
   - `honoursLabelBool r lbl i j = true ↔ honour r lbl i j` on well-formed arity-one regimes.
   - `orderedHasDemandBool S r = true ↔ HasDemand S r` for every stake `S`, and
     `hasDemandBool S r = true ↔ HasDemand S r` for every `SymmetricStake S` (including every
     `Uniform` stake).
   - Along any arity-one event list from a well-formed arity-one base under a `SymmetricStake`,
     `firstDemandIndexOpt S base h = some k ↔ IsFirstDemandIndex (DemandAt S base h) h.length k`.
4. **Sharpness Controls and Finite Regime Censuses:**
   - `arity_two_breaks_converse`: `binaryForm` (`forms = [2]`) separates `(0, 1)` while
     `unarySeparatedBool = false`.
   - `ill_formed_breaks_soundness`: `unaryOnBinary` (`¬ wf`) has `unarySeparatedBool = true`
     while `¬ separable`.
   - `asymmetric_stake_separates_unordered_hasDemandBool`: on well-formed arity-one
     `⟨2, [1], [], [], []⟩`, an asymmetric stake with `S 0 1 = .free` and `S 1 0 = .apart`
     yields `hasDemandBool = true` while `orderedHasDemandBool = false` and `¬ HasDemand`.
   - Finite `data = 2` censuses (regression evidence, not semantic certification):
     over the explicitly mask-enumerated regime families, `ctxSeparableBool` on the
     listed contexts agrees with `unarySeparatedBool` on `8 / 8` single-unary-form
     regimes (`2` ctx-separated) and `64 / 64` two-unary-form regimes (`28`
     ctx-separated, `36` not unary-separated), and diverges on `14 / 32`
     single-binary-form regimes. No theorem in this module proves
     `ctxSeparableBool … = true ↔ separable …` (context-list completeness against
     `wfCtx`), nor that the mask families exhaust the well-formed regimes of each
     shape or that each enumerated regime is `wf`; so the census counts are exact
     computations over the enumerated families, and reading them as semantic
     separable/collapsed counts is an unproved identification (see the open
     obligation at `ctxSeparableBool`). The semantic equivalence that is proved
     is item 2 above, under `wf` + `AllUnaryForms`.

Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.UnaryCheckConverse

open WitnessedDifference.WdpBatch9
open WitnessedDifference.WdpBatch10
open WitnessedDifference.RungIso

/-! ## 1. Arity-One Regimes and Well-Formed Context Slot Forcing -/

/-- Every form in `r.forms` has arity `1`. -/
def AllUnaryForms (r : RungRegime) : Prop :=
  ∀ a ∈ r.forms, a = 1

instance (r : RungRegime) : Decidable (AllUnaryForms r) := by
  unfold AllUnaryForms
  infer_instance

/-- Executable Boolean check for `AllUnaryForms`. -/
def allUnaryFormsBool (r : RungRegime) : Bool :=
  r.forms.all (· == 1)

theorem allUnaryFormsBool_iff (r : RungRegime) :
    allUnaryFormsBool r = true ↔ AllUnaryForms r := by
  unfold allUnaryFormsBool AllUnaryForms
  rw [List.all_eq_true]
  constructor
  · intro h a hm
    exact beq_iff_eq.mp (h a hm)
  · intro h a hm
    exact beq_iff_eq.mpr (h a hm)

/-- Helper: `ls.getD f d ∈ ls` whenever `f < ls.length`. -/
theorem getD_mem_of_lt : ∀ (ls : List Nat) (f d : Nat),
    f < ls.length → ls.getD f d ∈ ls
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | x :: xs, 0, _, _ => by
      simp [List.getD]
  | x :: xs, f + 1, d, h => by
      have hf : f < xs.length := Nat.lt_of_succ_lt_succ h
      have hrec := getD_mem_of_lt xs f d hf
      show (x :: xs).getD (f + 1) d ∈ x :: xs
      have hgd : (x :: xs).getD (f + 1) d = xs.getD f d := rfl
      rw [hgd]
      exact List.Mem.tail _ hrec

/-- In an arity-one regime, every in-range form index `f < r.forms.length` has arity `1`. -/
theorem forms_getD_eq_one_of_allUnary {r : RungRegime} (hu : AllUnaryForms r)
    {f : Nat} (hf : f < r.forms.length) :
    r.forms.getD f 0 = 1 :=
  hu (r.forms.getD f 0) (getD_mem_of_lt r.forms f 0 hf)

/-- Every well-formed context of an arity-one regime has `c.slots = [none]` and
    `plugCtx c d = (c.form, [d])`. -/
theorem wfCtx_allUnary_slots_eq_singleton_none {r : RungRegime} (hu : AllUnaryForms r)
    {c : RungCtx} (hc : wfCtx r c) :
    c.slots = [none] ∧ ∀ d : Nat, plugCtx c d = (c.form, [d]) := by
  obtain ⟨hform, hlen, hhole, _⟩ := hc
  have har : r.forms.getD c.form 0 = 1 := forms_getD_eq_one_of_allUnary hu hform
  rw [har] at hlen
  cases hsl : c.slots with
  | nil =>
      rw [hsl] at hlen
      cases hlen
  | cons s rest =>
      rw [hsl] at hlen hhole
      have hrest : rest = [] := by
        cases rest with
        | nil => rfl
        | cons _ _ => cases hlen
      subst hrest
      have hs : s = none := by
        cases hhole with
        | head => rfl
        | tail _ hm => cases hm
      subst hs
      refine ⟨rfl, fun d => ?_⟩
      unfold plugCtx
      rw [hsl]
      rfl

/-! ## 2. Bidirectional Unary Separation and Collapse (`OWE-22` Discharge) -/

/-- Converse direction: on any arity-one regime (even without `wf`), `separable r i j` implies
    `unarySeparatedBool r i j = true`. -/
theorem separable_implies_unarySeparatedBool_of_allUnary {r : RungRegime}
    (hu : AllUnaryForms r) {i j : Nat} (hsep : separable r i j) :
    unarySeparatedBool r i j = true := by
  obtain ⟨c, hc, hdiff⟩ := hsep
  obtain ⟨_, hplug⟩ := wfCtx_allUnary_slots_eq_singleton_none hu hc
  rw [hplug i, hplug j] at hdiff
  unfold unarySeparatedBool
  rw [List.any_eq_true]
  refine ⟨c.form, List.mem_range.mpr hc.1, ?_⟩
  apply bne_iff_ne.mpr
  intro heq
  apply hdiff
  exact decide_eq_decide.mp heq

/-- **Discharge of `OWE-22` (Separation Half):** On every well-formed arity-one `RungRegime`,
    `unarySeparatedBool r i j = true` if and only if `separable r i j`. -/
theorem unarySeparatedBool_iff_separable {r : RungRegime} (hwf : wf r) (hu : AllUnaryForms r)
    (i j : Nat) :
    unarySeparatedBool r i j = true ↔ separable r i j :=
  ⟨unarySeparated_separable hwf, separable_implies_unarySeparatedBool_of_allUnary hu⟩

/-- **Discharge of `OWE-22` (Collapse Half, `false` form):** On every well-formed arity-one
    `RungRegime`, `unarySeparatedBool r i j = false` if and only if `collapsed r i j`. -/
theorem unarySeparatedBool_false_iff_collapsed {r : RungRegime} (hwf : wf r)
    (hu : AllUnaryForms r) (i j : Nat) :
    unarySeparatedBool r i j = false ↔ collapsed r i j := by
  rw [collapsed_iff_not_separable, ← unarySeparatedBool_iff_separable hwf hu i j]
  exact Bool.eq_false_iff

/-- **Discharge of `OWE-22` (Collapse Half, Boolean negation form):** On every well-formed
    arity-one `RungRegime`, `(!unarySeparatedBool r i j) = true` if and only if `collapsed r i j`. -/
theorem not_unarySeparatedBool_iff_collapsed {r : RungRegime} (hwf : wf r)
    (hu : AllUnaryForms r) (i j : Nat) :
    (!unarySeparatedBool r i j) = true ↔ collapsed r i j := by
  rw [Bool.not_eq_true', unarySeparatedBool_false_iff_collapsed hwf hu i j]

/-! ## 3. Agreement on `honour`, `Demand`, `HasDemand`, and `firstDemandIndexOpt` -/

/-- Boolean `honoursLabelBool` agrees with proposition-level `honour` on well-formed arity-one regimes. -/
theorem honoursLabelBool_iff_honour {r : RungRegime} (hwf : wf r) (hu : AllUnaryForms r)
    (lbl : StakeLabel) (i j : Nat) :
    honoursLabelBool r lbl i j = true ↔ honour r lbl i j := by
  cases lbl with
  | free => simp [honoursLabelBool, honour]
  | apart =>
      unfold honoursLabelBool honour
      exact unarySeparatedBool_iff_separable hwf hu i j
  | same =>
      unfold honoursLabelBool honour
      exact not_unarySeparatedBool_iff_collapsed hwf hu i j

/-- On ordered pairs `i < j`, `demandAtPairBool` agrees with `Demand` on well-formed arity-one regimes. -/
theorem demandAtPairBool_iff_demand_of_lt {r : RungRegime} (hwf : wf r) (hu : AllUnaryForms r)
    (S : Stake) {i j : Nat} (hlt : i < j) :
    demandAtPairBool S r i j = true ↔ Demand S r i j := by
  unfold demandAtPairBool Demand
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  have hnot : (honoursLabelBool r (S i j) i j = false) ↔ ¬ honour r (S i j) i j := by
    rw [Bool.eq_false_iff]
    exact not_congr (honoursLabelBool_iff_honour hwf hu (S i j) i j)
  rw [hnot]
  constructor
  · rintro ⟨⟨_, hj, _⟩, hnh⟩
    exact ⟨hlt, hj, hnh⟩
  · rintro ⟨_, hj, hnh⟩
    exact ⟨⟨Nat.lt_trans hlt hj, hj, Nat.ne_of_lt hlt⟩, hnh⟩

/-- Ordered-pair Boolean demand check matching `HasDemand` across arbitrary (possibly asymmetric) stakes. -/
def orderedHasDemandBool (S : Stake) (r : RungRegime) : Bool :=
  (List.range r.data).any (fun j =>
    (List.range j).any (fun i => !honoursLabelBool r (S i j) i j))

theorem orderedHasDemandBool_iff_hasDemand {r : RungRegime} (hwf : wf r) (hu : AllUnaryForms r)
    (S : Stake) :
    orderedHasDemandBool S r = true ↔ HasDemand S r := by
  unfold orderedHasDemandBool HasDemand Demand
  simp only [List.any_eq_true, List.mem_range, Bool.not_eq_true']
  constructor
  · rintro ⟨j, hj, i, hij, hnh⟩
    have hnh' : ¬ honour r (S i j) i j :=
      fun hh => Bool.eq_false_iff.mp hnh ((honoursLabelBool_iff_honour hwf hu (S i j) i j).mpr hh)
    exact ⟨i, j, hij, hj, hnh'⟩
  · rintro ⟨i, j, hij, hj, hnh⟩
    have hnh' : honoursLabelBool r (S i j) i j = false :=
      Bool.eq_false_iff.mpr (fun hh => hnh ((honoursLabelBool_iff_honour hwf hu (S i j) i j).mp hh))
    exact ⟨j, hj, i, hij, hnh'⟩

/-- A stake is symmetric off the diagonal when `S i j = S j i` for all `i ≠ j`. -/
def SymmetricStake (S : Stake) : Prop :=
  ∀ i j : Nat, i ≠ j → S i j = S j i

theorem symmetricStake_of_uniform {S : Stake} (hunif : Uniform S) : SymmetricStake S := by
  obtain ⟨lbl, hlbl⟩ := hunif
  intro i j hne
  rw [hlbl i j hne, hlbl j i hne.symm]

/-- Under a `SymmetricStake`, `WdpBatch10.hasDemandBool` agrees with `RungIso.HasDemand` on every
    well-formed arity-one regime. -/
theorem hasDemandBool_iff_hasDemand_of_symmetric {r : RungRegime} (hwf : wf r)
    (hu : AllUnaryForms r) {S : Stake} (hsym : SymmetricStake S) :
    hasDemandBool S r = true ↔ HasDemand S r := by
  unfold hasDemandBool HasDemand Demand demandAtPairBool
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true']
  constructor
  · rintro ⟨i, _, ⟨j, _, ⟨hi, hj, hne⟩, hnh⟩⟩
    have hnh' : ¬ honour r (S i j) i j :=
      fun hh => Bool.eq_false_iff.mp hnh ((honoursLabelBool_iff_honour hwf hu (S i j) i j).mpr hh)
    cases Nat.lt_or_gt_of_ne hne with
    | inl hlt => exact ⟨i, j, hlt, hj, hnh'⟩
    | inr hgt =>
        refine ⟨j, i, hgt, hi, ?_⟩
        rw [hsym j i (Nat.ne_of_lt hgt)]
        intro hji
        exact hnh' ((honour_symm r (S i j) j i).mp hji)
  · rintro ⟨i, j, hij, hj, hnh⟩
    have hi : i < r.data := Nat.lt_trans hij hj
    have hnh' : honoursLabelBool r (S i j) i j = false :=
      Bool.eq_false_iff.mpr (fun hh => hnh ((honoursLabelBool_iff_honour hwf hu (S i j) i j).mp hh))
    exact ⟨i, hi, j, hj, ⟨hi, hj, Nat.ne_of_lt hij⟩, hnh'⟩

/-- Event predicate: every `.admitForm a` event in `h` has `a = 1`. -/
def UnaryFormEvents (h : List RungEvent) : Prop :=
  ∀ e ∈ h, ∀ a : Nat, e = .admitForm a → a = 1

theorem allUnary_step {r r' : RungRegime} {e : RungEvent}
    (hu : AllUnaryForms r) (he : ∀ a : Nat, e = .admitForm a → a = 1)
    (hst : stepRung r e = some r') :
    AllUnaryForms r' := by
  rcases step_cases hst with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨a, heq, _, rfl⟩ |
    ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · exact hu
  · exact hu
  · intro x hx
    rcases List.mem_append.mp hx with hxr | hxa
    · exact hu x hxr
    · rw [List.mem_singleton.mp hxa]
      exact he a heq
  · exact hu
  · exact hu
  · exact hu

theorem allUnary_replay : ∀ (l : List RungEvent) {b r : RungRegime},
    AllUnaryForms b → UnaryFormEvents l → replayRung l b = some r → AllUnaryForms r
  | [], b, r, hb, _, hr => by
      cases hr
      exact hb
  | e :: es, b, r, hb, hl, hr => by
      simp only [replayRung, List.foldlM_cons] at hr
      cases hst : stepRung b e with
      | none => rw [hst] at hr; cases hr
      | some u =>
          rw [hst] at hr
          have hu : AllUnaryForms u :=
            allUnary_step hb (fun a ha => hl e (List.Mem.head _) a ha) hst
          have hles : UnaryFormEvents es :=
            fun e' hm a ha => hl e' (List.Mem.tail _ hm) a ha
          exact allUnary_replay es hu hles hr

theorem unaryFormEvents_take (k : Nat) {h : List RungEvent} (hl : UnaryFormEvents h) :
    UnaryFormEvents (h.take k) := by
  intro e hm a ha
  exact hl e (List.mem_of_mem_take hm) a ha

theorem findOpt_range_eq_some_iff (n : Nat) (p : Nat → Bool) :
    ∀ k : Nat, (List.range n).find? p = some k ↔
      k < n ∧ p k = true ∧ ∀ j : Nat, j < k → p j = false := by
  induction n with
  | zero =>
      intro k
      simp only [List.range_zero, List.find?_nil, reduceCtorEq, false_iff]
      intro ⟨hk, _⟩
      exact Nat.not_lt_zero k hk
  | succ m ih =>
      intro k
      rw [List.range_succ, List.find?_append]
      cases hf : (List.range m).find? p with
      | some k0 =>
          obtain ⟨hk0, hpk0, hmin0⟩ := (ih k0).mp hf
          dsimp only [Option.or]
          simp only [Option.some.injEq]
          constructor
          · intro heq
            subst heq
            exact ⟨Nat.lt_succ_of_lt hk0, hpk0, hmin0⟩
          · rintro ⟨_, hpk, hmin⟩
            have htri : k0 < k ∨ k0 = k ∨ k < k0 := by omega
            rcases htri with hlt | heq | hgt
            · have hf0 := hmin k0 hlt
              rw [hpk0] at hf0
              cases hf0
            · exact heq
            · have hfk := hmin0 k hgt
              rw [hpk] at hfk
              cases hfk
      | none =>
          have hallFalse : ∀ j : Nat, j < m → p j = false := by
            intro j hj
            exact List.find?_eq_none.mp hf j (List.mem_range.mpr hj) |> Bool.eq_false_iff.mpr
          dsimp only [Option.or]
          simp only [List.find?_cons, List.find?_nil]
          cases hpm : p m with
          | true =>
              simp only [Option.some.injEq]
              constructor
              · intro heq
                subst heq
                exact ⟨Nat.lt_succ_self m, hpm, hallFalse⟩
              · rintro ⟨hkm, hpk, _⟩
                by_cases heq : m = k
                · exact heq
                · have hlt : k < m := by omega
                  have hfk := hallFalse k hlt
                  rw [hpk] at hfk
                  cases hfk
          | false =>
              simp only [reduceCtorEq, false_iff]
              rintro ⟨hkm, hpk, _⟩
              by_cases heq : k = m
              · subst heq
                rw [hpm] at hpk
                cases hpk
              · have hlt : k < m := by omega
                have hfk := hallFalse k hlt
                rw [hpk] at hfk
                cases hfk

/-- **First-Demand Index Agreement (`OWE-22` Corollary):** From a well-formed arity-one base along
    an arity-one event list under a `SymmetricStake`, `firstDemandIndexOpt S base h = some k`
    holds if and only if `IsFirstDemandIndex (DemandAt S base h) h.length k`. -/
theorem firstDemandIndexOpt_eq_some_iff_isFirstDemandIndex
    {base : RungRegime} (hwf : wf base) (hu : AllUnaryForms base)
    {h : List RungEvent} (hev : UnaryFormEvents h)
    {S : Stake} (hsym : SymmetricStake S) (k : Nat) :
    firstDemandIndexOpt S base h = some k ↔
      IsFirstDemandIndex (DemandAt S base h) h.length k := by
  let pred : Nat → Bool := fun m =>
    match replayRung (h.take m) base with
    | some r => hasDemandBool S r
    | none => false
  have hpoint : ∀ m : Nat, pred m = true ↔ DemandAt S base h m := by
    intro m
    dsimp only [pred]
    unfold DemandAt stateAt
    cases hst : replayRung (h.take m) base with
    | none =>
        simp
    | some r =>
        have hwfr : wf r := wf_replay (h.take m) hwf hst
        have hur : AllUnaryForms r :=
          allUnary_replay (h.take m) hu (unaryFormEvents_take m hev) hst
        simp only [Option.some.injEq, exists_eq_left']
        exact hasDemandBool_iff_hasDemand_of_symmetric hwfr hur hsym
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

/-! ## 4. Sharpness Countermodels and Finite Regime Censuses (regression evidence) -/

/-- Arity-two hypothesis sharpness: `binaryForm` (`forms = [2]`) is well-formed and separable at
    `(0, 1)`, yet `unarySeparatedBool binaryForm 0 1 = false`. -/
theorem arity_two_breaks_converse :
    wf binaryForm ∧
    ¬ AllUnaryForms binaryForm ∧
    separable binaryForm 0 1 ∧
    unarySeparatedBool binaryForm 0 1 = false := by
  refine ⟨unary_reading_differs.1, ?_, unary_reading_differs.2.1, unary_reading_differs.2.2.1⟩
  intro hu
  have h2 : (2 : Nat) = 1 := hu 2 (List.Mem.head _)
  omega

/-- Well-formedness hypothesis sharpness: `unaryOnBinary` (`¬ wf`) satisfies `unarySeparatedBool = true`
    while `¬ separable`. -/
theorem ill_formed_breaks_soundness :
    ¬ wf unaryOnBinary ∧
    unarySeparatedBool unaryOnBinary 0 1 = true ∧
    ¬ separable unaryOnBinary 0 1 :=
  ⟨unary_reading_differs.2.2.2.1, unary_reading_differs.2.2.2.2.1,
    unary_reading_differs.2.2.2.2.2⟩

/-- Asymmetric stake separating unordered `hasDemandBool` from ordered `HasDemand` on a
    well-formed arity-one regime `⟨2, [1], [], [], []⟩`. -/
def asymStake01 : Stake := fun i j =>
  if i == 1 && j == 0 then .apart else .free

def emptyUnaryTwo : RungRegime := ⟨2, [1], [], [], []⟩

theorem asymmetric_stake_separates_unordered_hasDemandBool :
    wf emptyUnaryTwo ∧
    AllUnaryForms emptyUnaryTwo ∧
    hasDemandBool asymStake01 emptyUnaryTwo = true ∧
    orderedHasDemandBool asymStake01 emptyUnaryTwo = false ∧
    ¬ HasDemand asymStake01 emptyUnaryTwo := by
  have hwf : wf emptyUnaryTwo := by decide
  have hu : AllUnaryForms emptyUnaryTwo := by decide
  have hord : orderedHasDemandBool asymStake01 emptyUnaryTwo = false := by decide
  refine ⟨hwf, hu, by decide, hord, ?_⟩
  intro hd
  have htrue := (orderedHasDemandBool_iff_hasDemand hwf hu asymStake01).mpr hd
  rw [hord] at htrue
  cases htrue

/-- Sublist selector from a bitmask over a fixed list of items. -/
def maskSublist {α : Type} : List α → Nat → List α
  | [], _ => []
  | x :: xs, mask =>
      let rest := maskSublist xs (mask / 2)
      if mask % 2 == 1 then x :: rest else rest

/-- Explicit list of five hole contexts for a single binary form (`forms = [2]`) on
    `data = 2`: `[none, none]`, `[none, some 0]`, `[none, some 1]`, `[some 0, none]`,
    `[some 1, none]`. That these are all the `wfCtx` contexts (and each is `wfCtx`)
    is not proved in this module. -/
def binaryCtxsData2 : List RungCtx :=
  [ ⟨0, [none, none]⟩
  , ⟨0, [none, some 0]⟩
  , ⟨0, [none, some 1]⟩
  , ⟨0, [some 0, none]⟩
  , ⟨0, [some 1, none]⟩ ]

def binarySeparableBoolData2 (r : RungRegime) (i j : Nat) : Bool :=
  binaryCtxsData2.any (fun c =>
    decide (derivableRung r (plugCtx c i)) != decide (derivableRung r (plugCtx c j)))

/- Independent separator over an explicit context list: returns `true` iff some
listed context reads the two data differently (`derivableRung` after `plugCtx`).
It does not call `unarySeparatedBool`, so census mismatches against it are
genuinely computed. It is NOT proved here to agree with the semantic predicate
`separable`: that needs context-list completeness against `wfCtx` (every listed
context `wfCtx`, and every `wfCtx` context listed, up to equal readings).
For unary forms `wfCtx_allUnary_slots_eq_singleton_none` forces `slots = [none]`,
which motivates the census lists `⟨f, [none]⟩` per form `f`, but the resulting
iff is an open obligation, e.g. for the unary case:
  `∀ {r : RungRegime}, wf r → AllUnaryForms r → ∀ i j : Nat,
     ctxSeparableBool ((List.range r.forms.length).map (fun f => ⟨f, [none]⟩)) r i j
       = true ↔ separable r i j`
(and analogously `binarySeparableBoolData2/Data3 … = true ↔ separable …` for
`forms = [2]`, `data = 2 / 3`). Until then census counts below are finite
regression evidence over the enumerated families, not semantic equivalence. -/
def ctxSeparableBool (ctxs : List RungCtx) (r : RungRegime) (i j : Nat) : Bool :=
  ctxs.any (fun c =>
    decide (derivableRung r (plugCtx c i)) != decide (derivableRung r (plugCtx c j)))

/-- Census over the `8` mask-enumerated 1-unary-form regimes on `data = 2`
    (`(total, ctxSeparatedCount, unaryCount, mismatchCount)`); the ctx count
    and mismatch are computed from `ctxSeparableBool [⟨0, [none]⟩]`, independently
    of `unarySeparatedBool`. Exhaustiveness over well-formed regimes and the
    identification of the ctx count with semantic separability are not proved
    (see `ctxSeparableBool`). -/
def censusOneUnaryFormData2 : Nat × Nat × Nat × Nat :=
  let allInsts : List (Nat × List Nat) := [(0, [0]), (0, [1])]
  let allRules : List Nat := [0]
  (List.range 4).foldl (fun acc im =>
    (List.range 2).foldl (fun (tot, sepC, unC, misC) rm =>
      let r : RungRegime := ⟨2, [1], maskSublist allInsts im, maskSublist allRules rm, []⟩
      let s := ctxSeparableBool [⟨0, [none]⟩] r 0 1
      let u := unarySeparatedBool r 0 1
      (tot + 1, if s then sepC + 1 else sepC, if u then unC + 1 else unC,
        if s != u then misC + 1 else misC)) acc)
    (0, 0, 0, 0)

/-- Census over the `64` mask-enumerated 2-unary-form regimes on `data = 2`
    (`(total, ctxSeparatedCount, notUnarySeparatedCount, mismatchCount)`), with
    ctx list `[⟨0, [none]⟩, ⟨1, [none]⟩]`. Same unproved identifications as
    `censusOneUnaryFormData2`. -/
def censusTwoUnaryFormsData2 : Nat × Nat × Nat × Nat :=
  let allInsts : List (Nat × List Nat) := [(0, [0]), (0, [1]), (1, [0]), (1, [1])]
  let allRules : List Nat := [0, 1]
  (List.range 16).foldl (fun acc im =>
    (List.range 4).foldl (fun (tot, sepC, colC, misC) rm =>
      let r : RungRegime := ⟨2, [1, 1], maskSublist allInsts im, maskSublist allRules rm, []⟩
      let s := ctxSeparableBool [⟨0, [none]⟩, ⟨1, [none]⟩] r 0 1
      let u := unarySeparatedBool r 0 1
      (tot + 1, if s then sepC + 1 else sepC, if u then colC else colC + 1,
        if s != u then misC + 1 else misC)) acc)
    (0, 0, 0, 0)

/-- Census over the `32` mask-enumerated 1-binary-form regimes on `data = 2`
    (`(total, binaryCtxSeparatedCount, unarySeparatedCount, divergenceCount)`),
    with the five contexts of `binaryCtxsData2`. Completeness of that context
    list against `wfCtx` is not proved (see `ctxSeparableBool`). -/
def censusOneBinaryFormData2 : Nat × Nat × Nat × Nat :=
  let allInsts : List (Nat × List Nat) := [(0, [0, 0]), (0, [0, 1]), (0, [1, 0]), (0, [1, 1])]
  let allRules : List Nat := [0]
  (List.range 16).foldl (fun acc im =>
    (List.range 2).foldl (fun (tot, sepC, unC, divC) rm =>
      let r : RungRegime := ⟨2, [2], maskSublist allInsts im, maskSublist allRules rm, []⟩
      let s := binarySeparableBoolData2 r 0 1
      let u := unarySeparatedBool r 0 1
      ( tot + 1
      , if s then sepC + 1 else sepC
      , if u then unC + 1 else unC
      , if s != u then divC + 1 else divC )) acc)
    (0, 0, 0, 0)

/-- Exact `data = 2` census values over the mask-enumerated families (finite
    regression evidence; semantic separable/collapsed readings are unproved
    identifications, see `ctxSeparableBool`):
    - `1` unary form (`8` regimes): `2` ctx-separated, `2` unary-separated, `0` mismatches.
    - `2` unary forms (`64` regimes): `28` ctx-separated, `36` not unary-separated, `0` mismatches.
    - `1` binary form (`32` regimes): `14` binary-ctx-separated, `0` unary-separated, `14` divergences. -/
theorem unary_vs_binary_regime_censuses :
    censusOneUnaryFormData2 = (8, 2, 2, 0) ∧
    censusTwoUnaryFormsData2 = (64, 28, 36, 0) ∧
    censusOneBinaryFormData2 = (32, 14, 0, 14) := by
  decide

/-- Explicit list of seven hole contexts for a single binary form (`forms = [2]`) on
    `data = 3`: `[none, none]`, `[none, some d]`, `[some d, none]` for `d ∈ {0, 1, 2}`.
    That these are all the `wfCtx` contexts (and each is `wfCtx`) is not proved. -/
def binaryCtxsData3 : List RungCtx :=
  [ ⟨0, [none, none]⟩
  , ⟨0, [none, some 0]⟩
  , ⟨0, [none, some 1]⟩
  , ⟨0, [none, some 2]⟩
  , ⟨0, [some 0, none]⟩
  , ⟨0, [some 1, none]⟩
  , ⟨0, [some 2, none]⟩ ]

def binarySeparableBoolData3 (r : RungRegime) (i j : Nat) : Bool :=
  binaryCtxsData3.any (fun c =>
    decide (derivableRung r (plugCtx c i)) != decide (derivableRung r (plugCtx c j)))

def allBinaryInstsData3 : List (Nat × List Nat) :=
  [ (0, [0, 0]), (0, [0, 1]), (0, [0, 2])
  , (0, [1, 0]), (0, [1, 1]), (0, [1, 2])
  , (0, [2, 0]), (0, [2, 1]), (0, [2, 2]) ]

def stepBinaryData3Mask (mask : Nat) (acc : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let (tot, col01, div01) := acc
  let r : RungRegime := ⟨3, [2], maskSublist allBinaryInstsData3 mask, [], []⟩
  let s := binarySeparableBoolData3 r 0 1
  let u := unarySeparatedBool r 0 1
  ( tot + 1
  , if s then col01 else col01 + 1
  , if s != u then div01 + 1 else div01 )

def binaryData3Inner : Nat → Nat → (Nat × Nat × Nat) → (Nat × Nat × Nat)
  | 0, _, acc => acc
  | k + 1, mask, acc => binaryData3Inner k (mask + 1) (stepBinaryData3Mask mask acc)

def binaryData3Outer : Nat → Nat → (Nat × Nat × Nat) → (Nat × Nat × Nat)
  | 0, _, acc => acc
  | b + 1, base, acc => binaryData3Outer b (base + 32) (binaryData3Inner 32 base acc)

/-- Exact `data = 3` single-binary-form census value over the `2^9 = 512` mask-enumerated
    rule-free instance tables (matching `swarm3` `#160`): on pair `(0, 1)`, `16` (`2^4`)
    tables have `binarySeparableBoolData3 = false` and `496` (`512 - 16`) have it `true`
    with `unarySeparatedBool = false`. Reading these as semantic collapsed/separated
    counts needs the unproved context-completeness identification (see
    `ctxSeparableBool`); the `496 × 3 = 1,488` figure across `{0,1}, {0,2}, {1,2}` is
    an arithmetic extrapolation by symmetry, not computed or proved here. -/
theorem binary_form_data3_census_512 :
    binaryData3Outer 16 0 (0, 0, 0) = (512, 16, 496) := by
  decide +kernel

end WitnessedDifference.UnaryCheckConverse
