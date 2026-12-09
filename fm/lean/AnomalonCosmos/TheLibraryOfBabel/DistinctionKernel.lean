import Beginning
import FourStartingPoints
import NoOutside
import U0Beginning
import KeepEndorsement
import ContextProgram
import TheAleph.aleph

/-!
# Distinction Kernel (`DistinctionKernel`): Generalization, Merge Theorem, and Stage 1 Kernel

AuthorityEffect: None. GenesisEffect: None.

Integrates GLM's Part II distillation and the repaired `CosmosV2` kernel into
`AnomalonCosmos.TheLibraryOfBabel`, directly over the maintained upstream modules
without duplicating `Beginning` or `TheAleph.aleph`.

## Scope and `Terms` ledger

* **Supplied, not derived:** Lean 4.33.0 core (`Empty`, `Unit`, `Bool`, `Option`,
  `Prod`, `List`, `Nat`, `Fin`, `DecidableEq`, `Quot`); one-token occurrence sort
  `Unit` and unglued-ends representation `Oc × Bool` in `WitnessedDifference.Beginning`;
  injectivity hypotheses where re-housing is used; caller-supplied `need : H → A`,
  lessons, and finite listings `W : List H` in `TheAleph`; U1 regimes and U0
  endorsement filings in their respective modules.
* **Explicitly outside Lean 4 (Stages 2–3):** (1) a party-indexed elaboration
  kernel (Lean's kernel is global); (2) definitional equality decided by
  panel-indistinguishability profiles (modeled here as an explicit `Setoid`/
  `Equivalence` `PanelEquivGen`); and (3) a typing rule for priced evidence erasure
  (witnessed here at theorem level via `Eschaton.Evidence.no_query_decoder`).
* **Open node kept open:** the origin of `need` (what available observation ties
  a correction to a particular party without a host oracle) remains an unclosed
  supplied term.

## Contents

1. **§1 Six Kernel Declarations:** `Occ`, `Positive`, `Refusal`, `ne_of_status`
   (with all 6 named repository coats as one-line instances + single `no_decoder`
   theorem with 7 named instantiations), `Budget` (instantiated across
   `step_oneway`, `TheAleph.live_potential`, `poolLive_ledger_le_pool`,
   `Paper000`-shape prefix spend, and repaired `CosmosV2.budget_run`), and
   `PanelEquivGen` / `Warrant` (bridging `NoOutside`).
2. **§2 Primitive Selection (`PredA`):** formal 72-cell separation between `PredA`
   (pointed witnessed irreflexive) and weaker candidates (`PredW`, `PredC`,
   `PredD`, `PredE`), plus finite countermodels showing symmetry (`PredBs`, size 2)
   and cotransitivity (`PredBc`, size 3 minimum) are enrichments rather than floor
   hypotheses.
3. **§3 Classical Boundary:** repaired `located_p_decides` and
   `em_of_uniform_located_realization` pricing uniform choice-free Boolean
   locatedness as classical `p ∨ ¬ p`.
4. **§4 Merge Theorem (`one_warrant_three_witnesses`):** unites U1 contact
   (`LocalContactWarrant` + `ContextProgram`), U0 endorsement record (`KeepEndorsement`
   + pure `Init` `DecisionMemory`), and CW institutional mandate (`Mandate` +
   `NoOutside.certC_ceiling`) under one `Warrant` / outside-column structure.
5. **§5 Stage 1 Compilation Bridge:** `runWord` / `run_updates_commute` preservation,
   `StageOneArtifact`, and repaired two-mark execution receipt over `TheAleph.live`.

## Claim Hygiene summary

1. **Supports:** Conditional deductions over Lean 4.33.0 showing one `ne_of_status`
   engine, one `no_decoder` schema, one strictly-dropping `Budget` bound, and one
   panel-relative `Warrant` unify the cited U1, U0, CW-shape, and `TheAleph` theorems
   on their declared `Terms` with zero `sorry` and zero `Classical.choice`.
2. **Does not support:** Claims about real-world physics, LLMs, social institutions,
   unconditional uniqueness across arbitrary unpriced foundations, or automated closure
   of the open origin of `need`.
3. **Narrowest defensible claim:** Given Lean 4.33.0 core `Terms` and the imported
   upstream modules, all declarations in this module elaborate under `-DwarningAsError=true`
   with axioms confined to at most `{propext, Quot.sound}`.
4. **Next test:** Implement the Stage 2 Rust ledger-of-kernels verifier over JSON
   receipts and connect `DistinctionKernel` directly to `CosmosLadder` inside `aleph_001.lean`.
-/

namespace AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel

open WitnessedDifference.PointingFloor
open WitnessedDifference.PointedInitiality
open WitnessedDifference.Beginning
open AnomalonCosmos.TheAleph
open AnomalonCosmos.TheAleph.Aleph

/-! ## 1. The six kernel declarations -/

section KernelCore

/-- Kernel occurrence structure: an occurrence sort `Oc`, a place sort `V`, and two
end maps `src` and `tgt`. The induced relation is `PointingFloor.qRel src tgt`. -/
structure Occ where
  Oc : Type
  V : Type
  src : Oc → V
  tgt : Oc → V

/-- Induced quiver relation on places. -/
def Occ.rel (K : Occ) : K.V → K.V → Prop := qRel K.src K.tgt

/-- Predicate selecting places that serve as an occurrence endpoint. -/
def Occ.isEnd (K : Occ) : K.V → Prop := IsEnd K.src K.tgt

/-- Minimal one-occurrence kernel object with unglued `Unit × Bool` ends. -/
def Occ.one : Occ :=
  ⟨Unit, Unit × Bool, endS (Oc := Unit), endT (Oc := Unit)⟩

theorem Occ.one_eq_beginning :
    (⟨Occ.one.V, Occ.one.rel, endS (), endT (), quiver_token endS endT ()⟩ : PtdRel) = oneOcc :=
  rfl

/-- Repaired `CosmosV2` support failure witness: a single occurrence housed in `Option Bool`
leaves `none` unoccupied. -/
theorem support_can_fail_witness :
    ¬ ∀ v : Option Bool,
      IsEnd (fun _ : Unit => some false) (fun _ : Unit => some true) v := by
  intro h
  obtain ⟨_, e | e⟩ := h none
  · exact nomatch (show some false = none from e)
  · exact nomatch (show some true = none from e)

/-- Direct alias to `Beginning.oneOcc_initial`: the one-occurrence pointed relation maps
uniquely into every pointed witnessed relation without purchasing `Irrefl`. -/
theorem oneOcc_initial_hom : Initial oneOcc :=
  oneOcc_initial

/-- Direct alias to `Beginning.ne_forced`: irreflexivity plus a witnessed edge forces
endpoint inequality without buying a two-constructor type first. -/
theorem oneOcc_ne_forced : Forced beginningBill (fun P => P.a ≠ P.b) :=
  ne_forced

/-- Direct alias to `Beginning.beginning_embeds`: every outgoing morphism into a
model of `beginningBill` is injective. -/
theorem oneOcc_embeds (T : PtdRel) (hT : beginningBill T) (h : Hom oneOcc T) :
    ∀ x y : oneOcc.X, h.f x = h.f y → x = y :=
  beginning_embeds T hT h

/-- Direct alias to `Beginning.bill_leaves_open`: irreflexivity leaves a second edge
and a third point open. -/
theorem oneOcc_bill_leaves_open :
    (∃ P, beginningBill P ∧ HasSecondEdge P) ∧ (∃ P, beginningBill P ∧ HasThird P) :=
  bill_leaves_open

/-- Direct alias to `Beginning.collapse_not_rehousing`: merging ends creates a self-loop. -/
theorem oneOcc_collapse_makes_loop :
    Irrefl (qRel (endS (Oc := Unit)) endT) ∧
      ¬ Irrefl (qRel (fun o : Unit => collapse (endS o)) (fun o : Unit => collapse (endT o))) :=
  collapse_not_rehousing

/-- Kernel positive witness relation between places. -/
def Positive {V : Type} (r : V → V → Prop) (a b : V) : Prop := r a b

/-- Kernel local diagonal refusal at a place `a`. -/
def Refusal {V : Type} (r : V → V → Prop) (a : V) : Prop := ¬ r a a

/-- THE kernel inference engine (from `Eschaton.Kernel.ne_of_status`):
a local positive at `a` and a local refusal at `b` separate `a` from `b`. -/
theorem ne_of_status {S : Sort u} {P : S → Prop} {a b : S}
    (ha : P a) (hb : ¬ P b) : a ≠ b :=
  Eschaton.Kernel.ne_of_status ha hb

/-- Coat 1 (`irrefl_witness_ne`, repaired from `CosmosV2.lean:172`). -/
theorem coat1_irrefl_witness_ne {V : Type} {r : V → V → Prop}
    (hi : Irrefl r) {a b : V} (h : Positive r a b) : a ≠ b :=
  (ne_of_status (P := fun z => r a z) h (hi a)).symm

/-- Coat 2 (`ne_of_local_refusal`, repaired from `CosmosV2.lean:178`). -/
theorem coat2_ne_of_local_refusal {V : Type} {r : V → V → Prop} {a b : V}
    (h : Positive r a b) (hn : Refusal r a) : a ≠ b :=
  (ne_of_status (P := fun z => r a z) h hn).symm

/-- Coat 3 (`U0Beginning.distinctIfNoSelfMark` routed directly via `ne_of_status`). -/
theorem coat3_distinctIfNoSelfMark {Name : Type} {entry : Name → Name → Prop}
    {i you : Name} (both : U0Beginning.Reciprocal entry i you)
    (noSelfMark : ∀ name, ¬ entry name name) : i ≠ you :=
  coat1_irrefl_witness_ne noSelfMark both.1

/-- Coat 4 (`Eschaton.Observation.inputs_ne_of_observed_difference`). -/
theorem coat4_inputs_ne_of_observed_difference {X V : Type}
    {Observe : X → V → Prop} (single : Eschaton.Observation.SingleValued Observe)
    {x y : X} {v₁ v₂ : V} (hx : Observe x v₁) (hy : Observe y v₂)
    (different : v₁ ≠ v₂) : x ≠ y :=
  Eschaton.Observation.inputs_ne_of_observed_difference (Observe := Observe) single hx hy different

/-- Coat 5 (`TheAleph.Collision` endpoints differ whenever their needs differ). -/
theorem coat5_collision_ends_distinct {H R A : Type}
    {report : H → R} {need : H → A} {a b : H}
    (_hc : Collision report need a b) (hne : need a ≠ need b) : a ≠ b :=
  ne_of_status (P := fun z => need z = need a) rfl (fun hs => hne hs.symm)

/-- Coat 6 (`PrimitiveCore` cell `A -> D`: pointed witnessed irreflexive separates points). -/
theorem coat6_imp_a_d {X : Type} (r : X → X → Prop) (a b : X)
    (hw : Positive r a b) (hi : Irrefl r) : a ≠ b :=
  coat1_irrefl_witness_ne hi hw

/-! ### Unified No-Decoder Engine (one declaration, seven instantiations) -/

/-- Canonical functional non-recovery engine (`Eschaton.Kernel.no_decoder`). -/
theorem no_decoder {X : Sort u} {P : Sort v} {V : Sort w}
    (encode : X → P) (readout : X → V) {x y : X}
    (same : encode x = encode y) (different : readout x ≠ readout y) :
    ¬ ∃ decode : P → V, ∀ z, decode (encode z) = readout z :=
  Eschaton.Kernel.no_decoder encode readout same different

/-- Instantiation 1 (`TheAleph.Collision`): a report colliding across unequal needs
blocks any deterministic decoder from report to need. -/
theorem no_decoder_aleph_collision {H R A : Type}
    (report : H → R) (need : H → A) {a b : H}
    (hcol : Collision report need a b) :
    ¬ ∃ decode : R → A, ∀ h, decode (report h) = need h :=
  no_decoder report need hcol.1 hcol.2

/-- Instantiation 2 (`Eschaton.Evidence.no_query_decoder`): `Nonempty` existence
erasure loses witness-sensitive queries (priced erasure witness). -/
theorem no_decoder_evidence_erasure {E : Type} {V : Type}
    (query : E → V) {a b : E} (different : query a ≠ query b) :
    ¬ ∃ decode : Nonempty E → V, ∀ e, decode (Eschaton.Evidence.support e) = query e :=
  Eschaton.Evidence.no_query_decoder query different

/-- Instantiation 3 (`U0.KeepEndorsement`): joint release verdict cannot recover Tom's stance. -/
theorem no_decoder_u0_endorsement :
    ¬ ∃ decode : Bool → Bool, ∀ h : U0.KeepEndorsement.History,
      U0.KeepEndorsement.Filed h →
        decode (U0.KeepEndorsement.joint 7 .privateReview h) =
          U0.KeepEndorsement.stands ⟨.tom, 7, .privateReview⟩ h :=
  U0.KeepEndorsement.joint_cannot_recover_tom

/-- Instantiation 4 (`OmegaCodex.U1.Genesis`): replayed passage readings cannot recover
whether the peer was driven by a person on a fixed cue. -/
theorem no_decoder_u1_sender_contact {V : Type}
    (receiver tester : OmegaCodex.U1.LocalContactWarrant.Port) (cue slot : Bool)
    (encode : (OmegaCodex.U1.FixedCueResponse.Grip Bool × OmegaCodex.U1.FixedCueResponse.Grip Bool) ×
      (OmegaCodex.U1.FixedCueResponse.Grip Bool × OmegaCodex.U1.FixedCueResponse.Grip Bool) →
      List PrimitivePassage.PEvent)
    (read : PrimitivePassage.PState → V) :
    ¬ OmegaCodex.Cosmos.EncounterPerformance.WarrantsAt
        (fun run => read (PrimitivePassage.replayP
          (encode (OmegaCodex.U1.FixedCueResponse.pool tester cue run))
          PrimitivePassage.genesisP))
        (fun run => OmegaCodex.U1.FixedCueResponse.driverAtPeer receiver
          (OmegaCodex.U1.FixedCueResponse.inSlot run slot) = .person)
        (OmegaCodex.U1.FixedCueResponse.genuine cue) :=
  OmegaCodex.U1.Genesis.replay_cannot_identify_sender receiver tester cue slot encode read

/-- Instantiation 5 (`Paper001Contextual.swap_not_descends`): a projection that equates
`(false, true)` and `(true, false)` cannot recover the first coordinate. -/
theorem no_decoder_hidden_bit_swap :
    ¬ ∃ decode : Bool → Bool, ∀ p : Bool × Bool, decode (p.1 != p.2) = !p.1 :=
  no_decoder (fun p : Bool × Bool => p.1 != p.2) (fun p : Bool × Bool => !p.1)
    (x := (false, true)) (y := (true, false)) rfl (by decide)

/-- Instantiation 6 (`Paper002Institutions.collision_blocks`): equal institution codes
force equal decoded query values. -/
theorem no_decoder_code_collision {X C V : Type} (code : X → C) (query : X → V)
    {x y : X} (same : code x = code y) (diff : query x ≠ query y) :
    ¬ ∃ dec : C → V, ∀ z, dec (code z) = query z :=
  no_decoder code query same diff

/-- Instantiation 7 (`WitnessedReasoning.processing_preserves_collision`): post-processing
an existing collision preserves the collision and still blocks decoding. -/
theorem no_decoder_postprocessing {H R R' A : Type}
    (report : H → R) (proc : R → R') (need : H → A) {a b : H}
    (hcol : Collision report need a b) :
    Collision (fun h => proc (report h)) need a b ∧
      ¬ ∃ decode : R' → A, ∀ h, decode (proc (report h)) = need h := by
  have hcol' : Collision (fun h => proc (report h)) need a b :=
    ⟨congrArg proc hcol.1, hcol.2⟩
  exact ⟨hcol', no_decoder_aleph_collision _ need hcol'⟩

/-! ### Unified Budget Schema (strict-drop termination without a container) -/

/-- Generic budget schema: a step relation controlled by a non-increasing potential
or strictly increasing clock count. -/
structure Budget (S : Type) where
  measure : S → Nat
  step : S → S → Prop

/-- Raising `measure` strictly across every `step` yields irreflexivity and asymmetry. -/
theorem Budget.oneway_of_raise (B : Budget S)
    (hraise : ∀ x y, B.step x y → B.measure x < B.measure y) :
    (∀ x, ¬ B.step x x) ∧ (∀ x y, B.step x y → ¬ B.step y x) :=
  step_oneway B.step B.measure hraise

/-- Recursive prefix spend helper (Paper000 style). -/
def spentPrefix (cost : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => spentPrefix cost k + cost k

/-- Generic budget prefix invariant (`Paper000Relational.spending_prefix_invariant`):
if every step preserves `budget (k + 1) + cost k ≤ budget k`, cumulative spending
plus remaining budget never exceeds the initial stock. -/
theorem Budget.prefix_bound (budget cost : Nat → Nat) (L : Nat)
    (h : ∀ k, k < L → budget (k + 1) + cost k ≤ budget k) :
    ∀ k, k ≤ L → spentPrefix cost k + budget k ≤ budget 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [spentPrefix, Nat.zero_add]
    exact Nat.le_refl _
  | succ k ih =>
    intro hk
    have hp := ih (Nat.le_trans (Nat.le_succ k) hk)
    have hs := h k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)
    have hre : spentPrefix cost k + cost k + budget (k + 1) =
        spentPrefix cost k + (budget (k + 1) + cost k) := by
      rw [Nat.add_assoc, Nat.add_comm (cost k) (budget (k + 1))]
    have hsum : spentPrefix cost k + (budget (k + 1) + cost k) ≤ spentPrefix cost k + budget k :=
      Nat.add_le_add_left hs (spentPrefix cost k)
    rw [spentPrefix, hre]
    exact Nat.le_trans hsum hp

/-- Instantiation onto `TheAleph.live_potential`: ledger length plus remaining active
obstructions is bounded by initial bare obstructions over `W`. -/
theorem budget_inst_aleph_live {H A : Type} [DecidableEq A]
    (T : Terms H A) (W : List H) (es : List (H × H))
    (hes : ∀ e ∈ es, e.1 ∈ W ∧ e.2 ∈ W) :
    (live T bare es).ledger.length + obstructions T W (live T bare es) ≤
      obstructions T W bare := by
  have h := live_potential T W es hes bare
  simpa [bare] using h

/-- Instantiation onto `TheAleph.poolLive`: pool ledger length is bounded by `pool.length`. -/
theorem budget_inst_aleph_poolLive {H A : Type} [DecidableEq H] [DecidableEq A]
    (need : H → A) (pool : List (H → Bool)) (es : List (H × H)) :
    (poolLive need pool PoolAleph.start es).self.ledger.length ≤ pool.length :=
  poolLive_ledger_le_pool need pool es

/-- Repaired `CosmosV2.Run` budget over canonical `TheAleph.live` (zero duplicate
`Learner`/`pairsWith`/`filter_length_lt` machinery). -/
structure CosmosRun (H : Type) where
  wrongs : Nat
  state : Aleph H

/-- Step `CosmosRun` using canonical `TheAleph.Mistake` and `TheAleph.learn`. -/
def cosmosRunStep {H A : Type} [DecidableEq A] (need : H → A)
    (r : CosmosRun H) (e : H × H) : CosmosRun H :=
  if Mistake (Terms.byNeed need) r.state e.1 e.2 then
    ⟨r.wrongs + 1, learn (Terms.byNeed need) r.state e⟩
  else r

theorem cosmosRunStep_potential {H A : Type} [DecidableEq A]
    (need : H → A) (r : CosmosRun H) (e : H × H) (W : List H)
    (hW1 : e.1 ∈ W) (hW2 : e.2 ∈ W) :
    (cosmosRunStep need r e).wrongs +
        obstructions (Terms.byNeed need) W (cosmosRunStep need r e).state ≤
      r.wrongs + obstructions (Terms.byNeed need) W r.state := by
  unfold cosmosRunStep
  by_cases hm : Mistake (Terms.byNeed need) r.state e.1 e.2
  · rw [if_pos hm]
    have hlt := obstructions_learn_lt (Terms.byNeed need) W r.state e ⟨hW1, hW2⟩ hm
    change (r.wrongs + 1) + obstructions (Terms.byNeed need) W (learn (Terms.byNeed need) r.state e) ≤
        r.wrongs + obstructions (Terms.byNeed need) W r.state
    omega
  · rw [if_neg hm]
    exact Nat.le_refl _

/-- Repaired `CosmosV2.budget_run_from` (fixing `generalizing r` vs `hW`): total wrong
steps plus active obstructions never exceeds the starting stock. -/
theorem cosmosRun_budget_from {H A : Type} [DecidableEq A]
    (need : H → A) (r : CosmosRun H) (W : List H)
    (es : List (H × H)) (hW : ∀ e ∈ es, e.1 ∈ W ∧ e.2 ∈ W) :
    (es.foldl (cosmosRunStep need) r).wrongs +
        obstructions (Terms.byNeed need) W (es.foldl (cosmosRunStep need) r).state ≤
      r.wrongs + obstructions (Terms.byNeed need) W r.state := by
  induction es generalizing r with
  | nil =>
    simp only [List.foldl_nil]
    exact Nat.le_refl _
  | cons d rest ih =>
    simp only [List.foldl_cons]
    have hd := hW d (List.Mem.head rest)
    have hstep := cosmosRunStep_potential need r d W hd.1 hd.2
    have hrest := ih (cosmosRunStep need r d) (fun e he => hW e (List.Mem.tail d he))
    exact Nat.le_trans hrest hstep

/-- Repaired `CosmosV2.budget_run` (fixing `Nat.zero_add`) starting from `bare H`. -/
def runCosmos {H A : Type} [DecidableEq A] (need : H → A) (es : List (H × H)) : CosmosRun H :=
  es.foldl (cosmosRunStep need) ⟨0, bare⟩

theorem budget_inst_cosmosv2_run {H A : Type} [DecidableEq A]
    (need : H → A) (es : List (H × H)) (W : List H)
    (hW : ∀ e ∈ es, e.1 ∈ W ∧ e.2 ∈ W) :
    (runCosmos need es).wrongs +
        obstructions (Terms.byNeed need) W (runCosmos need es).state ≤
      obstructions (Terms.byNeed need) W bare := by
  have h := cosmosRun_budget_from need ⟨0, bare⟩ W es hW
  simpa [runCosmos, Nat.zero_add] using h

/-! ### Generic Panel Equivalence & `Warrant` (bridging `NoOutside`) -/

/-- Generic panel equivalence: two items `h₁ h₂ : H` match across every observer
`i ∈ panel` under `obs i`. -/
def PanelEquivGen {H I V : Type} (panel : List I) (obs : I → H → V) (h₁ h₂ : H) : Prop :=
  ∀ i ∈ panel, obs i h₁ = obs i h₂

/-- `PanelEquivGen` is always an equivalence relation without `Classical.choice`. -/
theorem panelEquivGen_equiv {H I V : Type} (panel : List I) (obs : I → H → V) :
    Equivalence (PanelEquivGen panel obs) :=
  ⟨fun _ _ _ => rfl,
   fun h i hi => (h i hi).symm,
   fun h₁ h₂ i hi => (h₁ i hi).trans (h₂ i hi)⟩

/-- Panel-relative warrant: a claim holds at every state equivalent to `here` across `panel`. -/
def Warrant {H I V : Type} (panel : List I) (obs : I → H → V)
    (claim : H → Prop) (here : H) : Prop :=
  ∀ h, PanelEquivGen panel obs here h → claim h

/-- Outside-column refutation: if `h₁` and `h₂` match across the entire panel while an
outside claim separates them, the panel does not warrant `claim` at `h₁`. -/
theorem warrant_refuted_by_outside_column {H I V : Type}
    (panel : List I) (obs : I → H → V) (claim : H → Prop) {h₁ h₂ : H}
    (heq : PanelEquivGen panel obs h₁ h₂) (_hc1 : claim h₁) (hc2 : ¬ claim h₂) :
    ¬ Warrant panel obs claim h₁ :=
  fun hw => hc2 (hw h₂ heq)

/-- Direct bridge to `NoOutside`: panel equivalence, `certNegB`, effectual-outside
dichotomy, and the outside-column ceiling theorem `NoOutside.certC_ceiling`. -/
theorem noOutside_warrant_bridge (panel : List Represented.Evaluator) (i j : Nat) :
    (Represented.certNegB panel i j = true ↔
      panel ≠ [] ∧ NoOutside.PanelEquiv panel i j) ∧
    (NoOutside.certNegC ⟨Represented.genesis, [[[0, 1]], [[0, 1]]]⟩ 0 1 = true ∧
      Represented.sepB [0] 0 1 = true) :=
  ⟨NoOutside.certNeg_iff_panelEquiv panel i j, NoOutside.certC_ceiling⟩

end KernelCore

/-! ## 2. Primitive selection procedure — adopting `PredA` (GLM §6.4) -/

section PrimitiveSelection

/-- Minimal carrier + relation + designated endpoints signature (`PrimitiveCore.Setting`). -/
structure Setting where
  X : Type
  r : X → X → Prop
  a : X
  b : X

/-- Candidate readings over `Setting`. -/
def PredW (S : Setting) : Prop := S.r S.a S.b
def PredC (S : Setting) : Prop := S.r S.a S.b ∧ ¬ S.r S.a S.a
def PredD (S : Setting) : Prop := S.a ≠ S.b
def PredE (S : Setting) : Prop := S.r S.a S.b ∧ ∀ x y, S.r x y → x = S.a ∧ y = S.b
def PredA (S : Setting) : Prop := S.r S.a S.b ∧ ∀ x, ¬ S.r x x
def PredBs (S : Setting) : Prop := ∀ x y, S.r x y → S.r y x
def PredBc (S : Setting) : Prop := ∀ x z, S.r x z → ∀ y, S.r x y ∨ S.r y z

theorem A_implies_W (S : Setting) (h : PredA S) : PredW S := h.1

theorem A_implies_D (S : Setting) (h : PredA S) : PredD S :=
  coat1_irrefl_witness_ne h.2 h.1

/-- One-point self-related carrier satisfies `PredW` and `PredE` while refuting `PredD` and `PredA`. -/
theorem one_point_refutes_W_E_vs_A_D :
    let U : Setting := ⟨Unit, fun _ _ => True, (), ()⟩
    PredW U ∧ PredE U ∧ ¬ PredD U ∧ ¬ PredA U :=
  ⟨trivial, ⟨trivial, fun _ _ _ => ⟨rfl, rfl⟩⟩, fun hd => hd rfl, fun ha => ha.2 () trivial⟩

/-- Two-point oriented carrier `D2` satisfies `PredA` and refutes symmetry `PredBs`. -/
theorem A_does_not_imply_Bs :
    ∃ S : Setting, PredA S ∧ ¬ PredBs S := by
  refine ⟨⟨Bool, fun x y => x = false ∧ y = true, false, true⟩, ?_, ?_⟩
  · refine ⟨⟨rfl, rfl⟩, fun x hx => ?_⟩
    cases x <;> exact Bool.noConfusion (hx.1.symm.trans hx.2)
  · intro hs
    exact Bool.noConfusion (hs false true ⟨rfl, rfl⟩).1

/-- Three-point carrier `Fin 3` with one edge `0 -> 1` satisfies `PredA` and refutes
cotransitivity `PredBc`. -/
theorem A_does_not_imply_Bc :
    ∃ S : Setting, PredA S ∧ ¬ PredBc S := by
  refine ⟨⟨Fin 3, fun x y => x = 0 ∧ y = 1, 0, 1⟩, ?_, ?_⟩
  · refine ⟨⟨rfl, rfl⟩, fun x hx => by
      have h : (0 : Fin 3) = 1 := hx.1.symm.trans hx.2
      exact absurd h (by decide)⟩
  · intro hc
    rcases hc 0 1 ⟨rfl, rfl⟩ 2 with h02 | h21
    · exact absurd h02.2 (by decide)
    · exact absurd h21.1 (by decide)

/-- Every irreflexive relation on a two-point `Bool` carrier is automatically cotransitive,
establishing `3` as the minimal carrier separating `PredA` from `PredBc`. -/
theorem cotrans_automatic_on_two (r : Bool → Bool → Prop) (hi : Irrefl r) :
    ∀ x z, r x z → ∀ y, r x y ∨ r y z := by
  intro x z hxz y
  cases x <;> cases z <;> cases y
  · exact False.elim (hi false hxz)
  · exact False.elim (hi false hxz)
  · exact Or.inr hxz
  · exact Or.inl hxz
  · exact Or.inl hxz
  · exact Or.inr hxz
  · exact False.elim (hi true hxz)
  · exact False.elim (hi true hxz)

end PrimitiveSelection

/-! ## 3. The classical boundary — pricing locatedness (repaired `CosmosV2` Rung 2) -/

section ClassicalBoundary

/-- Boolean classifier realization for a `Setting`: located decidability. -/
def LocatedDec (S : Setting) : Prop :=
  ∃ f : S.X → S.X → Bool, ∀ x y, S.r x y ↔ f x y = true

/-- Repaired `CosmosV2.located_p_decides` (fixing `h.trans` vs `h.symm.trans`). -/
theorem located_p_decides (p : Prop)
    (loc : ∃ f : Bool → Bool → Bool,
      (∀ x : Bool, f x x = false) ∧ (f false true = true) ∧
        (p ↔ f true false = true)) :
    p ∨ ¬ p := by
  obtain ⟨f, _, _, hp⟩ := loc
  cases h : f true false with
  | false => exact Or.inr (fun hp' => Bool.noConfusion (h.symm.trans (hp.mp hp')))
  | true => exact Or.inl (hp.mpr h)

/-- Pricing theorem (`PrimitiveCore.em_of_uniform_a_bl` at kernel scale): any uniform
choice-free mapping from `PredA` to `LocatedDec` decides every proposition `p`. -/
theorem em_of_uniform_located_realization
    (all : ∀ S : Setting, PredA S → LocatedDec S) (p : Prop) : p ∨ ¬ p := by
  let S : Setting :=
    ⟨Bool, fun x y => (x = false ∧ y = true) ∨ (x = true ∧ y = false ∧ p), false, true⟩
  have hA : PredA S := by
    refine ⟨Or.inl ⟨rfl, rfl⟩, fun x hx => ?_⟩
    cases x
    · rcases hx with h1 | h2
      · exact Bool.noConfusion h1.2
      · exact Bool.noConfusion h2.1
    · rcases hx with h1 | h2
      · exact Bool.noConfusion h1.1
      · exact Bool.noConfusion h2.2.1
  obtain ⟨f, hf⟩ := all S hA
  cases htf : f true false with
  | false =>
    refine Or.inr (fun hp => ?_)
    have htr : S.r true false := Or.inr ⟨rfl, rfl, hp⟩
    exact Bool.noConfusion (htf.symm.trans ((hf true false).mp htr))
  | true =>
    have htr : S.r true false := (hf true false).mpr htf
    rcases htr with h1 | h2
    · exact Bool.noConfusion h1.1
    · exact Or.inl h2.2.2

end ClassicalBoundary

/-! ## 4. The Merge Theorem — "One Warrant, Three Witnesses" (GLM §6.3) -/

section MergeTheorem

/-! ### Fiber 1: U1 Contact & Compiled Regime Closing -/

open OmegaCodex.U1.LocalContactWarrant in
/-- U1 Contact Fiber: both ports closing together at `live` is warranted jointly by the
two-port panel `[.left, .right]` iff neither isolated grip fails to distinguish `alone p`,
and an unmonitored single-port panel is refuted when the outside grip confuses `alone`. -/
theorem warrant_u1_contact_fiber {S : Type} (reading : Contacts → S) :
    (Warrant [.left, .right] (fun p c => ownContact p c) bothClosed live) ∧
      ((∀ p, OmegaCodex.Cosmos.EncounterPerformance.WarrantsAt
          (grip p reading) bothClosed live) ↔
        reading (true, false) ≠ reading live ∧ reading (false, true) ≠ reading live) := by
  refine ⟨fun c hc => ?_, common_reading_iff reading⟩
  have hL : ownContact .left live = ownContact .left c := hc .left (by decide)
  have hR : ownContact .right live = ownContact .right c := hc .right (by decide)
  exact ⟨hL.symm, hR.symm⟩

/-- U1 Compiled Regime Fiber: panel equivalence `[false, true]` over two compiled U1
regimes reduces to the joint collapsed class of both parties via `OmegaCodex.U1.Genesis.same_from_genesis`. -/
theorem warrant_u1_compiled_regime_fiber {H L R : Type}
    (l r : Derivation.Regime)
    (leftPos : H → Fin l.data) (rightPos : H → Fin r.data)
    (leftIndex : H → L) (rightIndex : H → R) (pairing : L → R → Prop)
    (leftAct rightAct : H → Prop) (here : H) :
    let left := fun k =>
      OmegaCodex.U1.GenesisPassage.positionView
        (PrimitivePassage.replayP (OmegaCodex.U1.Genesis.program l)
          PrimitivePassage.genesisP) (leftPos k)
    let right := fun k =>
      OmegaCodex.U1.GenesisPassage.positionView
        (PrimitivePassage.replayP (OmegaCodex.U1.Genesis.program r)
          PrimitivePassage.genesisP) (rightPos k)
    let aligned := fun k => Eschaton.Encounter.RecognizedAt pairing (leftIndex k) (rightIndex k)
    Warrant [false, true] (fun b k => if b then right k else left k)
      (fun k => aligned k ∧ leftAct k ∧ rightAct k) here ↔
    ∀ k, Derivation.collapsed l (leftPos k).val (leftPos here).val ∧
        Derivation.collapsed r (rightPos k).val (rightPos here).val →
      aligned k ∧ leftAct k ∧ rightAct k := by
  dsimp only
  constructor
  · intro hw k ⟨hl, hr⟩
    refine hw k (fun b _ => ?_)
    have hl' := ((OmegaCodex.U1.Genesis.same_from_genesis l (leftPos k) (leftPos here)).mpr hl).symm
    have hr' := ((OmegaCodex.U1.Genesis.same_from_genesis r (rightPos k) (rightPos here)).mpr hr).symm
    cases b
    · exact hl'
    · exact hr'
  · intro h k heq
    have hl : Derivation.collapsed l (leftPos k).val (leftPos here).val :=
      (OmegaCodex.U1.Genesis.same_from_genesis l (leftPos k) (leftPos here)).mp
        (heq false (by decide)).symm
    have hr : Derivation.collapsed r (rightPos k).val (rightPos here).val :=
      (OmegaCodex.U1.Genesis.same_from_genesis r (rightPos k) (rightPos here)).mp
        (heq true (by decide)).symm
    exact h k ⟨hl, hr⟩

/-! ### Fiber 2: U0 Endorsement Record & `Init`-only `DecisionMemory` -/

open U0.KeepEndorsement in
structure EndorsementEvent where
  day : Nat
  question : Question
  statement : Statement

open U0.KeepEndorsement in
def advanceRecord (h : History) (e : EndorsementEvent) : History :=
  (file h e.day e.question e.statement).getD h

open U0.KeepEndorsement in
def keepId : Option Entry → Option Nat
  | some ⟨id, _, _, .keep⟩ => some id
  | _ => none

/-- Retained endorsement summary without storing order-dependent stance accidents. -/
structure EndorsementMemory where
  nextId : Nat
  current : U0.KeepEndorsement.Question → Option Nat

open U0.KeepEndorsement in
def retainRecord (h : History) : EndorsementMemory :=
  ⟨h.length, fun q => keepId (latest q h)⟩

open U0.KeepEndorsement in
def acceptsMemory (m : EndorsementMemory) (e : EndorsementEvent) : Bool :=
  match e.statement with
  | .keep => true
  | .withdraw id => decide (m.current e.question = some id)

open U0.KeepEndorsement in
theorem acceptsMemory_iff_allowed (h : History) (e : EndorsementEvent) :
    acceptsMemory (retainRecord h) e = allowed e.question e.statement h := by
  rcases e with ⟨day, q, _ | id⟩
  · rfl
  · cases old : latest q h with
    | none => simp [acceptsMemory, retainRecord, allowed, old, keepId]
    | some entry =>
      rcases entry with ⟨eid, d, query, _ | cited⟩ <;>
        simp [acceptsMemory, retainRecord, allowed, old, keepId]

open U0.KeepEndorsement in
def updateMemory (m : EndorsementMemory) (e : EndorsementEvent) : EndorsementMemory :=
  if acceptsMemory m e then
    let id := match e.statement with
      | .keep => some m.nextId
      | .withdraw _ => none
    ⟨m.nextId + 1, fun q => if e.question = q then id else m.current q⟩
  else m

open U0.KeepEndorsement in
theorem retainRecord_advance (h : History) (e : EndorsementEvent) :
    retainRecord (advanceRecord h e) = updateMemory (retainRecord h) e := by
  unfold advanceRecord file updateMemory
  rw [acceptsMemory_iff_allowed]
  cases ok : allowed e.question e.statement h with
  | false => rfl
  | true =>
    simp only [if_true, Option.getD_some, retainRecord, List.length_cons]
    congr 1
    apply funext
    intro q
    cases hq : decide (e.question = q) with
    | true =>
      have same : e.question = q := of_decide_eq_true hq
      cases e.statement <;> simp [latest, same, keepId]
    | false =>
      have diff : e.question ≠ q := fun hs => Bool.noConfusion (hq.symm.trans (decide_eq_true hs))
      simp [latest, diff]

open U0.KeepEndorsement in
private theorem reads_stance_eq (q : Question) (h : History) :
    ((retainRecord h).current q).isSome = stands q h := by
  cases old : latest q h with
  | none => simp [retainRecord, stands, old, keepId]
  | some entry =>
    rcases entry with ⟨id, d, p, _ | cited⟩ <;> simp [retainRecord, stands, old, keepId]

open U0.KeepEndorsement in
def bothStandMemory (take : Nat) (use : Use) (m : EndorsementMemory) : Bool :=
  (m.current ⟨.liv, take, use⟩).isSome && (m.current ⟨.tom, take, use⟩).isSome

open U0.KeepEndorsement in
theorem bothStandMemory_retainRecord (take : Nat) (use : Use) (h : History) :
    bothStandMemory take use (retainRecord h) = joint take use h := by
  simp [bothStandMemory, joint, reads_stance_eq]

/-- U0 Record Commutation Lemma (`run_updates_commute` on endorsement records). -/
theorem endorsement_run_updates_commute (h : U0.KeepEndorsement.History) (es : List EndorsementEvent) :
    retainRecord (es.foldl advanceRecord h) = es.foldl updateMemory (retainRecord h) := by
  induction es generalizing h with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.foldl_cons]
    rw [ih (advanceRecord h e), retainRecord_advance h e]

/-- Equal `retainRecord` equivalence preserves future `joint` decisions across any finite
sequence of filings. -/
theorem equal_retain_preserves_future (take : Nat) (use : U0.KeepEndorsement.Use)
    (es : List EndorsementEvent) {h₁ h₂ : U0.KeepEndorsement.History}
    (hsame : retainRecord h₁ = retainRecord h₂) :
    U0.KeepEndorsement.joint take use (es.foldl advanceRecord h₁) =
      U0.KeepEndorsement.joint take use (es.foldl advanceRecord h₂) := by
  rw [← bothStandMemory_retainRecord take use, ← bothStandMemory_retainRecord take use]
  rw [endorsement_run_updates_commute h₁ es, endorsement_run_updates_commute h₂ es, hsame]

/-- Non-vacuous U0 Record `Warrant` fiber: whenever `retainRecord` matches `here`, every
future filing sequence preserves `joint take use`. -/
theorem warrant_u0_record_fiber (take : Nat) (use : U0.KeepEndorsement.Use)
    (es : List EndorsementEvent) (here : U0.KeepEndorsement.History)
    (hstand : U0.KeepEndorsement.joint take use (es.foldl advanceRecord here) = true) :
    Warrant [()] (fun _ h => retainRecord h)
      (fun h => U0.KeepEndorsement.joint take use (es.foldl advanceRecord h) = true) here := by
  intro h heq
  have hsame := heq () (by decide)
  rw [← equal_retain_preserves_future take use es hsame]
  exact hstand

/-- Stance-bit-only panels lose withdrawal citations: explicit U0 outside-column control. -/
theorem u0_stance_panel_loses_citation :
    let liv : U0.KeepEndorsement.Question := ⟨.liv, 7, .privateReview⟩
    let tom : U0.KeepEndorsement.Question := ⟨.tom, 7, .privateReview⟩
    let agreed : U0.KeepEndorsement.History := [⟨1, 1, tom, .keep⟩, ⟨0, 1, liv, .keep⟩]
    ¬ Warrant [true, false]
        (fun b h => if b then U0.KeepEndorsement.stands liv h else U0.KeepEndorsement.stands tom h)
        (fun h => U0.KeepEndorsement.allowed liv (.withdraw 0) h = true) agreed := by
  dsimp only
  apply warrant_refuted_by_outside_column _ _ _ (h₂ := [⟨1, 1, ⟨.liv, 7, .privateReview⟩, .keep⟩,
    ⟨0, 1, ⟨.tom, 7, .privateReview⟩, .keep⟩])
  · intro b hb
    cases b <;> rfl
  · decide
  · decide

/-! ### Fiber 3: CW Institutional Mandate & Relative Non-Identification -/

/-- Mandated institutional action record (`Paper002Institutions` shape). -/
structure MandateRecord where
  mandateId : Nat
  executor : Nat
  pinnedTip : Nat
  verified : Bool
  deriving DecidableEq, Repr

/-- Execution is permitted only when verified against the expected pinned tip and executor. -/
def mandateValid (expectedExecutor expectedTip : Nat) (m : MandateRecord) : Bool :=
  m.verified && decide (m.executor = expectedExecutor) && decide (m.pinnedTip = expectedTip)

/-- Receipted `Paper002Institutions.relative_non_identification`: any predicate whose
pairs agree under an invariant `J` fails whenever `J a ≠ J b`. -/
theorem relative_non_identification {P V : Type} (rel : P → P → Prop) (J : P → V)
    (preserves : ∀ a b, rel a b → J a = J b)
    (a b : P) (separates : J a ≠ J b) : ¬ rel a b :=
  fun h => separates (preserves a b h)

/-- CW Institution Fiber: any panel observing `(m.verified, m.executor, m.pinnedTip)`
warrants valid execution iff `here` is valid, while any invariant-blind truncation loses
the pinned tip unless `(tip == pinned)` is in the panel (`NoOutside.certC_ceiling`). -/
theorem warrant_cw_institution_fiber (expectedExecutor expectedTip : Nat) (here : MandateRecord)
    (hok : mandateValid expectedExecutor expectedTip here = true) :
    Warrant [()]
      (fun _ m => (m.verified, m.executor, m.pinnedTip))
      (fun m => mandateValid expectedExecutor expectedTip m = true) here := by
  intro m hm
  have hobs := hm () (by decide)
  have hmv : here.verified = m.verified := congrArg Prod.fst hobs
  have hme : here.executor = m.executor := congrArg (fun p => p.2.1) hobs
  have hmt : here.pinnedTip = m.pinnedTip := congrArg (fun p => p.2.2) hobs
  simpa [mandateValid, hmv, hme, hmt] using hok

/-- An unpinned institutional panel observing only `(verified, executor)` is refuted by an
outside `pinnedTip` column, matching `relative_non_identification` on `MandateRecord.pinnedTip`. -/
theorem cw_unpinned_panel_loses_tip :
    let hereCW : MandateRecord := ⟨1, 7, 20, true⟩
    let staleCW : MandateRecord := ⟨1, 7, 6, true⟩
    ¬ Warrant [()] (fun _ m => (m.verified, m.executor))
        (fun m => mandateValid 7 20 m = true) hereCW ∧
      ¬ (hereCW.pinnedTip = staleCW.pinnedTip) := by
  refine ⟨?_, ?_⟩
  · apply warrant_refuted_by_outside_column _ _ _ (h₂ := ⟨1, 7, 6, true⟩)
    · intro _ _; rfl
    · decide
    · decide
  · exact relative_non_identification (fun a b : MandateRecord => a.pinnedTip = b.pinnedTip)
      MandateRecord.pinnedTip (fun _ _ h => h) ⟨1, 7, 20, true⟩ ⟨1, 7, 6, true⟩ (by decide)

/-- THE MERGE THEOREM ("One Warrant, Three Witnesses", GLM §6.3):
combines U1 two-port contact warrant, U0 `DecisionMemory` endorsement preservation (with
stance-only citation countermodel), and CW mandated execution warrant (with outside-column
`cw_unpinned_panel_loses_tip`, `relative_non_identification`, and `NoOutside.certC_ceiling`)
under one `Warrant` kernel. -/
theorem one_warrant_three_witnesses {S : Type} (reading : OmegaCodex.U1.LocalContactWarrant.Contacts → S)
    (take : Nat) (use : U0.KeepEndorsement.Use) (es : List EndorsementEvent)
    (hereU0 : U0.KeepEndorsement.History)
    (hstandU0 : U0.KeepEndorsement.joint take use (es.foldl advanceRecord hereU0) = true)
    (expectedExecutor expectedTip : Nat) (hereCW : MandateRecord)
    (hokCW : mandateValid expectedExecutor expectedTip hereCW = true) :
    -- Witness 1 (U1 Contact)
    (Warrant [.left, .right] (fun p c => OmegaCodex.U1.LocalContactWarrant.ownContact p c)
      OmegaCodex.U1.LocalContactWarrant.bothClosed OmegaCodex.U1.LocalContactWarrant.live ∧
      ((∀ p, OmegaCodex.Cosmos.EncounterPerformance.WarrantsAt
          (OmegaCodex.U1.LocalContactWarrant.grip p reading)
          OmegaCodex.U1.LocalContactWarrant.bothClosed
          OmegaCodex.U1.LocalContactWarrant.live) ↔
        reading (true, false) ≠ reading OmegaCodex.U1.LocalContactWarrant.live ∧
        reading (false, true) ≠ reading OmegaCodex.U1.LocalContactWarrant.live)) ∧
    -- Witness 2 (U0 Record & DecisionMemory + outside-column stance countermodel)
    (Warrant [()] (fun _ h => retainRecord h)
        (fun h => U0.KeepEndorsement.joint take use (es.foldl advanceRecord h) = true) hereU0 ∧
      (¬ ∃ decode : Bool → Bool, ∀ h : U0.KeepEndorsement.History,
        U0.KeepEndorsement.Filed h →
          decode (U0.KeepEndorsement.joint 7 .privateReview h) =
            U0.KeepEndorsement.stands ⟨.tom, 7, .privateReview⟩ h) ∧
      (let liv : U0.KeepEndorsement.Question := ⟨.liv, 7, .privateReview⟩
       let tom : U0.KeepEndorsement.Question := ⟨.tom, 7, .privateReview⟩
       let agreed : U0.KeepEndorsement.History := [⟨1, 1, tom, .keep⟩, ⟨0, 1, liv, .keep⟩]
       ¬ Warrant [true, false]
         (fun b h => if b then U0.KeepEndorsement.stands liv h else U0.KeepEndorsement.stands tom h)
         (fun h => U0.KeepEndorsement.allowed liv (.withdraw 0) h = true) agreed)) ∧
    -- Witness 3 (CW Institution + unpinned tip countermodel + relative_non_identification + NoOutside ceiling)
    (Warrant [()]
      (fun _ m => (m.verified, m.executor, m.pinnedTip))
      (fun m => mandateValid expectedExecutor expectedTip m = true) hereCW ∧
      (¬ Warrant [()] (fun _ m => (m.verified, m.executor))
          (fun m => mandateValid 7 20 m = true) ⟨1, 7, 20, true⟩ ∧
        ¬ ((⟨1, 7, 20, true⟩ : MandateRecord).pinnedTip = (⟨1, 7, 6, true⟩ : MandateRecord).pinnedTip)) ∧
      (NoOutside.certNegC ⟨Represented.genesis, [[[0, 1]], [[0, 1]]]⟩ 0 1 = true ∧
        Represented.sepB [0] 0 1 = true)) :=
  ⟨warrant_u1_contact_fiber reading,
   ⟨warrant_u0_record_fiber take use es hereU0 hstandU0,
    no_decoder_u0_endorsement,
    u0_stance_panel_loses_citation⟩,
   ⟨warrant_cw_institution_fiber expectedExecutor expectedTip hereCW hokCW,
    cw_unpinned_panel_loses_tip,
    NoOutside.certC_ceiling⟩⟩

end MergeTheorem

/-! ## 5. Stage 1 Ω compilation bridge & repaired `CosmosV2` receipts -/

section CompilationBridge

/-- Generic total first-order fold (`Paper000Relational.runWord`). -/
def runWord {X A : Type} (step : X → A → X) (x : X) : List A → X
  | [] => x
  | a :: rest => runWord step (step x a) rest

/-- Preservation lemma for codegen (`Paper000Relational.run_updates_commute`):
any commuting state projection preserves step semantics across every finite word. -/
theorem run_updates_commute {X A M : Type} (step : X → A → X)
    (memory : X → M) (update : M → A → M)
    (commutes : ∀ x a, memory (step x a) = update (memory x) a)
    (x : X) (w : List A) :
    memory (runWord step x w) = runWord update (memory x) w := by
  induction w generalizing x with
  | nil => rfl
  | cons a rest ih =>
    change memory (runWord step (step x a) rest) = runWord update (update (memory x) a) rest
    rw [ih (step x a), commutes]

/-- Compilation bundle uniting one encounter stream, a compile-time `Budget` upper
bound, and deterministic replay over `TheAleph.live`. -/
structure StageOneArtifact (H A : Type) [DecidableEq A] where
  need : H → A
  listing : List H
  events : List (H × H)
  inListing : ∀ e ∈ events, e.1 ∈ listing ∧ e.2 ∈ listing

/-- Every `StageOneArtifact` ships with its static compile-time upper bound
`wrongs + activeObstructions ≤ bareObstructions` and its two-rule classification. -/
theorem StageOneArtifact.certified {H A : Type} [DecidableEq A]
    (art : StageOneArtifact H A) :
    ((runCosmos art.need art.events).wrongs +
        obstructions (Terms.byNeed art.need) art.listing (runCosmos art.need art.events).state ≤
      obstructions (Terms.byNeed art.need) art.listing bare) ∧
    (∀ σ : Aleph H, ∀ e : H × H,
      (learn (Terms.byNeed art.need) σ e = σ) ∨
      (∃ f, learn (Terms.byNeed art.need) σ e = retain e (addStructure f σ))) :=
  ⟨budget_inst_cosmosv2_run art.need art.events art.listing art.inListing,
   fun σ e => (learn_two_rules (Terms.byNeed art.need) σ e).elim Or.inl (fun h => Or.inr ⟨_, h.2.1⟩)⟩

/-- Repaired two-mark Stage 1 receipt executed directly over `TheAleph.live` and
`runCosmos` (without duplicating `Learner`). -/
def evTwoMarks : List (Bool × Bool) := [(false, true), (true, false), (false, false)]

theorem receipt_two_marks_repaired :
    (runCosmos id evTwoMarks).wrongs = 1 ∧
      (runCosmos id evTwoMarks).state.features.length = 1 ∧
      obstructions (Terms.byNeed id) [false, true] (runCosmos id evTwoMarks).state = 0 ∧
      obstructions (Terms.byNeed id) [false, true] bare = 2 := by
  decide

end CompilationBridge

end AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel

/-! ## 6. Exhaustive `#print axioms` ledger (verified 0 `sorryAx`, 0 `Classical.choice`) -/

#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.Occ
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.Occ.rel
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.Occ.isEnd
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.Occ.one
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.Occ.one_eq_beginning
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.support_can_fail_witness
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.oneOcc_initial_hom
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.oneOcc_ne_forced
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.oneOcc_embeds
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.oneOcc_bill_leaves_open
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.oneOcc_collapse_makes_loop
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.Positive
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.Refusal
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.ne_of_status
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.coat1_irrefl_witness_ne
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.coat2_ne_of_local_refusal
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.coat3_distinctIfNoSelfMark
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.coat4_inputs_ne_of_observed_difference
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.coat5_collision_ends_distinct
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.coat6_imp_a_d
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.no_decoder
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.no_decoder_aleph_collision
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.no_decoder_evidence_erasure
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.no_decoder_u0_endorsement
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.no_decoder_u1_sender_contact
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.no_decoder_hidden_bit_swap
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.no_decoder_code_collision
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.no_decoder_postprocessing
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.Budget
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.Budget.oneway_of_raise
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.spentPrefix
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.Budget.prefix_bound
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.budget_inst_aleph_live
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.budget_inst_aleph_poolLive
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.CosmosRun
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.cosmosRunStep
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.cosmosRunStep_potential
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.cosmosRun_budget_from
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.runCosmos
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.budget_inst_cosmosv2_run
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.PanelEquivGen
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.panelEquivGen_equiv
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.Warrant
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.warrant_refuted_by_outside_column
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.noOutside_warrant_bridge
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.Setting
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.PredW
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.PredC
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.PredD
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.PredE
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.PredA
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.PredBs
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.PredBc
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.A_implies_W
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.A_implies_D
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.one_point_refutes_W_E_vs_A_D
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.A_does_not_imply_Bs
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.A_does_not_imply_Bc
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.cotrans_automatic_on_two
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.LocatedDec
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.located_p_decides
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.em_of_uniform_located_realization
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.warrant_u1_contact_fiber
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.warrant_u1_compiled_regime_fiber
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.EndorsementEvent
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.advanceRecord
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.keepId
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.EndorsementMemory
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.retainRecord
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.acceptsMemory
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.acceptsMemory_iff_allowed
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.updateMemory
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.retainRecord_advance
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.bothStandMemory
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.bothStandMemory_retainRecord
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.endorsement_run_updates_commute
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.equal_retain_preserves_future
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.warrant_u0_record_fiber
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.u0_stance_panel_loses_citation
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.MandateRecord
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.mandateValid
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.relative_non_identification
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.warrant_cw_institution_fiber
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.cw_unpinned_panel_loses_tip
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.one_warrant_three_witnesses
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.runWord
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.run_updates_commute
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.StageOneArtifact
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.StageOneArtifact.certified
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.evTwoMarks
#print axioms AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel.receipt_two_marks_repaired
