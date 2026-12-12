import Aleph.«1.1.0.0.36.GenesisIsoTransport»
import Aleph.«1.1.0.0.152.RungDemandAndClassCount»
import Aleph.«1.1.0.0.180.WdpBatch12»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/StakeMenuTransport.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


namespace WitnessedDifference.StakeMenuTransport
open WdpBatch9 WdpBatch10 WdpBatch12 RungIso GenesisIsoTransport RungDemandAndClassCount

private def uniqueContexts : List RungCtx → List RungCtx
  | [] => []
  | c :: cs => let rest := uniqueContexts cs
               if c ∈ rest then rest else c :: rest

private theorem unique_spec (cs : List RungCtx) :
    (uniqueContexts cs).Nodup ∧ ∀ c, c ∈ uniqueContexts cs ↔ c ∈ cs := by
  induction cs with
  | nil => simp [uniqueContexts]
  | cons c cs ih =>
    by_cases h : c ∈ uniqueContexts cs
    · simp only [uniqueContexts, if_pos h]
      exact ⟨ih.1, fun x => by
        rw [ih.2, List.mem_cons]
        exact ⟨Or.inr, fun hx => hx.elim (fun e => e ▸ (ih.2 c).mp h) id⟩⟩
    · simp [uniqueContexts, h, ih.1, ih.2]

def profile (r : RungRegime) (d : Nat) : List RungCtx :=
  (uniqueContexts (allWfContexts r)).filter fun c => decide (derivableRung r (plugCtx c d))

theorem mem_profile (r : RungRegime) (d : Nat) (c : RungCtx) :
    c ∈ profile r d ↔ wfCtx r c ∧ derivableRung r (plugCtx c d) := by
  simp [profile, (unique_spec _).2, mem_allWfContexts_iff]

private theorem profile_le {r s : RungRegime} (σ : Iso r s) {d : Nat} (hd : d < r.data) :
    (profile r d).length ≤ (profile s (σ.dmap d)).length := by
  apply count_le_of_inv σ.cmap σ.symm.cmap
  · exact (unique_spec _).1.filter _
  · intro c hc
    exact cmap_symm_cmap σ ((mem_profile ..).mp hc).1
  · intro c hc
    obtain ⟨hw, hp⟩ := (mem_profile ..).mp hc
    exact (mem_profile ..).mpr ⟨wfCtx_cmap σ hw, (derivable_cmap σ hw hd).mp hp⟩

theorem profile_card_iso {r s : RungRegime} (σ : Iso r s) {d : Nat} (hd : d < r.data) :
    (profile r d).length = (profile s (σ.dmap d)).length := by
  apply Nat.le_antisymm (profile_le σ hd)
  have h := profile_le σ.symm (σ.dmap_lt d hd)
  change _ ≤ (profile r (σ.dinv (σ.dmap d))).length at h
  rwa [σ.dinv_dmap d hd] at h

/-- All nine source label functions use the same finite observable interface. -/
structure Observation where
  equalProfiles : Bool
  leftSize : Nat
  rightSize : Nat
  oneOrbit : Bool
  classes : Nat
  requirement : Bool

def verdict (rule : StakeMenuRule) (o : Observation) : StakeLabel :=
  match rule with
  | .E1 => if o.equalProfiles then .same else .apart
  | .E2 => if o.leftSize = 0 ∧ o.rightSize = 0 then .same else .apart
  | .E3 => if o.oneOrbit then .same else .apart
  | .E4 => if o.oneOrbit then .apart else .same
  | .E5 => if o.leftSize = o.rightSize then .same else .apart
  | .E6 => if o.oneOrbit ∧ o.leftSize = o.rightSize then .same else .free
  | .E7 => if (o.leftSize == 0) != (o.rightSize == 0) then .apart else .free
  | .E8 => if o.requirement then .apart else .free
  | .E9 => if o.classes = 1 then .same else .apart

def observe (r : RungRegime) (i j : Nat) (orbit : Bool) : Observation :=
  ⟨collapsedGeneralBool r i j, (profile r i).length, (profile r j).length,
    orbit, classCount r, decide (ReqMember r i j)⟩

theorem observe_iso {r s : RungRegime} (σ : Iso r s) {i j : Nat} (hi : i < r.data)
    (hj : j < r.data) (orbit : Bool) :
    observe r i j orbit = observe s (σ.dmap i) (σ.dmap j) orbit := by
  have col : collapsedGeneralBool r i j = collapsedGeneralBool s (σ.dmap i) (σ.dmap j) :=
    Bool.eq_iff_iff.mpr ((collapsedGeneralBool_iff_collapsed ..).trans
      ((collapsed_iso σ hi hj).trans (collapsedGeneralBool_iff_collapsed ..).symm))
  simp only [observe, col, profile_card_iso σ hi, profile_card_iso σ hj, classCount_iso σ,
    propext (reqMember_iso σ hi hj)]

/-- Substitute orbit membership into the two verdicts. Equal verdicts require no orbit decision. -/
def readsLabel (rule : StakeMenuRule) (l : StakeLabel) (r : RungRegime) (i j : Nat) : Prop :=
  match verdict rule (observe r i j true) == l, verdict rule (observe r i j false) == l with
  | true, true => True
  | true, false => OneOrbit r i j
  | false, true => ¬ OneOrbit r i j
  | false, false => False

theorem readsLabel_agrees (rule : StakeMenuRule) (l : StakeLabel) (r : RungRegime) (i j : Nat)
    (b : Bool) (hb : b = true ↔ OneOrbit r i j) :
    readsLabel rule l r i j ↔ verdict rule (observe r i j b) = l := by
  unfold readsLabel
  rw [← beq_iff_eq]
  cases b <;> cases hp : (verdict rule (observe r i j true) == l) <;>
    cases hn : (verdict rule (observe r i j false) == l) <;> simp_all

def reading (rule : StakeMenuRule) : Reading where
  apart := readsLabel rule .apart
  same := readsLabel rule .same

theorem reading_carried (rule : StakeMenuRule) : Carried (reading rule) := by
  intro r s σ i j hi hj
  simp only [reading, readsLabel, observe_iso σ hi hj, propext (oneOrbit_iso σ hi hj), iff_self, and_self]

/-- The label map itself is one capability. Function equality compares its actual verdicts. -/
inductive Capability where
  | observable (o : StakeObservable)
  | labelMap (f : Observation → StakeLabel)

def capabilities (r : StakeMenuRule) : List Capability :=
  (ruleObservables r).map Capability.observable ++ [.labelMap (verdict r)]

private def emptyCell : Observation := ⟨true, 0, 0, true, 1, false⟩

theorem label_maps_separate :
    (ruleObservables .E3 = ruleObservables .E4 ∧ capabilities .E3 ≠ capabilities .E4) ∧
    (ruleObservables .E2 = ruleObservables .E7 ∧ capabilities .E2 ≠ capabilities .E7) := by
  constructor <;> refine ⟨rfl, fun h => ?_⟩
  · have e : verdict .E3 = verdict .E4 := by simpa [capabilities, ruleObservables] using h
    exact (by decide : verdict .E3 emptyCell ≠ verdict .E4 emptyCell) (congrFun e emptyCell)
  · have e : verdict .E2 = verdict .E7 := by simpa [capabilities, ruleObservables] using h
    exact (by decide : verdict .E2 emptyCell ≠ verdict .E7 emptyCell) (congrFun e emptyCell)

def refinedCount (e : EngineDecl) : Nat :=
  3 + (capabilities e.rule).length + 1 + validityClauseCount e.validity + contCapCount1 e.cont

theorem refined_minimum :
    allEngines.length = 144 ∧ minEngineE1 ∈ allEngines ∧ refinedCount minEngineE1 = 7 ∧
    ∀ e ∈ allEngines, 7 ≤ refinedCount e := by
  refine ⟨c1_engine_class_144_and_no_initial.1, by decide, rfl, fun e _ => ?_⟩
  have h := (engineCapCount1_bounds e).1.1
  simp [refinedCount, capabilities, engineCapCount1, ruleObsCount] at h ⊢
  omega

def IncreasingUniform (S : Stake) := ∃ l, ∀ i j, i < j → S i j = l

theorem transport_increasing {S : Stake} (h : IncreasingUniform S) {r s : RungRegime}
    (σ : Iso r s) : HasDemand S r ↔ HasDemand S s := by
  obtain ⟨l, hl⟩ := h
  have keep {a b : RungRegime} (t : Iso a b) : LabelPreserved S t := by
    intro i j hij _
    exact ⟨fun h => (hl _ _ h).trans (hl _ _ hij).symm,
      fun h => (hl _ _ h).trans (hl _ _ hij).symm⟩
  exact ⟨hasDemand_fwd σ (keep σ), hasDemand_fwd σ.symm (keep σ.symm)⟩

def directionalStake : Stake := fun i j => if i < j then .apart else .free

theorem uniform_not_necessary :
    ¬ Uniform directionalStake ∧ IncreasingUniform directionalStake ∧
    ∀ {r s : RungRegime}, Iso r s → (HasDemand directionalStake r ↔ HasDemand directionalStake s) := by
  have inc : IncreasingUniform directionalStake :=
    ⟨.apart, fun i j h => if_pos h⟩
  refine ⟨?_, inc, fun σ => transport_increasing inc σ⟩
  rintro ⟨l, hl⟩
  have e := (hl 0 1 (by decide)).trans (hl 1 0 (by decide)).symm
  contradiction

end WitnessedDifference.StakeMenuTransport
