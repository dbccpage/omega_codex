import CognitiveWarfare.AtlasSpineLinks
import CognitiveWarfare.SyntheticTrials

/-!
# Derivation-Unit Catalogue & Transitive Axiom Gate Pilot (`DER-10568` / `M17`)

Core-only Lean 4.33.0 formalization for the second independent pilot on owed
node `DER-10568` (`M17`: `CognitiveWarfare.UnitCatalogue`), combining:
1. Exact `6`-signal bijection, `2 × 6` contingency partition, and `27,073` vs
   `27,109` (`DER-10538`) snapshot separation on `derivation_unit_catalogue.json`.
2. Finite counterexamples (`src01a1Row`, `src0fa4Row`) refuting
   `members = 1 → unit_kind = standalone`.
3. Commutative-idempotent join-semilattice tracking non-constructive choice or
   placeholder obligations transitively along declaration dependency graphs
   (`LIB-020889`, `OWE-8032`) and `CW` node-ID band checking (`DER-10500..10999`,
   `OWE-8000..8999`).

Rules:
- Core Lean 4.33.0 only (no Mathlib, propext and Quot.sound only).
- Uses `Terms` / `Receipt` terminology (`omega_codex/AGENTS.md`) and Claim Hygiene.
-/

set_option autoImplicit false

namespace Experiment.UnitCataloguePilot

/-! ## 1. Six-Signal Bijection and `2 × 6` Catalogue Contingency -/

inductive SignalTag
  | noCompressedResult
  | theoremLike
  | administrative
  | executableEvidence
  | definitionOrScope
  | externalComparative
  deriving DecidableEq, Repr

inductive CatalogueClass
  | expositoryContext
  | derivationCandidate
  | archiveAdministration
  | executableEvidence
  | modelContract
  | literatureScope
  deriving DecidableEq, Repr

inductive UnitKind
  | standalone
  | sourceGroup
  deriving DecidableEq, Repr

def classifySignal : SignalTag → CatalogueClass
  | .noCompressedResult => .expositoryContext
  | .theoremLike => .derivationCandidate
  | .administrative => .archiveAdministration
  | .executableEvidence => .executableEvidence
  | .definitionOrScope => .modelContract
  | .externalComparative => .literatureScope

def signalOfClass : CatalogueClass → SignalTag
  | .expositoryContext => .noCompressedResult
  | .derivationCandidate => .theoremLike
  | .archiveAdministration => .administrative
  | .executableEvidence => .executableEvidence
  | .modelContract => .definitionOrScope
  | .literatureScope => .externalComparative

theorem signalOfClass_classifySignal (s : SignalTag) :
    signalOfClass (classifySignal s) = s := by
  cases s <;> rfl

theorem classifySignal_signalOfClass (c : CatalogueClass) :
    classifySignal (signalOfClass c) = c := by
  cases c <;> rfl

def standaloneGroups : CatalogueClass → Nat
  | .archiveAdministration => 186
  | .derivationCandidate => 583
  | .executableEvidence => 218
  | .expositoryContext => 2059
  | .literatureScope => 23
  | .modelContract => 186

def sourceGroupGroups : CatalogueClass → Nat
  | .archiveAdministration => 943
  | .derivationCandidate => 1496
  | .executableEvidence => 719
  | .expositoryContext => 1428
  | .literatureScope => 210
  | .modelContract => 475

def sourceGroupMembers : CatalogueClass → Nat
  | .archiveAdministration => 6040
  | .derivationCandidate => 6811
  | .executableEvidence => 3858
  | .expositoryContext => 4372
  | .literatureScope => 1018
  | .modelContract => 1719

def headerClassCounts : CatalogueClass → Nat
  | .archiveAdministration => 1129
  | .derivationCandidate => 2079
  | .executableEvidence => 937
  | .expositoryContext => 3487
  | .literatureScope => 233
  | .modelContract => 661

def sumClasses (f : CatalogueClass → Nat) : Nat :=
  f .archiveAdministration + f .derivationCandidate + f .executableEvidence +
  f .expositoryContext + f .literatureScope + f .modelContract

def standaloneGroupSum : Nat := sumClasses standaloneGroups
def sourceGroupSum : Nat := sumClasses sourceGroupGroups
def sourceGroupMemberSum : Nat := sumClasses sourceGroupMembers
def headerClassSum : Nat := sumClasses headerClassCounts

theorem class_marginals_eq_header (c : CatalogueClass) :
    standaloneGroups c + sourceGroupGroups c = headerClassCounts c := by
  cases c <;> decide

theorem unit_kind_totals_eq_8526 :
    standaloneGroupSum = 3255 ∧
    sourceGroupSum = 5271 ∧
    standaloneGroupSum + sourceGroupSum = 8526 ∧
    headerClassSum = 8526 := by
  decide

theorem member_totals_and_prefix_partition :
    standaloneGroupSum + sourceGroupMemberSum = 27073 ∧
    41 + 2 + 60 + 26970 = 27073 := by
  decide

theorem catalogue_vs_atlas_spine_snapshot_gap :
    AtlasSpineLinks.statusSum = 40781 ∧
    (27073 : Nat) ≠ 27109 ∧
    27109 - 27073 = 36 ∧
    40781 - 27109 = 13672 := by
  decide

theorem ledger_and_catalogue_ordering :
    SyntheticTrials.checkedCards = 511 ∧
    AtlasSpineLinks.statusSum = 40781 ∧
    (27073 : Nat) < 27109 ∧
    27109 < AtlasSpineLinks.statusSum := by
  decide

/-! ## 2. `unit_kind` vs. `members = 1` Asymmetry and Source Types -/

structure CatalogueRowSummary where
  unitKind : UnitKind
  members : Nat
  sameSingletonId : Bool
  graphLinks : Nat
  deriving DecidableEq, Repr

def ValidCatalogueRow (r : CatalogueRowSummary) : Prop :=
  1 ≤ r.members ∧
  (r.unitKind = .standalone → r.members = 1 ∧ r.sameSingletonId = true)

theorem standalone_implies_single_member_and_same_id (r : CatalogueRowSummary)
    (hvalid : ValidCatalogueRow r) (hs : r.unitKind = .standalone) :
    r.members = 1 ∧ r.sameSingletonId = true :=
  hvalid.2 hs

def src01a1Row : CatalogueRowSummary := ⟨.sourceGroup, 1, true, 0⟩
def src0fa4Row : CatalogueRowSummary := ⟨.sourceGroup, 1, false, 0⟩

theorem src01a1_and_src0fa4_valid :
    ValidCatalogueRow src01a1Row ∧ ValidCatalogueRow src0fa4Row := by
  refine ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩⟩
  · intro h; cases h
  · intro h; cases h

theorem single_member_not_implies_standalone :
    ¬ (∀ r : CatalogueRowSummary, ValidCatalogueRow r → r.members = 1 → r.unitKind = .standalone) := by
  intro hclaim
  have hs : src01a1Row.unitKind = .standalone :=
    hclaim src01a1Row src01a1_and_src0fa4_valid.1 rfl
  cases hs

theorem singleton_and_multi_member_partition :
    3255 + 259 = 3514 ∧
    144 + 115 = 259 ∧
    5271 - 259 = 5012 ∧
    3514 + 5012 = 8526 := by
  decide

def distinctSourceTypes : List String :=
  ["docx", "ipynb", "json", "lean", "md", "pdf", "py", "rs", "tex", "txt", "zip"]

theorem sourceType_count_11 :
    distinctSourceTypes.length = 11 := by
  decide

/-! ## 3. Transitive Axiom-Purity Semilattice and CW Node-Band Gate -/

structure AxiomMask where
  propext : Bool
  quotSound : Bool
  classicalChoice : Bool
  placeholderAx : Bool
  deriving DecidableEq, Repr

def emptyMask : AxiomMask := ⟨false, false, false, false⟩

def joinMask (a b : AxiomMask) : AxiomMask :=
  { propext := a.propext || b.propext
    quotSound := a.quotSound || b.quotSound
    classicalChoice := a.classicalChoice || b.classicalChoice
    placeholderAx := a.placeholderAx || b.placeholderAx }

def isAllowedMask (m : AxiomMask) : Bool :=
  !m.classicalChoice && !m.placeholderAx

theorem joinMask_comm (a b : AxiomMask) : joinMask a b = joinMask b a := by
  rcases a with ⟨p1, q1, c1, s1⟩
  rcases b with ⟨p2, q2, c2, s2⟩
  cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;>
  cases c1 <;> cases c2 <;> cases s1 <;> cases s2 <;> rfl

theorem joinMask_assoc (a b c : AxiomMask) :
    joinMask (joinMask a b) c = joinMask a (joinMask b c) := by
  rcases a with ⟨p1, q1, c1, s1⟩
  rcases b with ⟨p2, q2, c2, s2⟩
  rcases c with ⟨p3, q3, c3, s3⟩
  dsimp [joinMask]
  rw [Bool.or_assoc, Bool.or_assoc, Bool.or_assoc, Bool.or_assoc]

theorem joinMask_idem (a : AxiomMask) : joinMask a a = a := by
  rcases a with ⟨p, q, c, s⟩
  cases p <;> cases q <;> cases c <;> cases s <;> rfl

theorem isAllowedMask_join_iff (a b : AxiomMask) :
    isAllowedMask (joinMask a b) = true ↔ (isAllowedMask a = true ∧ isAllowedMask b = true) := by
  rcases a with ⟨_, _, c1, s1⟩
  rcases b with ⟨_, _, c2, s2⟩
  cases c1 <;> cases c2 <;> cases s1 <;> cases s2 <;> simp [isAllowedMask, joinMask]

theorem choice_or_sorry_contaminates_downstream (direct dep : AxiomMask)
    (hbad : dep.classicalChoice = true ∨ dep.placeholderAx = true) :
    isAllowedMask (joinMask direct dep) = false := by
  rcases direct with ⟨_, _, cd, sd⟩
  rcases dep with ⟨_, _, c2, s2⟩
  dsimp at hbad
  rcases hbad with hc | hs
  · rw [hc]; cases cd <;> cases sd <;> cases s2 <;> rfl
  · rw [hs]; cases cd <;> cases sd <;> cases c2 <;> rfl

def transitiveMask (self : AxiomMask) (deps : List AxiomMask) : AxiomMask :=
  deps.foldl joinMask self

theorem transitiveMask_allowed_iff (deps : List AxiomMask) (self : AxiomMask) :
    isAllowedMask (transitiveMask self deps) = true ↔
      (isAllowedMask self = true ∧ deps.all isAllowedMask = true) := by
  induction deps generalizing self with
  | nil =>
    simp [transitiveMask]
  | cons d ds ih =>
    change isAllowedMask (transitiveMask (joinMask self d) ds) = true ↔
      (isAllowedMask self = true ∧ (isAllowedMask d && ds.all isAllowedMask) = true)
    rw [ih (joinMask self d), isAllowedMask_join_iff self d, Bool.and_eq_true, and_assoc]

inductive NodeTag
  | der (n : Nat)
  | owe (n : Nat)
  | other
  deriving DecidableEq, Repr

def inCwBand : NodeTag → Bool
  | .der n => decide (10500 ≤ n) && decide (n ≤ 10999)
  | .owe n => decide (8000 ≤ n) && decide (n ≤ 8999)
  | .other => false

theorem cw_m17_and_owe8032_in_band :
    inCwBand (.der 10568) = true ∧
    inCwBand (.owe 8032) = true ∧
    inCwBand (.der 10500) = true ∧
    inCwBand (.der 10999) = true ∧
    inCwBand (.owe 8000) = true ∧
    inCwBand (.owe 8999) = true := by
  decide

theorem cw_out_of_band_rejected :
    inCwBand (.der 10499) = false ∧
    inCwBand (.der 11000) = false ∧
    inCwBand (.owe 7999) = false ∧
    inCwBand (.owe 9000) = false ∧
    inCwBand .other = false := by
  decide

end Experiment.UnitCataloguePilot

#print axioms Experiment.UnitCataloguePilot.signalOfClass_classifySignal
#print axioms Experiment.UnitCataloguePilot.classifySignal_signalOfClass
#print axioms Experiment.UnitCataloguePilot.class_marginals_eq_header
#print axioms Experiment.UnitCataloguePilot.unit_kind_totals_eq_8526
#print axioms Experiment.UnitCataloguePilot.member_totals_and_prefix_partition
#print axioms Experiment.UnitCataloguePilot.catalogue_vs_atlas_spine_snapshot_gap
#print axioms Experiment.UnitCataloguePilot.ledger_and_catalogue_ordering
#print axioms Experiment.UnitCataloguePilot.standalone_implies_single_member_and_same_id
#print axioms Experiment.UnitCataloguePilot.src01a1_and_src0fa4_valid
#print axioms Experiment.UnitCataloguePilot.single_member_not_implies_standalone
#print axioms Experiment.UnitCataloguePilot.singleton_and_multi_member_partition
#print axioms Experiment.UnitCataloguePilot.sourceType_count_11
#print axioms Experiment.UnitCataloguePilot.joinMask_comm
#print axioms Experiment.UnitCataloguePilot.joinMask_assoc
#print axioms Experiment.UnitCataloguePilot.joinMask_idem
#print axioms Experiment.UnitCataloguePilot.isAllowedMask_join_iff
#print axioms Experiment.UnitCataloguePilot.choice_or_sorry_contaminates_downstream
#print axioms Experiment.UnitCataloguePilot.transitiveMask_allowed_iff
#print axioms Experiment.UnitCataloguePilot.cw_m17_and_owe8032_in_band
#print axioms Experiment.UnitCataloguePilot.cw_out_of_band_rejected
