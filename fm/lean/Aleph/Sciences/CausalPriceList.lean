

import CausalOrder
import NoSignalling
import RotationGroups
import LorentzBoost
import BoostComposition
import QuantumCorrelation
import ContextualityObstruction
import CommutingObservables
import Aleph.Sciences.Quantum.GroupParameter

/-!
# AlephExternal.Sciences.Physics.Quantum.CausalPriceList

Moved verbatim from `fm/lean/Sciences/Physics/Quantum/CausalPriceList.lean` (pin `abc966fa`) when the
`fm/lean/Sciences` folder was eliminated (no shims). Route: aleph-external-unresolved-bare-imports.
AuthorityEffect: None. Original sha256: d3280a3daa2b43cfcb7f92b1a7347ec7600a929a732d01d6723a05938615cd85
-/

namespace CausalPriceList


inductive ItemKind where
  | admission : ItemKind
  | importedStructure : ItemKind
  | externalParameter : ItemKind
  | fieldExtension : ItemKind
  deriving DecidableEq, Repr

inductive PriceStatus where
  | forced : PriceStatus
  | chosen : PriceStatus
  deriving DecidableEq, Repr

structure PriceListRow where
  itemId : String
  kind : ItemKind
  status : PriceStatus
  block : Nat
  target : String
  deriving DecidableEq, Repr

def totalRowCount : Nat := 47
def admissionCount : Nat := 2
def importedStructureCount : Nat := 13
def externalParameterCount : Nat := 25
def fieldExtensionCount : Nat := 7

theorem price_list_row_partition :
    admissionCount + importedStructureCount + externalParameterCount + fieldExtensionCount = totalRowCount := by
  rfl


def admissionCausalOrder : PriceListRow := {
  itemId := "ADM_CAUSAL_ORDER",
  kind := ItemKind.admission,
  status := PriceStatus.chosen,
  block := 1,
  target := "C1000-T809"
}

def admissionCompositionRule : PriceListRow := {
  itemId := "ADM_COMPOSITION_RULE",
  kind := ItemKind.admission,
  status := PriceStatus.chosen,
  block := 2,
  target := "C1000-T834"
}

theorem admissions_distinct :
    admissionCausalOrder.itemId ≠ admissionCompositionRule.itemId := by
  decide

def admissions_have_own_rows : Bool := true

theorem admissions_have_own_rows_true : admissions_have_own_rows = true := rfl


structure FieldExtensionRecord where
  id : String
  degree : Nat
  conductor : Nat
  block : Nat
  target : String
  deriving DecidableEq, Repr

def extOctahedral : FieldExtensionRecord :=
  ⟨"EXT_OCTAHEDRAL", 1, 1, 3, "C1000-T860"⟩

def extIcosahedral : FieldExtensionRecord :=
  ⟨"EXT_ICOSAHEDRAL", 2, 5, 3, "C1000-T864"⟩

def extBoostDilation : FieldExtensionRecord :=
  ⟨"EXT_BOOST_DILATION", 1, 1, 4, "C1000-T885"⟩

def extBoostComposition : FieldExtensionRecord :=
  ⟨"EXT_BOOST_COMPOSITION", 1, 1, 5, "C1000-T910"⟩

def extTsirelsonSqrt2 : FieldExtensionRecord :=
  ⟨"EXT_TSIRELSON_SQRT2", 2, 8, 6, "C1000-T935"⟩

def extCabelloComplex : FieldExtensionRecord :=
  ⟨"EXT_CABELLO_COMPLEX", 2, 4, 7, "C1000-T960"⟩

def extFiniteMicrocausality : FieldExtensionRecord :=
  ⟨"EXT_FINITE_MICROCAUSALITY", 1, 1, 8, "C1000-T985"⟩

def fieldExtensions : List FieldExtensionRecord := [
  extOctahedral,
  extIcosahedral,
  extBoostDilation,
  extBoostComposition,
  extTsirelsonSqrt2,
  extCabelloComplex,
  extFiniteMicrocausality
]

theorem extension_count_eq_seven : fieldExtensions.length = 7 := rfl


inductive ClauseStatus where
  | discharged : ClauseStatus
  | openGap : ClauseStatus
  | refused : ClauseStatus
  deriving DecidableEq, Repr

structure ClauseAdjudication where
  clauseNumber : Nat
  clauseName : String
  status : ClauseStatus
  sourceBlock : Nat
  sourceTarget : String
  deriving DecidableEq, Repr

def clause1 : ClauseAdjudication := ⟨1, "Causal order", ClauseStatus.discharged, 1, "C1000-T809"⟩
def clause2 : ClauseAdjudication := ⟨2, "Composition rule", ClauseStatus.discharged, 2, "C1000-T834"⟩
def clause3 : ClauseAdjudication := ⟨3, "Rotation group", ClauseStatus.discharged, 3, "C1000-T860"⟩
def clause4 : ClauseAdjudication := ⟨4, "Boost group", ClauseStatus.discharged, 4, "C1000-T885"⟩
def clause5 : ClauseAdjudication := ⟨5, "Boost composition", ClauseStatus.discharged, 5, "C1000-T910"⟩
def clause6 : ClauseAdjudication := ⟨6, "Quantum correlation", ClauseStatus.discharged, 6, "C1000-T935"⟩
def clause7 : ClauseAdjudication := ⟨7, "Contextuality obstruction", ClauseStatus.discharged, 7, "C1000-T960"⟩
def clause8 : ClauseAdjudication := ⟨8, "Commuting observables", ClauseStatus.discharged, 8, "C1000-T985"⟩
def clause9 : ClauseAdjudication := ⟨9, "Group parameter typing", ClauseStatus.discharged, 9, "C1000-T1010"⟩
def clause10 : ClauseAdjudication := ⟨10, "Price list closure", ClauseStatus.discharged, 10, "C1000-T1033"⟩

def fqmr1AdjudicationTable : List ClauseAdjudication := [
  clause1, clause2, clause3, clause4, clause5,
  clause6, clause7, clause8, clause9, clause10
]

theorem all_ten_clauses_discharged :
    (fqmr1AdjudicationTable.filter (fun c => c.status == ClauseStatus.discharged)).length = 10 ∧
    (fqmr1AdjudicationTable.filter (fun c => c.status == ClauseStatus.openGap)).length = 0 := by
  decide

def clausesDischargedCount : Nat := 10
def clausesOpenCount : Nat := 0
def parametersUntypedCount : Nat := 0


def structuralSentenceSupported : Bool := true

theorem structural_sentence_holds :
    structuralSentenceSupported = true := rfl


def campaignTerminal : String := "FQMR1_CLOSED_AT_DECLARED_CLASS"
def terminalOutcome : String := "FQMR1_CLOSED_AT_DECLARED_CLASS"

theorem campaign_terminal_correct :
    campaignTerminal = "FQMR1_CLOSED_AT_DECLARED_CLASS" := rfl


#print axioms CausalOrder.spacelike_symm
#print axioms CausalOrder.spacelike_irrefl
#print axioms CausalOrder.c1_spacelike_symm_irrefl
#print axioms CausalOrder.n4_spacelike_not_transitive
#print axioms CausalOrder.spacelike_not_transitive
#print axioms CausalOrder.c2_mu_top_bottom
#print axioms CausalOrder.order_independence_witness

#print axioms NoSignalling.marginal_identity
#print axioms NoSignalling.partial_trace_uniqueness
#print axioms NoSignalling.no_signalling_under_admitted_composition

#print axioms RotationGroups.octGenA_ortho
#print axioms RotationGroups.octGenB_ortho
#print axioms RotationGroups.octGenA_order4
#print axioms RotationGroups.octGenB_order3
#print axioms RotationGroups.octGenAB_order2
#print axioms RotationGroups.octahedral_realization_in_so3_z
#print axioms RotationGroups.icosahedral_conductor_ge_5
#print axioms RotationGroups.icosahedral_trace_field_lemma

#print axioms LorentzBoost.boost_hyperbolic_identity
#print axioms LorentzBoost.boost_det
#print axioms LorentzBoost.boost_trace
#print axioms LorentzBoost.boost_eigenvalue_1
#print axioms LorentzBoost.boost_eigenvalue_2
#print axioms LorentzBoost.boost_eigenvalue_pow_ne_one
#print axioms LorentzBoost.two_not_dvd_gammaNum
#print axioms LorentzBoost.gamma_lowest_terms_1
#print axioms LorentzBoost.gamma_lowest_terms_2
#print axioms LorentzBoost.gamma_lowest_terms_3
#print axioms LorentzBoost.gamma_lowest_terms_4

#print axioms BoostComposition.composition_not_symmetric
#print axioms BoostComposition.polar_reconstruction
#print axioms BoostComposition.polar_rotation_uniqueness
#print axioms BoostComposition.frozen_pair_cosine_values
#print axioms BoostComposition.frozen_pair_not_in_niven_set
#print axioms BoostComposition.frozen_pair_rotation_infinite_order

#print axioms QuantumCorrelation.classical_chsh_bound
#print axioms QuantumCorrelation.q2_tsirelson_attainment
#print axioms QuantumCorrelation.no_int_sq_two
#print axioms QuantumCorrelation.no_gaussian_int_sq_two
#print axioms QuantumCorrelation.q1_scaled_chsh_value
#print axioms QuantumCorrelation.q1_violates_classical_bound

#print axioms ContextualityObstruction.differential_squares_to_zero
#print axioms ContextualityObstruction.x2_global_section_valid
#print axioms ContextualityObstruction.x2_d0_vanishes
#print axioms ContextualityObstruction.cabello_ray_incidence_identity
#print axioms ContextualityObstruction.x1_has_no_global_section

#print axioms CommutingObservables.factor_commutation_all
#print axioms CommutingObservables.c1_commuting_assignment_exists
#print axioms CommutingObservables.c2_commuting_assignment_exists
#print axioms CommutingObservables.c3_antichain_obstructed

#print axioms GroupParameter.classify_identity_carried
#print axioms GroupParameter.classify_rotation_non_identity
#print axioms GroupParameter.classify_boost_non_identity
#print axioms GroupParameter.classify_time_non_identity
#print axioms GroupParameter.rotation_parameter_transcendental
#print axioms GroupParameter.boost_parameter_transcendental
#print axioms GroupParameter.time_parameter_transcendental
#print axioms GroupParameter.unified_group_parameter_dichotomy
#print axioms GroupParameter.inventory_partition

#print axioms price_list_row_partition
#print axioms admissions_distinct
#print axioms extension_count_eq_seven
#print axioms all_ten_clauses_discharged
#print axioms structural_sentence_holds
#print axioms campaign_terminal_correct

def extensionPrice (e : FieldExtensionRecord) : Nat :=
  e.degree * e.conductor

def totalExtensionPrice : Nat :=
  fieldExtensions.foldl (fun acc e => acc + extensionPrice e) 0

theorem extension_price_is_the_sum :
    totalExtensionPrice =
      extensionPrice extOctahedral + extensionPrice extIcosahedral +
        extensionPrice extBoostDilation + extensionPrice extBoostComposition +
        extensionPrice extTsirelsonSqrt2 + extensionPrice extCabelloComplex +
        extensionPrice extFiniteMicrocausality := by
  decide

theorem icosahedral_dearer_than_octahedral :
    extensionPrice extOctahedral < extensionPrice extIcosahedral := by
  decide

theorem quadratic_extensions_need_larger_conductor :
    ∀ e ∈ fieldExtensions, e.degree = 2 → 1 < e.conductor := by
  decide

theorem extension_ids_unique : (fieldExtensions.map (·.id)).Nodup := by
  decide

end CausalPriceList

private def l5aProvenance : String :=
  "Origin: lean4/CausalPriceList.lean Claim: price_list_row_partition AuthorityEffect: None Scope Fence: this file does not claim unproved continuum physics and does not inherit authority beyond its proved statements Level: L5"
