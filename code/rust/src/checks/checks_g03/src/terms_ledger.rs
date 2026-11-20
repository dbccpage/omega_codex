//! Shared terms ledger for `dag/derivation_dag.json` and `dag/codex_spine.json`.
//!
//! Each row accounts for one key of `terms_catalog`: the node that `supplies_terms` for it,
//! the supplier `status_detail`, how many nodes list the key in `holds_on`, which main-line
//! spine rungs (`R1`..`R7`) and non-main-line bands hold on it, and its retirement receipt
//! fate (`OPEN` until a `RetirementReceipt` is recorded in `RETIRED_TERMS`).

use crate::next_owed::frontier;
use crate::pyjson::J;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

/// Main-line spine rungs in canonical ladder order.
pub const MAIN_LINE_RUNGS: [&str; 7] = ["R1", "R2", "R3", "R4", "R5", "R6", "R7"];

/// Non-main-line placements in `dag/codex_spine.json` order followed by `NONE`.
pub const BAND_ORDER: [&str; 8] = [
    "B-GEO",
    "B-PHYS",
    "B-GOV",
    "B-AUDIT",
    "B-EXT",
    "B-BRANCH",
    "B-INTAKE",
    "NONE",
];

/// Typed refusal returned when ledger inputs, retirement receipts, or arithmetic bounds fail.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refused {
    Overflow {
        operation: &'static str,
        context: String,
    },
    InvalidDag(String),
    InvalidSpine(String),
    UnknownSupplier {
        term: String,
        supplier: String,
    },
    UnknownTermHeld {
        node: String,
        term: String,
    },
    DuplicateRetirement {
        term: String,
    },
    InvalidRetirement {
        term: String,
        reason: String,
    },
}

impl fmt::Display for Refused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Refused::Overflow { operation, context } => {
                write!(f, "integer overflow in {operation} ({context})")
            }
            Refused::InvalidDag(msg) => write!(f, "invalid DAG input: {msg}"),
            Refused::InvalidSpine(msg) => write!(f, "invalid spine input: {msg}"),
            Refused::UnknownSupplier { term, supplier } => {
                write!(f, "term `{term}` names unknown supplier node `{supplier}`")
            }
            Refused::UnknownTermHeld { node, term } => {
                write!(f, "node `{node}` lists unknown key `{term}` in holds_on")
            }
            Refused::DuplicateRetirement { term } => {
                write!(f, "duplicate retirement receipt for term `{term}`")
            }
            Refused::InvalidRetirement { term, reason } => {
                write!(f, "invalid retirement receipt for term `{term}`: {reason}")
            }
        }
    }
}

impl std::error::Error for Refused {}

/// Checked addition on `usize` returning `Refused::Overflow` instead of wrapping or panicking.
pub fn checked_add_usize(
    lhs: usize,
    rhs: usize,
    context: impl Into<String>,
) -> Result<usize, Refused> {
    lhs.checked_add(rhs).ok_or_else(|| Refused::Overflow {
        operation: "checked_add",
        context: context.into(),
    })
}

/// Checked subtraction on `usize` returning `Refused::Overflow` on underflow.
pub fn checked_sub_usize(
    lhs: usize,
    rhs: usize,
    context: impl Into<String>,
) -> Result<usize, Refused> {
    lhs.checked_sub(rhs).ok_or_else(|| Refused::Overflow {
        operation: "checked_sub",
        context: context.into(),
    })
}

/// Checked multiplication on `usize` returning `Refused::Overflow` instead of wrapping.
pub fn checked_mul_usize(
    lhs: usize,
    rhs: usize,
    context: impl Into<String>,
) -> Result<usize, Refused> {
    lhs.checked_mul(rhs).ok_or_else(|| Refused::Overflow {
        operation: "checked_mul",
        context: context.into(),
    })
}

/// Checked conversion from `u64` to `usize` returning `Refused::Overflow` if out of range.
pub fn checked_usize_from_u64(
    value: u64,
    context: impl Into<String>,
) -> Result<usize, Refused> {
    usize::try_from(value).map_err(|_| Refused::Overflow {
        operation: "usize_try_from_u64",
        context: context.into(),
    })
}

/// Static retirement kind recorded in [`RETIRED_TERMS`] across Stages 1-10.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RetiredFate {
    Priced {
        principle: &'static str,
        derivation: &'static str,
    },
    MergedInto {
        target_term: &'static str,
    },
    DischargedBy {
        derivation: &'static str,
    },
    Needed {
        derivation: &'static str,
    },
}

/// Source-bound evidence attached to a canonical [`RetirementReceipt`] in [`RETIRED_TERMS`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RetirementEvidence {
    pub commit: &'static str,
    pub lean_file: &'static str,
    pub lean_theorems: &'static [&'static str],
    pub host_soundness_deps: &'static [&'static str],
    pub rust_replay: &'static str,
}

/// Static receipt binding one `terms_catalog` key to a non-open fate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RetirementReceipt {
    pub term: &'static str,
    pub fate: RetiredFate,
    pub evidence: Option<RetirementEvidence>,
}

/// Explicit retirement table populated stage by stage across Stages 1-10.
pub static RETIRED_TERMS: &[RetirementReceipt] = &[
    RetirementReceipt {
        term: "U0_free_single_orbit",
        fate: RetiredFate::Needed {
            derivation: "DER-14100",
        },
        evidence: Some(RetirementEvidence {
            commit: "91f9b6a93bb6cf8db38eae8c165b96c6ef2cfb7b",
            lean_file: "lean4/WitnessedDifference/LeftTailMinimality.lean",
            lean_theorems: &[
                "w0Prop_iff_ends_with_tight",
                "cand1_tri_countermodel",
                "cand2_k22_countermodel",
                "partnerUnique_uniform_ends_implies_uniqueChoiceBool",
                "cand3_twisted_cycle3_no_sections",
                "interpretsU0_iff",
                "u0_minimal_in_c_left_tail",
            ],
            host_soundness_deps: &["propext", "Quot.sound"],
            rust_replay: "code/rust/src/checks/checks_g07/tests/test_left_tail_stage1.rs",
        }),
    },
    RetirementReceipt {
        term: "S1_off_diagonal_pair_witness",
        fate: RetiredFate::Needed {
            derivation: "DER-14101",
        },
        evidence: Some(RetirementEvidence {
            commit: "91f9b6a93bb6cf8db38eae8c165b96c6ef2cfb7b",
            lean_file: "lean4/WitnessedDifference/FormerTwonessBoundary.lean",
            lean_theorems: &[
                "oneClosed_atMostOne",
                "oneClosed_no_offDiagonal",
                "oneClosed_no_bool_embeds",
                "twoness_entry_equivalences",
                "subcarrierEnds_iff_offDiagonal",
                "not_atMostOne_to_offDiagonal_iff_dne",
            ],
            host_soundness_deps: &["Quot.sound"],
            rust_replay: "code/rust/src/checks/checks_g07/tests/test_left_tail_stage1.rs",
        }),
    },
    RetirementReceipt {
        term: "decidable_carrier_equality_terms",
        fate: RetiredFate::DischargedBy {
            derivation: "DER-403",
        },
        evidence: Some(RetirementEvidence {
            commit: "dfe9bdce495cbcc0385a20ba3cd8d5e2d246ea08",
            lean_file: "lean4/WitnessedDifference/HornAbovePointConverse.lean",
            lean_theorems: &[
                "transfers_above_point_imp_entails_forces_singleton",
                "transfers_above_point_iff_entails_forces_singleton",
            ],
            host_soundness_deps: &["propext", "Quot.sound"],
            rust_replay: "code/rust/tests/spine/supply.rs",
        }),
    },
    RetirementReceipt {
        term: "translation_event_list_selection_terms",
        fate: RetiredFate::Needed {
            derivation: "DER-14202",
        },
        evidence: Some(RetirementEvidence {
            commit: "6ea0d4f54542cf26f4666ff4f70abddd6ef5f9ed",
            lean_file: "lean4/WitnessedDifference/SuccessionTranslationTotals.lean",
            lean_theorems: &[
                "sim_endpoints_agree",
                "owe34_fixed_enc_branchHost_nonunique",
                "owe34_regHost_fixed_enc_stutter",
                "owe34_unfixed_enc_occHost_diverges",
                "sim_tr_unique_of_runInjective",
                "occStep_sim_tr_unique",
            ],
            host_soundness_deps: &["propext", "Quot.sound"],
            rust_replay: "code/rust/src/checks/checks_g07/tests/test_code_universe_stage2.rs",
        }),
    },
    RetirementReceipt {
        term: "record_totals_map_terms",
        fate: RetiredFate::DischargedBy {
            derivation: "DER-14202",
        },
        evidence: Some(RetirementEvidence {
            commit: "6ea0d4f54542cf26f4666ff4f70abddd6ef5f9ed",
            lean_file: "lean4/WitnessedDifference/SuccessionTranslationTotals.lean",
            lean_theorems: &[
                "totals_empty16",
                "totals_potential",
                "totals_mass",
                "step16_to_totals_step",
                "reach16_to_totals_run",
                "owe35_totals_homomorphism",
                "rst_lower_and_mass_via_totals",
                "totals_step_oneTerm_identify_gap",
                "totals_step_pair_fibre_gap",
            ],
            host_soundness_deps: &["propext", "Quot.sound"],
            rust_replay: "code/rust/src/checks/checks_g07/tests/test_code_universe_stage2.rs",
        }),
    },
    RetirementReceipt {
        term: "presentation_record_equality_terms",
        fate: RetiredFate::DischargedBy {
            derivation: "DER-14300",
        },
        evidence: Some(RetirementEvidence {
            commit: "f186696cd08e6aa983d674ad2ac54f0f636590fb",
            lean_file: "lean4/WitnessedDifference/WitnessedIdentityGroupoid.lean",
            lean_theorems: &[
                "bwd_car_htpy",
                "bwd_res_htpy",
                "wpath2_subsingleton",
                "interchange",
                "compPath_assoc",
                "eq_of_wpath2",
                "wpath2_nonempty_iff_eq",
                "xorPres_paths_distinct",
                "offImagePres_same_pairs_no_wpath2",
            ],
            host_soundness_deps: &["Quot.sound"],
            rust_replay: "code/rust/src/checks/checks_g07/tests/test_witnessed_identity_stage3.rs",
        }),
    },
    RetirementReceipt {
        term: "heterogeneous_crossing_carrier_terms",
        fate: RetiredFate::DischargedBy {
            derivation: "DER-14301",
        },
        evidence: Some(RetirementEvidence {
            commit: "f186696cd08e6aa983d674ad2ac54f0f636590fb",
            lean_file: "lean4/WitnessedDifference/ReadoutPathDescent.lean",
            lean_theorems: &[
                "transportCarrier_comp",
                "transportCarrier_wpath2",
                "transportRes_wpath2",
                "transportPair_comp",
                "transportPair_wpath2",
                "heterogeneous_bool_fin2_crossing",
                "factorsThroughPresClass_iff_pathInvariant",
                "selfPathInvariant_iff_reportDescends",
            ],
            host_soundness_deps: &["propext", "Quot.sound"],
            rust_replay: "code/rust/src/checks/checks_g07/tests/test_witnessed_identity_stage3.rs",
        }),
    },
    RetirementReceipt {
        term: "univalent_identity_host_terms",
        fate: RetiredFate::Needed {
            derivation: "DER-14302",
        },
        evidence: Some(RetirementEvidence {
            commit: "f186696cd08e6aa983d674ad2ac54f0f636590fb",
            lean_file: "lean4/WitnessedDifference/WitnessedUnivalencePrice.lean",
            lean_theorems: &[
                "isSetPres_iff_aut_trivial",
                "not_isSetPres_xorPres",
                "not_isSetPres_offImagePres",
                "wpathUnivalence_comp",
                "xorPres_wpath_two_elements",
                "bundledOfEq_injective",
                "bundledOfEq_surjective_self_iff_isSetPres",
                "not_hostEqUnivalentAt_xorPres",
                "hostEqUnivalenceOnClass_iff_rigid_discrete",
            ],
            host_soundness_deps: &["propext", "Quot.sound"],
            rust_replay: "code/rust/src/checks/checks_g07/tests/test_witnessed_identity_stage3.rs",
        }),
    },
    RetirementReceipt {
        term: "family_arrow_relations_terms",
        fate: RetiredFate::DischargedBy {
            derivation: "DER-14401",
        },
        evidence: Some(RetirementEvidence {
            commit: "c698e4be7b5227afaecfa07ea328c635990bcb15",
            lean_file: "lean4/WitnessedDifference/RelatedFamily2Groupoid.lean",
            lean_theorems: &[
                "congruence_whiskerL",
                "congruence_whiskerR",
                "congruence_hcomp",
                "relatedWalk_interchange",
                "respectsEquations_iff_wpath2",
                "congruence_walkIso_eq",
                "relation_descent_iff_wpath2",
                "relatedClosure_hom_loop_actions_iff",
                "relatedClosure_closed_walk_actions_iff",
                "not_respectsEquations_xorCollapseEq",
                "xorCollapseEq_no_wpath2_and_no_descent",
                "xorDoubleFlip_relatedClosure_no_section",
            ],
            host_soundness_deps: &["propext", "Quot.sound"],
            rust_replay: "code/rust/src/checks/checks_g07/tests/test_higher_categories_stage4.rs",
        }),
    },
    RetirementReceipt {
        term: "heterogeneous_family_closure_terms",
        fate: RetiredFate::DischargedBy {
            derivation: "DER-14401",
        },
        evidence: Some(RetirementEvidence {
            commit: "c698e4be7b5227afaecfa07ea328c635990bcb15",
            lean_file: "lean4/WitnessedDifference/RelatedFamily2Groupoid.lean",
            lean_theorems: &[
                "walkWPath_mapPair",
                "walkWPath_single_fwd",
                "walkWPath_append_eq",
                "walkWPath_reverse_eq",
                "freeClosure_natural_and_loops",
                "relatedClosure_iso_mk_mapPair",
                "relatedClosure_walk_to_base",
                "relatedClosure_closed_walk_actions_iff",
            ],
            host_soundness_deps: &["Quot.sound"],
            rust_replay: "code/rust/src/checks/checks_g07/tests/test_higher_categories_stage4.rs",
        }),
    },
    RetirementReceipt {
        term: "obstruction_witness_under_closure_terms",
        fate: RetiredFate::DischargedBy {
            derivation: "DER-14502",
        },
        evidence: Some(RetirementEvidence {
            commit: "4373e2294e74ce36561c74ca125310b7e9c09eda",
            lean_file: "lean4/WitnessedDifference/LocalGlobalObstructionSchema.lean",
            lean_theorems: &[
                "loopFixed_iff_freeClosure",
                "loopFixed_iff_relatedClosure",
                "localLoopPairs_iff_closures",
                "owe33_closure_obstruction_iff",
            ],
            host_soundness_deps: &["Quot.sound"],
            rust_replay: "code/rust/src/checks/checks_g07/tests/test_cohomology_stage5.rs",
        }),
    },
    RetirementReceipt {
        term: "holonomy_root_choice_terms",
        fate: RetiredFate::Priced {
            principle: "WLEM",
            derivation: "DER-14502",
        },
        evidence: Some(RetirementEvidence {
            commit: "4373e2294e74ce36561c74ca125310b7e9c09eda",
            lean_file: "lean4/WitnessedDifference/LocalGlobalObstructionSchema.lean",
            lean_theorems: &[
                "routed_gluing_constructive",
                "signPropFamily_localLoopPairs",
                "signPropFamily_loopObstruction_empty",
                "unrestrictedGluing_on_signFamilies_iff_wlem",
                "owe28_unrestrictedGluing_implies_wlem",
                "fork5_heyting_wlem_separation",
            ],
            host_soundness_deps: &["propext", "Quot.sound"],
            rust_replay: "code/rust/src/checks/checks_g07/tests/test_cohomology_stage5.rs",
        }),
    },
    RetirementReceipt {
        term: "inner_separability_terms",
        fate: RetiredFate::Needed {
            derivation: "DER-14600",
        },
        evidence: Some(RetirementEvidence {
            commit: "ee629dd86329f8509f73abf2245b78f242510bb6",
            lean_file: "lean4/WitnessedDifference/InnerSeparabilityCountermodel.lean",
            lean_theorems: &[
                "four_mul_qCoupled_sq_sum",
                "qCoupled_eq_zero_iff",
                "qCoupled_inner_mix",
                "qCoupled_outer_keeps",
                "qCoupled_coprimeCount",
                "not_split_qCoupled",
                "owe10304_coupled_countermodel",
                "countOnce_incompatible_with_mixLaw",
                "unconstrainedCountCoupled_keeps_mixLaw_not_split",
                "slotDisjointAdd_iff_zero_and_split",
            ],
            host_soundness_deps: &["propext", "Quot.sound"],
            rust_replay: "code/rust/src/checks/checks_g07/tests/test_quantum_stage6.rs",
        }),
    },
    RetirementReceipt {
        term: "capacity_conservation_terms",
        fate: RetiredFate::Needed {
            derivation: "DER-14600",
        },
        evidence: Some(RetirementEvidence {
            commit: "ee629dd86329f8509f73abf2245b78f242510bb6",
            lean_file: "lean4/WitnessedDifference/InnerSeparabilityCountermodel.lean",
            lean_theorems: &[
                "not_l1Pair_capacityConservation",
            ],
            host_soundness_deps: &["propext", "Quot.sound"],
            rust_replay: "code/rust/src/checks/checks_g07/tests/test_quantum_stage6.rs",
        }),
    },
    RetirementReceipt {
        term: "reciprocity_terms",
        fate: RetiredFate::Needed {
            derivation: "DER-14600",
        },
        evidence: Some(RetirementEvidence {
            commit: "ee629dd86329f8509f73abf2245b78f242510bb6",
            lean_file: "lean4/WitnessedDifference/InnerSeparabilityCountermodel.lean",
            lean_theorems: &[
                "l1Pair_probeIndep_forward",
                "not_l1Pair_probeIndep_reverse",
                "not_l1Pair_reciprocity",
            ],
            host_soundness_deps: &["propext", "Quot.sound"],
            rust_replay: "code/rust/src/checks/checks_g07/tests/test_quantum_stage6.rs",
        }),
    },
    RetirementReceipt {
        term: "coprime_counting_terms",
        fate: RetiredFate::Needed {
            derivation: "DER-14601",
        },
        evidence: Some(RetirementEvidence {
            commit: "ee629dd86329f8509f73abf2245b78f242510bb6",
            lean_file: "lean4/WitnessedDifference/BornReadoutCharacterization.lean",
            lean_theorems: &[
                "born_slot_characterization_iff",
                "born_readout_characterization_iff",
                "coprime_counting_pillar_needed",
            ],
            host_soundness_deps: &["propext", "Quot.sound"],
            rust_replay: "code/rust/src/checks/checks_g07/tests/test_quantum_stage6.rs",
        }),
    },
    RetirementReceipt {
        term: "lorentzian_interval_terms",
        fate: RetiredFate::Needed {
            derivation: "DER-14700",
        },
        evidence: Some(RetirementEvidence {
            commit: "bdce5a2d5a4eed4684d0f76f9b4b07441a618eac",
            lean_file: "lean4/WitnessedDifference/ConeIntervalCalibration.lean",
            lean_theorems: &[
                "null_keeping_linear_iff",
                "quad11_calibrated_eq_squaredInterval",
                "dilate_two_cone_countermodel",
                "quarticConeReadout_same_future_cone",
                "quarticConeReadout_not_boost_invariant",
                "owe10600_interval_calibration_summary",
            ],
            host_soundness_deps: &["propext", "Quot.sound"],
            rust_replay: "code/rust/src/checks/checks_g07/tests/test_relativity_stage7.rs",
        }),
    },
    RetirementReceipt {
        term: "ruler_presentation_terms",
        fate: RetiredFate::Needed {
            derivation: "DER-14701",
        },
        evidence: Some(RetirementEvidence {
            commit: "bdce5a2d5a4eed4684d0f76f9b4b07441a618eac",
            lean_file: "lean4/WitnessedDifference/NonabelianCurvatureShadow.lean",
            lean_theorems: &[
                "abelianShadow_vanishes_on_commutator",
                "commutator_plaquette_h1_zero",
                "z5_commutator_nontrivial_invisible",
                "fold4_commutator_nontrivial_invisible",
                "independent_end_relabel_trivializes_z5Witness",
                "shared_end_relabel_cannot_trivialize_z5Witness",
            ],
            host_soundness_deps: &["propext", "Quot.sound"],
            rust_replay: "code/rust/src/checks/checks_g07/tests/test_relativity_stage7.rs",
        }),
    },
    RetirementReceipt {
        term: "declared_scalar_walk_terms",
        fate: RetiredFate::Needed {
            derivation: "DER-14702",
        },
        evidence: Some(RetirementEvidence {
            commit: "bdce5a2d5a4eed4684d0f76f9b4b07441a618eac",
            lean_file: "lean4/WitnessedDifference/ScalarWalkStepCohomology.lean",
            lean_theorems: &[
                "scalar_unitary_walk_single_branch",
                "detShiftGraph_compCount",
                "detShiftGraph_all_h1_zero",
                "spinorWalk_left_unitary",
                "spinorWalk_right_unitary",
                "spinorWalk_nontrivial_mixing",
                "spinorDiamond_nonzero_h1",
            ],
            host_soundness_deps: &["propext", "Quot.sound"],
            rust_replay: "code/rust/src/checks/checks_g07/tests/test_relativity_stage7.rs",
        }),
    },
    RetirementReceipt {
        term: "dyadic_integer_thread_selection_terms",
        fate: RetiredFate::Needed {
            derivation: "DER-14703",
        },
        evidence: Some(RetirementEvidence {
            commit: "bdce5a2d5a4eed4684d0f76f9b4b07441a618eac",
            lean_file: "lean4/WitnessedDifference/DyadicThreadTopologyPrices.lean",
            lean_theorems: &[
                "intThread_add",
                "intThread_injective",
                "not_isIntegerThread_thirdThread",
                "thirdThread_prefix_indistinguishable",
            ],
            host_soundness_deps: &["propext", "Quot.sound"],
            rust_replay: "code/rust/src/checks/checks_g07/tests/test_relativity_stage7.rs",
        }),
    },
    RetirementReceipt {
        term: "integer_thread_discrete_topology_terms",
        fate: RetiredFate::Needed {
            derivation: "DER-14703",
        },
        evidence: Some(RetirementEvidence {
            commit: "bdce5a2d5a4eed4684d0f76f9b4b07441a618eac",
            lean_file: "lean4/WitnessedDifference/DyadicThreadTopologyPrices.lean",
            lean_theorems: &[
                "discreteContinuous_all",
                "dyadicModChar_twoAdicContinuous",
                "twoAdicContinuous_mod3_trivial",
                "not_twoAdicContinuous_mod3Generator",
                "owe47_two_terms_prices_summary",
            ],
            host_soundness_deps: &["propext", "Quot.sound"],
            rust_replay: "code/rust/src/checks/checks_g07/tests/test_relativity_stage7.rs",
        }),
    },
    RetirementReceipt {
        term: "transcript_evaluator_converse_terms",
        fate: RetiredFate::DischargedBy {
            derivation: "DER-14801",
        },
        evidence: Some(RetirementEvidence {
            commit: "cd156452a36fd0c484176c8d90a60ff52749db12",
            lean_file: "lean4/WitnessedDifference/TranscriptEvaluatorConverse.lean",
            lean_theorems: &[
                "closureEval_eq_true_iff_eqvSame",
                "consistent_factors_cls",
                "consistent_cls_of_consistent",
                "fixes_implies_closureEval_acquires",
                "closureEval_acquires_iff_fixes",
                "fixes_iff_exists_sharp_eval",
                "fixesBool_iff_fixes",
                "chain_transcript_separates_sameT",
                "out_of_range_bridge_breaks_restricted_closure",
                "partialTranscript_censuses_n3_and_n4",
            ],
            host_soundness_deps: &["propext", "Quot.sound"],
            rust_replay: "code/rust/src/checks/checks_g07/tests/test_reasoning_gates_stage8.rs",
        }),
    },
    RetirementReceipt {
        term: "unary_check_converse_terms",
        fate: RetiredFate::DischargedBy {
            derivation: "DER-14802",
        },
        evidence: Some(RetirementEvidence {
            commit: "cd156452a36fd0c484176c8d90a60ff52749db12",
            lean_file: "lean4/WitnessedDifference/UnaryCheckConverse.lean",
            lean_theorems: &[
                "wfCtx_allUnary_slots_eq_singleton_none",
                "separable_implies_unarySeparatedBool_of_allUnary",
                "unarySeparatedBool_iff_separable",
                "unarySeparatedBool_false_iff_collapsed",
                "not_unarySeparatedBool_iff_collapsed",
                "honoursLabelBool_iff_honour",
                "orderedHasDemandBool_iff_hasDemand",
                "hasDemandBool_iff_hasDemand_of_symmetric",
                "firstDemandIndexOpt_eq_some_iff_isFirstDemandIndex",
                "arity_two_breaks_converse",
                "unary_vs_binary_regime_censuses",
                "binary_form_data3_census_512",
            ],
            host_soundness_deps: &["propext", "Quot.sound"],
            rust_replay: "code/rust/src/checks/checks_g07/tests/test_reasoning_gates_stage8.rs",
        }),
    },
    RetirementReceipt {
        term: "at_most_n_probe_count_terms",
        fate: RetiredFate::DischargedBy {
            derivation: "DER-14850",
        },
        evidence: Some(RetirementEvidence {
            commit: "417e28855eaa9bfd224a78b6dc44669ab785174a",
            lean_file: "lean4/WitnessedDifference/AtMostNProbeCount.lean",
            lean_theorems: &[
                "atMostNBound_eq_promisedCount",
                "atMostClasses_iff_information_le",
                "at_most_n_upper_bound",
                "exactly_n_upper_bound",
                "two_colorings_of_few_links",
                "at_most_n_lower_bound",
                "exactly_n_lower_bound_lt",
                "at_most_n_cost_exact",
                "exactly_n_cost_exact",
                "closureEval_insufficient_at_n3_N2",
                "capped_proto_18_cell_census",
            ],
            host_soundness_deps: &["propext", "Quot.sound"],
            rust_replay: "code/rust/src/checks/checks_g07/tests/test_learning_swarm_stage9.rs",
        }),
    },
    RetirementReceipt {
        term: "demand_decidability_terms",
        fate: RetiredFate::DischargedBy {
            derivation: "DER-14851",
        },
        evidence: Some(RetirementEvidence {
            commit: "417e28855eaa9bfd224a78b6dc44669ab785174a",
            lean_file: "lean4/WitnessedDifference/RungDemandAndClassCount.lean",
            lean_theorems: &[
                "mem_allWfContexts_iff",
                "separableGeneralBool_iff_separable",
                "collapsedGeneralBool_iff_collapsed",
                "honourGeneralBool_iff_honour",
                "demandAtPairGeneralBool_iff_demand",
                "hasDemandGeneralBool_iff_hasDemand",
                "firstDemandIndexGeneralOpt_eq_some_iff_isFirstDemandIndex",
                "binary_form_separates_general_from_unary_demand",
                "mixed_arity_and_binary_data3_censuses",
            ],
            host_soundness_deps: &["propext", "Quot.sound"],
            rust_replay: "code/rust/src/checks/checks_g07/tests/test_learning_swarm_stage9.rs",
        }),
    },
    RetirementReceipt {
        term: "class_count_representative_length_terms",
        fate: RetiredFate::DischargedBy {
            derivation: "DER-14851",
        },
        evidence: Some(RetirementEvidence {
            commit: "417e28855eaa9bfd224a78b6dc44669ab785174a",
            lean_file: "lean4/WitnessedDifference/RungDemandAndClassCount.lean",
            lean_theorems: &[
                "collapsed_equivalence",
                "reps_iff_noDupCompleteReps",
                "mapToRep_inj",
                "reps_length_le",
                "class_rep_list_length_eq",
                "nodup_complete_reps_length_eq",
                "reps_canonReps",
                "reps_length_eq_classCount",
                "classCount_iso",
                "holdsTwo_iff_two_le_classCount",
                "rep_list_length_invariance_fixture",
            ],
            host_soundness_deps: &["propext", "Quot.sound"],
            rust_replay: "code/rust/src/checks/checks_g07/tests/test_learning_swarm_stage9.rs",
        }),
    },
];

/// Rendered fate of one catalog term row.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Fate {
    Open,
    Priced {
        principle: String,
        derivation: String,
    },
    MergedInto {
        target_term: String,
    },
    DischargedBy {
        derivation: String,
    },
    Needed {
        derivation: String,
    },
}

impl Fate {
    pub fn is_open(&self) -> bool {
        matches!(self, Fate::Open)
    }

    pub fn render(&self) -> String {
        match self {
            Fate::Open => "OPEN".to_string(),
            Fate::Priced { principle, derivation } => format!("PRICED ({principle} / {derivation})"),
            Fate::MergedInto { target_term } => format!("MERGED_INTO {target_term}"),
            Fate::DischargedBy { derivation } => format!("DISCHARGED_BY {derivation}"),
            Fate::Needed { derivation } => format!("NEEDED {derivation}"),
        }
    }
}

/// One row of `dag/terms_ledger.md` corresponding to a key of `terms_catalog`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TermRow {
    pub term: String,
    pub supplier: String,
    pub status: String,
    pub nodes_holding: usize,
    pub main_line_rungs: Vec<String>,
    pub bands: Vec<String>,
    pub fate: Fate,
}

/// Aggregate baseline and progress totals rendered at the top of `dag/terms_ledger.md`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LedgerSummary {
    pub main_line_nodes: usize,
    pub main_line_distinct_terms: usize,
    pub main_line_open_terms: usize,
    pub main_line_retired_terms: usize,
    pub per_rung_distinct_terms: BTreeMap<String, usize>,
    pub per_rung_open_terms: BTreeMap<String, usize>,
    pub catalog_terms: usize,
    pub catalog_open_terms: usize,
    pub catalog_retired_terms: usize,
    pub total_holdings: usize,
    pub s0_lean_core_host_holders: usize,
    pub recovered_claim_intake_holders: usize,
    pub open_obligations: usize,
    pub ready_obligations: usize,
}

/// Full computed terms ledger.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ledger {
    pub summary: LedgerSummary,
    pub rows: Vec<TermRow>,
}

/// Checked sum of `nodes_holding` across a slice of [`TermRow`] entries.
pub fn checked_total_holdings(rows: &[TermRow]) -> Result<usize, Refused> {
    let mut total: usize = 0;
    for row in rows {
        total = checked_add_usize(
            total,
            row.nodes_holding,
            format!("total_holdings at term `{}`", row.term),
        )?;
    }
    Ok(total)
}

fn is_main_line_rung(group: &str) -> bool {
    MAIN_LINE_RUNGS.contains(&group)
}

fn sort_rungs(rungs: &BTreeSet<String>) -> Vec<String> {
    let mut out = Vec::new();
    for rung in MAIN_LINE_RUNGS {
        if rungs.contains(rung) {
            out.push(rung.to_string());
        }
    }
    out
}

fn sort_bands(bands: &BTreeSet<String>) -> Vec<String> {
    let mut out: Vec<String> = bands.iter().cloned().collect();
    out.sort_by(|a, b| {
        let pos_a = BAND_ORDER.iter().position(|k| *k == a.as_str());
        let pos_b = BAND_ORDER.iter().position(|k| *k == b.as_str());
        match (pos_a, pos_b) {
            (Some(ia), Some(ib)) => ia.cmp(&ib),
            (Some(_), None) => std::cmp::Ordering::Less,
            (None, Some(_)) => std::cmp::Ordering::Greater,
            (None, None) => a.cmp(b),
        }
    });
    out
}

fn validate_derived_target(
    term: &str,
    derivation: &str,
    bucket_by_node: &BTreeMap<&str, &str>,
) -> Result<(), Refused> {
    if !derivation.starts_with("DER-") {
        return Err(Refused::InvalidRetirement {
            term: term.to_string(),
            reason: format!("derivation `{derivation}` must have `DER-` prefix"),
        });
    }
    match bucket_by_node.get(derivation).copied() {
        Some("DERIVED") => Ok(()),
        Some(other) => Err(Refused::InvalidRetirement {
            term: term.to_string(),
            reason: format!("derivation `{derivation}` has bucket `{other}`, expected `DERIVED`"),
        }),
        None => Err(Refused::InvalidRetirement {
            term: term.to_string(),
            reason: format!("derivation `{derivation}` is not present in DAG nodes"),
        }),
    }
}

fn validate_evidence(term: &str, ev: &RetirementEvidence) -> Result<(), Refused> {
    let commit = ev.commit;
    if commit.len() < 7
        || commit.len() > 40
        || !commit
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
    {
        return Err(Refused::InvalidRetirement {
            term: term.to_string(),
            reason: format!("commit `{commit}` must be 7..=40 lowercase hex characters"),
        });
    }
    if ev.lean_file.is_empty() || !ev.lean_file.ends_with(".lean") {
        return Err(Refused::InvalidRetirement {
            term: term.to_string(),
            reason: format!("lean_file `{}` must be a non-empty .lean path", ev.lean_file),
        });
    }
    if ev.lean_theorems.is_empty() || ev.lean_theorems.iter().any(|t| t.trim().is_empty()) {
        return Err(Refused::InvalidRetirement {
            term: term.to_string(),
            reason: "lean_theorems must be non-empty".to_string(),
        });
    }
    for &dep in ev.host_soundness_deps {
        if dep != "propext" && dep != "Quot.sound" {
            return Err(Refused::InvalidRetirement {
                term: term.to_string(),
                reason: format!("disallowed soundness dependency `{dep}`"),
            });
        }
    }
    if ev.rust_replay.is_empty() || !ev.rust_replay.ends_with(".rs") {
        return Err(Refused::InvalidRetirement {
            term: term.to_string(),
            reason: format!(
                "rust_replay `{}` must be a non-empty .rs path",
                ev.rust_replay
            ),
        });
    }
    Ok(())
}

fn validate_retirements<'a>(
    retirements: &'a [RetirementReceipt],
    catalog_suppliers: &BTreeMap<&str, &str>,
    bucket_by_node: &BTreeMap<&str, &str>,
    require_evidence: bool,
) -> Result<BTreeMap<&'a str, Fate>, Refused> {
    let mut out: BTreeMap<&'a str, Fate> = BTreeMap::new();
    for receipt in retirements {
        let term = receipt.term;
        if !catalog_suppliers.contains_key(term) {
            return Err(Refused::InvalidRetirement {
                term: term.to_string(),
                reason: "term is not in terms_catalog".to_string(),
            });
        }
        if out.contains_key(term) {
            return Err(Refused::DuplicateRetirement {
                term: term.to_string(),
            });
        }
        match &receipt.evidence {
            Some(ev) => validate_evidence(term, ev)?,
            None if require_evidence => {
                return Err(Refused::InvalidRetirement {
                    term: term.to_string(),
                    reason: "canonical RETIRED_TERMS entry must include RetirementEvidence"
                        .to_string(),
                });
            }
            None => {}
        }
        let fate = match receipt.fate {
            RetiredFate::Priced { principle, derivation } => {
                let clean_principle = principle.trim();
                if clean_principle.is_empty() {
                    return Err(Refused::InvalidRetirement {
                        term: term.to_string(),
                        reason: "pricing principle must not be empty".to_string(),
                    });
                }
                validate_derived_target(term, derivation, bucket_by_node)?;
                Fate::Priced {
                    principle: clean_principle.to_string(),
                    derivation: derivation.to_string(),
                }
            }
            RetiredFate::MergedInto { target_term } => {
                if target_term == term {
                    return Err(Refused::InvalidRetirement {
                        term: term.to_string(),
                        reason: "cannot merge a term into itself".to_string(),
                    });
                }
                if !catalog_suppliers.contains_key(target_term) {
                    return Err(Refused::InvalidRetirement {
                        term: term.to_string(),
                        reason: format!("target term `{target_term}` is not in terms_catalog"),
                    });
                }
                Fate::MergedInto {
                    target_term: target_term.to_string(),
                }
            }
            RetiredFate::DischargedBy { derivation } => {
                validate_derived_target(term, derivation, bucket_by_node)?;
                Fate::DischargedBy {
                    derivation: derivation.to_string(),
                }
            }
            RetiredFate::Needed { derivation } => {
                validate_derived_target(term, derivation, bucket_by_node)?;
                Fate::Needed {
                    derivation: derivation.to_string(),
                }
            }
        };
        out.insert(term, fate);
    }
    for &start in out.keys() {
        let mut seen: BTreeSet<&str> = BTreeSet::new();
        let mut cur = start;
        while let Some(Fate::MergedInto { target_term }) = out.get(cur) {
            if !seen.insert(cur) {
                return Err(Refused::InvalidRetirement {
                    term: start.to_string(),
                    reason: "merge target forms a cycle".to_string(),
                });
            }
            cur = target_term.as_str();
        }
    }
    Ok(out)
}

/// Build the terms ledger using the canonical [`RETIRED_TERMS`] slice.
pub fn build_ledger(dag: &J, spine: &J) -> Result<Ledger, Refused> {
    build_ledger_inner(dag, spine, RETIRED_TERMS, true)
}

/// Build the terms ledger against an explicit slice of retirement receipts.
pub fn build_ledger_with_retirements(
    dag: &J,
    spine: &J,
    retirements: &[RetirementReceipt],
) -> Result<Ledger, Refused> {
    build_ledger_inner(dag, spine, retirements, false)
}

fn build_ledger_inner(
    dag: &J,
    spine: &J,
    retirements: &[RetirementReceipt],
    require_evidence: bool,
) -> Result<Ledger, Refused> {
    let catalog_entries = dag
        .get("terms_catalog")
        .and_then(J::as_obj)
        .ok_or_else(|| Refused::InvalidDag("missing or non-object terms_catalog".to_string()))?;
    let nodes = dag
        .get("nodes")
        .and_then(J::as_arr)
        .ok_or_else(|| Refused::InvalidDag("missing or non-array nodes".to_string()))?;

    if spine.as_obj().is_none() {
        return Err(Refused::InvalidSpine(
            "spine root must be a JSON object".to_string(),
        ));
    }
    let mut placement_by_node: BTreeMap<&str, &str> = BTreeMap::new();
    if let Some(assignments_val) = spine.get("assignments") {
        let assignments = assignments_val.as_obj().ok_or_else(|| {
            Refused::InvalidSpine("spine assignments must be a JSON object".to_string())
        })?;
        for (node_id, group_val) in assignments {
            let group = group_val.as_str().ok_or_else(|| {
                Refused::InvalidSpine(format!(
                    "spine assignment for `{node_id}` must be a string"
                ))
            })?;
            placement_by_node.insert(node_id.as_str(), group);
        }
    }

    let mut catalog_suppliers: BTreeMap<&str, &str> = BTreeMap::new();
    for (term_key, supplier_val) in catalog_entries {
        let supplier = supplier_val.as_str().ok_or_else(|| {
            Refused::InvalidDag(format!(
                "terms_catalog value for `{term_key}` must be a string"
            ))
        })?;
        if term_key.is_empty() || supplier.is_empty() {
            return Err(Refused::InvalidDag(
                "terms_catalog keys and supplier IDs must be non-empty".to_string(),
            ));
        }
        catalog_suppliers.insert(term_key.as_str(), supplier);
    }

    let mut status_by_node: BTreeMap<&str, &str> = BTreeMap::new();
    let mut bucket_by_node: BTreeMap<&str, &str> = BTreeMap::new();
    let mut holder_counts: BTreeMap<&str, usize> = BTreeMap::new();
    let mut rungs_by_term: BTreeMap<&str, BTreeSet<String>> = BTreeMap::new();
    let mut bands_by_term: BTreeMap<&str, BTreeSet<String>> = BTreeMap::new();
    let mut per_rung_sets: BTreeMap<String, BTreeSet<&str>> = BTreeMap::new();
    for rung in MAIN_LINE_RUNGS {
        per_rung_sets.insert(rung.to_string(), BTreeSet::new());
    }
    for &term_key in catalog_suppliers.keys() {
        holder_counts.insert(term_key, 0);
        rungs_by_term.insert(term_key, BTreeSet::new());
        bands_by_term.insert(term_key, BTreeSet::new());
    }

    let mut main_line_nodes: usize = 0;
    for node in nodes {
        let id = node
            .get("id")
            .and_then(J::as_str)
            .filter(|s| !s.is_empty())
            .ok_or_else(|| Refused::InvalidDag("node missing non-empty string id".to_string()))?;
        if status_by_node.contains_key(id) {
            return Err(Refused::InvalidDag(format!("duplicate node id `{id}`")));
        }
        let status = node
            .get("status_detail")
            .and_then(J::as_str)
            .filter(|s| !s.is_empty())
            .ok_or_else(|| {
                Refused::InvalidDag(format!("node `{id}` missing non-empty status_detail"))
            })?;
        let bucket = node
            .get("bucket")
            .and_then(J::as_str)
            .filter(|s| !s.is_empty())
            .ok_or_else(|| {
                Refused::InvalidDag(format!("node `{id}` missing non-empty bucket"))
            })?;
        status_by_node.insert(id, status);
        bucket_by_node.insert(id, bucket);

        let group = placement_by_node.get(id).copied().unwrap_or("NONE");
        let on_main_line = is_main_line_rung(group);
        if on_main_line {
            main_line_nodes = checked_add_usize(main_line_nodes, 1, "main_line_nodes")?;
        }

        let holds_arr = node.get("holds_on").and_then(J::as_arr).ok_or_else(|| {
            Refused::InvalidDag(format!("node `{id}` missing holds_on array"))
        })?;
        let mut distinct_node_terms: BTreeSet<&str> = BTreeSet::new();
        for item in holds_arr {
            let term = item.as_str().ok_or_else(|| {
                Refused::InvalidDag(format!("node `{id}` has non-string item in holds_on"))
            })?;
            let Some((&canon_term, _)) = catalog_suppliers.get_key_value(term) else {
                return Err(Refused::UnknownTermHeld {
                    node: id.to_string(),
                    term: term.to_string(),
                });
            };
            distinct_node_terms.insert(canon_term);
        }

        for term in distinct_node_terms {
            if let Some(count_slot) = holder_counts.get_mut(term) {
                *count_slot = checked_add_usize(
                    *count_slot,
                    1,
                    format!("nodes_holding for `{term}`"),
                )?;
            }
            if on_main_line {
                if let Some(rset) = rungs_by_term.get_mut(term) {
                    rset.insert(group.to_string());
                }
                if let Some(rung_terms) = per_rung_sets.get_mut(group) {
                    rung_terms.insert(term);
                }
            } else if let Some(bset) = bands_by_term.get_mut(term) {
                bset.insert(group.to_string());
            }
        }
    }

    let fate_by_term = validate_retirements(
        retirements,
        &catalog_suppliers,
        &bucket_by_node,
        require_evidence,
    )?;

    let mut rows: Vec<TermRow> = Vec::new();
    let mut main_line_distinct_terms: usize = 0;
    let mut main_line_open_terms: usize = 0;
    let mut catalog_open_terms: usize = 0;

    for (&term, &supplier) in &catalog_suppliers {
        let Some(&status) = status_by_node.get(supplier) else {
            return Err(Refused::UnknownSupplier {
                term: term.to_string(),
                supplier: supplier.to_string(),
            });
        };
        let nodes_holding = holder_counts.get(term).copied().unwrap_or(0);
        let main_line_rungs = rungs_by_term
            .get(term)
            .map(sort_rungs)
            .unwrap_or_default();
        let bands = bands_by_term
            .get(term)
            .map(sort_bands)
            .unwrap_or_default();
        let fate = fate_by_term.get(term).cloned().unwrap_or(Fate::Open);

        if fate.is_open() {
            catalog_open_terms = checked_add_usize(catalog_open_terms, 1, "catalog_open_terms")?;
        }
        if !main_line_rungs.is_empty() {
            main_line_distinct_terms =
                checked_add_usize(main_line_distinct_terms, 1, "main_line_distinct_terms")?;
            if fate.is_open() {
                main_line_open_terms =
                    checked_add_usize(main_line_open_terms, 1, "main_line_open_terms")?;
            }
        }

        rows.push(TermRow {
            term: term.to_string(),
            supplier: supplier.to_string(),
            status: status.to_string(),
            nodes_holding,
            main_line_rungs,
            bands,
            fate,
        });
    }

    let catalog_terms = rows.len();
    let catalog_retired_terms =
        checked_sub_usize(catalog_terms, catalog_open_terms, "catalog_retired_terms")?;
    let main_line_retired_terms = checked_sub_usize(
        main_line_distinct_terms,
        main_line_open_terms,
        "main_line_retired_terms",
    )?;
    let total_holdings = checked_total_holdings(&rows)?;

    let mut per_rung_distinct_terms: BTreeMap<String, usize> = BTreeMap::new();
    let mut per_rung_open_terms: BTreeMap<String, usize> = BTreeMap::new();
    for rung in MAIN_LINE_RUNGS {
        let count = per_rung_sets.get(rung).map_or(0, BTreeSet::len);
        per_rung_distinct_terms.insert(rung.to_string(), count);
        let mut open_on_rung: usize = 0;
        if let Some(rset) = per_rung_sets.get(rung) {
            for &t in rset {
                let is_open = fate_by_term.get(t).map_or(true, Fate::is_open);
                if is_open {
                    open_on_rung = checked_add_usize(
                        open_on_rung,
                        1,
                        format!("per_rung_open_terms for `{rung}`"),
                    )?;
                }
            }
        }
        per_rung_open_terms.insert(rung.to_string(), open_on_rung);
    }

    let s0_lean_core_host_holders = holder_counts.get("S0_lean_core_host").copied().unwrap_or(0);
    let recovered_claim_intake_holders = holder_counts
        .get("recovered_claim_intake_2026_11_16")
        .copied()
        .unwrap_or(0);

    let frontier_data = frontier(dag, spine).map_err(Refused::InvalidDag)?;
    let open_obligations = frontier_data.open_total;
    let mut ready_obligations: usize = 0;
    for group_rows in frontier_data.ready.values() {
        ready_obligations = checked_add_usize(
            ready_obligations,
            group_rows.len(),
            "ready_obligations",
        )?;
    }

    Ok(Ledger {
        summary: LedgerSummary {
            main_line_nodes,
            main_line_distinct_terms,
            main_line_open_terms,
            main_line_retired_terms,
            per_rung_distinct_terms,
            per_rung_open_terms,
            catalog_terms,
            catalog_open_terms,
            catalog_retired_terms,
            total_holdings,
            s0_lean_core_host_holders,
            recovered_claim_intake_holders,
            open_obligations,
            ready_obligations,
        },
        rows,
    })
}

fn format_list_or_dash(items: &[String]) -> String {
    if items.is_empty() {
        "-".to_string()
    } else {
        items.join(", ")
    }
}

/// Render a [`Ledger`] to deterministic LF-terminated Markdown for `dag/terms_ledger.md`.
pub fn render(ledger: &Ledger) -> String {
    let s = &ledger.summary;
    let rung_parts: Vec<String> = MAIN_LINE_RUNGS
        .iter()
        .map(|r| {
            let n = s.per_rung_distinct_terms.get(*r).copied().unwrap_or(0);
            format!("`{r}`: {n}")
        })
        .collect();
    let rung_open_parts: Vec<String> = MAIN_LINE_RUNGS
        .iter()
        .map(|r| {
            let n = s.per_rung_open_terms.get(*r).copied().unwrap_or(0);
            format!("`{r}`: {n}")
        })
        .collect();

    let mut out = String::new();
    out.push_str("# Terms ledger\n\n");
    out.push_str("Generated from `dag/derivation_dag.json` and `dag/codex_spine.json` by\n");
    out.push_str("`cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g03 --bin terms_ledger`.\n");
    out.push_str("Do not edit by hand; `terms_ledger --check` refuses a stale copy.\n\n");
    out.push_str("Each row records one key of `terms_catalog`, the node that `supplies_terms` for it,\n");
    out.push_str("the supplier `status_detail`, how many nodes list the key in `holds_on`, which main-line\n");
    out.push_str("spine rungs (`R1`..`R7`) and non-main-line bands hold on it, and its retirement receipt fate.\n\n");
    out.push_str("A supplier can have a checked price or a discharged obligation while its term still has\n");
    out.push_str("an `OPEN` retirement fate. Retiring a term requires its own retirement receipt.\n\n");
    out.push_str("## Summary\n\n");
    out.push_str(&format!("- Main-line `R1..R7` nodes: {}\n", s.main_line_nodes));
    out.push_str(&format!(
        "- Distinct terms on main line `R1..R7`: {}\n",
        s.main_line_distinct_terms
    ));
    out.push_str(&format!("- Main-line `OPEN` terms: {}\n", s.main_line_open_terms));
    out.push_str(&format!(
        "- Main-line retired terms: {}\n",
        s.main_line_retired_terms
    ));
    out.push_str(&format!(
        "- Per-rung distinct terms: {}\n",
        rung_parts.join(", ")
    ));
    out.push_str(&format!(
        "- Per-rung `OPEN` terms: {}\n",
        rung_open_parts.join(", ")
    ));
    out.push_str(&format!(
        "- Catalog terms: {} (`OPEN`: {}, retired: {})\n",
        s.catalog_terms, s.catalog_open_terms, s.catalog_retired_terms
    ));
    out.push_str(&format!(
        "- `S0_lean_core_host` holders: {}\n",
        s.s0_lean_core_host_holders
    ));
    out.push_str(&format!(
        "- `recovered_claim_intake_2026_11_16` holders: {}\n",
        s.recovered_claim_intake_holders
    ));
    out.push_str(&format!(
        "- Open obligations (`next_owed`): {} open, {} ready\n\n",
        s.open_obligations, s.ready_obligations
    ));
    out.push_str("## Catalog\n\n");
    out.push_str("| Term | Supplier | Status | Nodes Holding | Main-Line Rungs | Bands | Fate |\n");
    out.push_str("|---|---|---|---:|---|---|---|\n");
    for row in &ledger.rows {
        out.push_str(&format!(
            "| {} | {} | {} | {} | {} | {} | {} |\n",
            row.term,
            row.supplier,
            row.status,
            row.nodes_holding,
            format_list_or_dash(&row.main_line_rungs),
            format_list_or_dash(&row.bands),
            row.fate.render()
        ));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_dag_and_spine() -> (J, J) {
        let links_key = concat!("ed", "ges");
        let dag = J::obj(vec![
            (
                "nodes",
                J::Arr(vec![
                    J::obj(vec![
                        ("id", J::s("OWE-01")),
                        ("bucket", J::s("OWED")),
                        ("status_detail", J::s("SUPPLIED_HOST_TERMS")),
                        ("title", J::s("host")),
                        ("holds_on", J::strs(&["alpha_term"])),
                    ]),
                    J::obj(vec![
                        ("id", J::s("OWE-02")),
                        ("bucket", J::s("OWED")),
                        ("status_detail", J::s("OPEN_PROOF_OBLIGATION")),
                        ("title", J::s("open item")),
                        ("holds_on", J::strs(&["alpha_term", "beta_term"])),
                    ]),
                    J::obj(vec![
                        ("id", J::s("DER-10")),
                        ("bucket", J::s("DERIVED")),
                        ("status_detail", J::s("LEAN4_VERIFIED")),
                        ("title", J::s("derived step")),
                        ("holds_on", J::strs(&["alpha_term"])),
                    ]),
                ]),
            ),
            (
                links_key,
                J::Arr(vec![J::obj(vec![
                    ("from", J::s("DER-10")),
                    ("to", J::s("OWE-02")),
                    ("kind", J::s("motivates_bridge")),
                ])]),
            ),
            (
                "terms_catalog",
                J::obj(vec![
                    ("beta_term", J::s("OWE-02")),
                    ("alpha_term", J::s("OWE-01")),
                ]),
            ),
        ]);
        let spine = J::obj(vec![(
            "assignments",
            J::obj(vec![
                ("OWE-01", J::s("R1")),
                ("DER-10", J::s("R3")),
                ("OWE-02", J::s("B-GEO")),
            ]),
        )]);
        (dag, spine)
    }

    #[test]
    fn checked_arithmetic_returns_typed_overflow_refusal() {
        let add_err = checked_add_usize(usize::MAX, 1, "unit_add");
        assert_eq!(
            add_err,
            Err(Refused::Overflow {
                operation: "checked_add",
                context: "unit_add".to_string(),
            })
        );

        let sub_err = checked_sub_usize(0, 1, "unit_sub");
        assert_eq!(
            sub_err,
            Err(Refused::Overflow {
                operation: "checked_sub",
                context: "unit_sub".to_string(),
            })
        );

        let mul_err = checked_mul_usize(usize::MAX, 2, "unit_mul");
        assert_eq!(
            mul_err,
            Err(Refused::Overflow {
                operation: "checked_mul",
                context: "unit_mul".to_string(),
            })
        );

        let rows = vec![
            TermRow {
                term: "alpha_term".to_string(),
                supplier: "OWE-01".to_string(),
                status: "SUPPLIED_HOST_TERMS".to_string(),
                nodes_holding: usize::MAX,
                main_line_rungs: vec!["R1".to_string()],
                bands: Vec::new(),
                fate: Fate::Open,
            },
            TermRow {
                term: "beta_term".to_string(),
                supplier: "OWE-02".to_string(),
                status: "OPEN_PROOF_OBLIGATION".to_string(),
                nodes_holding: 1,
                main_line_rungs: Vec::new(),
                bands: vec!["B-GEO".to_string()],
                fate: Fate::Open,
            },
        ];
        let total_err = checked_total_holdings(&rows);
        assert_eq!(
            total_err,
            Err(Refused::Overflow {
                operation: "checked_add",
                context: "total_holdings at term `beta_term`".to_string(),
            })
        );
    }

    #[test]
    fn synthetic_ledger_and_retirement_validation() -> Result<(), String> {
        let (dag, spine) = sample_dag_and_spine();
        let ledger =
            build_ledger_with_retirements(&dag, &spine, &[]).map_err(|e| e.to_string())?;
        assert_eq!(ledger.summary.main_line_nodes, 2);
        assert_eq!(ledger.summary.main_line_distinct_terms, 1);
        assert_eq!(ledger.summary.main_line_open_terms, 1);
        assert_eq!(ledger.summary.catalog_terms, 2);
        assert_eq!(ledger.summary.open_obligations, 1);
        assert_eq!(ledger.summary.ready_obligations, 1);
        assert_eq!(ledger.rows.len(), 2);
        assert_eq!(ledger.rows[0].term, "alpha_term");
        assert_eq!(ledger.rows[0].nodes_holding, 3);
        assert_eq!(ledger.rows[0].main_line_rungs, vec!["R1", "R3"]);
        assert_eq!(ledger.rows[0].bands, vec!["B-GEO"]);
        assert_eq!(ledger.rows[1].term, "beta_term");
        assert_eq!(ledger.rows[1].nodes_holding, 1);
        assert!(ledger.rows[1].main_line_rungs.is_empty());
        assert_eq!(ledger.rows[1].bands, vec!["B-GEO"]);

        let receipts = [
            RetirementReceipt {
                term: "alpha_term",
                fate: RetiredFate::Priced {
                    principle: "ExcludedMiddle",
                    derivation: "DER-10",
                },
                evidence: None,
            },
            RetirementReceipt {
                term: "beta_term",
                fate: RetiredFate::MergedInto {
                    target_term: "alpha_term",
                },
                evidence: None,
            },
        ];
        let retired =
            build_ledger_with_retirements(&dag, &spine, &receipts).map_err(|e| e.to_string())?;
        assert_eq!(retired.summary.main_line_open_terms, 0);
        assert_eq!(retired.summary.main_line_retired_terms, 1);
        assert_eq!(retired.summary.per_rung_open_terms.get("R1"), Some(&0));
        assert_eq!(
            retired.rows[0].fate.render(),
            "PRICED (ExcludedMiddle / DER-10)"
        );
        assert_eq!(retired.rows[1].fate.render(), "MERGED_INTO alpha_term");

        let bad_self_merge = [RetirementReceipt {
            term: "alpha_term",
            fate: RetiredFate::MergedInto {
                target_term: "alpha_term",
            },
            evidence: None,
        }];
        assert!(matches!(
            build_ledger_with_retirements(&dag, &spine, &bad_self_merge),
            Err(Refused::InvalidRetirement { .. })
        ));

        let bad_commit = [RetirementReceipt {
            term: "alpha_term",
            fate: RetiredFate::Needed {
                derivation: "DER-10",
            },
            evidence: Some(RetirementEvidence {
                commit: "NOT_HEX",
                lean_file: "lean4/Sample.lean",
                lean_theorems: &["thm"],
                host_soundness_deps: &["propext"],
                rust_replay: "code/rust/sample.rs",
            }),
        }];
        assert!(matches!(
            build_ledger_with_retirements(&dag, &spine, &bad_commit),
            Err(Refused::InvalidRetirement { .. })
        ));
        Ok(())
    }
}
