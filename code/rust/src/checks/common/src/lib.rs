//! Shared helpers for the repository checks that replaced the Python scripts.
//! Kept small on purpose: repository root, JSON reading, SHA-256 of files, and the DAG.

pub mod papers_port;
pub mod python_port;

use serde_json::Value;
use sha2::{Digest, Sha256};
use std::path::{Path, PathBuf};

/// The omega_codex repository root: three levels above `code/rust/src/checks/<crate>`,
/// or `OMEGA_CODEX_ROOT` when set.
pub fn repo_root() -> PathBuf {
    if let Ok(p) = std::env::var("OMEGA_CODEX_ROOT") {
        return PathBuf::from(p);
    }
    let here = Path::new(env!("CARGO_MANIFEST_DIR"));
    here.ancestors().nth(5).expect("repo root above code/rust/src/checks/<crate>").to_path_buf()
}

/// Locate registered Lean sources, including the source roots declared in lakefile.toml.
pub fn lean_module_source(module: &str) -> String {
    let suffix = format!("{}.lean", module.replace('.', "/"));
    let recovered_dir = match module {
        "PointedObstructionClassifier" | "PrimitiveAdmissibleRepair" | "PrimitiveLiftCandidate" |
        "PrimitiveLiftCertificate" | "PrimitiveObstructionPipeline" | "PrimitiveRepairBoundary" |
        "PrimitiveRepairCertificate" | "PrimitiveRepairWitness" | "PrimitiveSpineSummary" |
        "PrimitiveTerminalPacket" => Some("lean4/tfqm"),
        _ if module.starts_with("Imported.LegacyTopLevel.") => Some("lean4/tfqm"),
        "AnswerKeeping" | "BoundAxioms" | "BudgetedReleases" | "ConfirmedRuns" | "CycleWords" |
        "DualEndpoints" | "FaceProducts" | "HingeDeficits" | "IsolatedRoots" | "JointPayoffs" |
        "LoopProducts" | "MirrorPairs" | "NamedFrames" | "OrderedLog" | "OutwardBounds" |
        "OverlapChoices" | "PatchedViews" | "ReindexedFibres" | "RimCochains" | "SameBackground" |
        "ScaleSteps" | "ScopeFence" | "SignedCells" | "SignedTotals" | "SizeKeeping" |
        "StableProfiles" | "StepWeights" | "TablePolynomial" | "TableRoots" | "UnitRows" |
        "UseOnceTerms" | "WeightedUpdate" | "WitnessedTriples" =>
            Some("dag/derivations/integration/recovered_sources/external_sources/anomalon/lean4/research_programs/level_engine"),
        "AuthorityGap" =>
            Some("dag/derivations/integration/recovered_sources/external_sources/proposal_fidelity_protocol_pfp/papers/005_the_authority_gap/lean4"),
        "AuthorityResidual" | "ExceptionPipeline" | "QuotientBoundary" | "RoleFailure" =>
            Some("dag/derivations/integration/recovered_sources/external_sources/proposal_fidelity_protocol_pfp/papers/004_role_non_impersonation_and_authority_preservation/lean4"),
        "BoundedStabilization" =>
            Some("dag/derivations/integration/recovered_sources/external_sources/anomalon/lean4/research_programs/prompt_civilization"),
        "Braided" | "CoherenceTheorems" | "CompactlyGenerated" | "DendroidalSet" | "DoubleCategory" |
        "Enriched" | "ModelCategory" | "OperadicNerve" | "Ribbon" | "SimplicialSet" |
        "StableInfinityCategory" =>
            Some("dag/derivations/integration/recovered_sources/external_sources/anomalon/lean4/research_programs/higher_category_theory"),
        "Family" | "GrammarCeiling" | "GrammarDepthCeiling" | "Level17HodgeDecomposition" | "Level18ZeroFloatLaw" |
        "LiftPatchSemantics" | "OperationTreeFold" | "RuntimeLimits" | "Sweeper" | "TokenFrontier" |
        "TowerZeta" | "TriggerNotLicense" | "TypedPacketShadow" =>
            Some("dag/derivations/integration/recovered_sources/external_sources/anomalon/lean4"),
        "FiniteBoundary" =>
            Some("dag/derivations/integration/recovered_sources/papers_lean_recovery/029_the_anomalon_boundary/lean4"),
        "IdentityTypes" | "TotalUnimodularity" =>
            Some("dag/derivations/integration/recovered_sources/papers_lean_recovery/publication/author_review_2026_10_23/004/lean4"),
        "Kernel" | "Semantics" | "Syntax" =>
            Some("dag/derivations/integration/recovered_sources/external_sources/anomalon/lean4/simplex/autop"),
        "Level20AutopoieticCohomology" =>
            Some("dag/derivations/integration/recovered_sources/tfqm/legacy"),
        "Representation" =>
            Some("dag/derivations/integration/recovered_sources/papers_lean_recovery/003_representation_abundance_is_not_physical_authority/lean4"),
        "Topology50" =>
            Some("dag/derivations/integration/recovered_sources/external_sources/proposal_fidelity_protocol_pfp/papers/publication/author_review_2026_10_23/004/lean4"),
        "core_l025_30_diagonal_shortcut_refusal" =>
            Some("dag/derivations/integration/recovered_sources/archive/core"),
        "l1c_lp_duality" | "l1c_t04_complementary_slackness" =>
            Some("dag/derivations/integration/recovered_sources/l1_native_cohomology"),
        "legacy.PrimitiveDifference" =>
            Some("dag/derivations/integration/recovered_sources/tfqm"),
        "lp_cochains" =>
            Some("dag/derivations/integration/recovered_sources/papers_lean_recovery/003_l1_obstruction_framework/lean4"),
        _ if module.starts_with("AutoPFinite.") => Some("lean4/autop"),
        "AtpuC5Circuit" => Some("lean4/atpu"),
        "RationalForest" => Some("dag/derivations/06_wdp/lggr_cochain_recovery"),
        "MinimaxRecovery" => Some("dag/derivations/09_information/lggr_minimax_recovery"),
        "l1c_t03_weak_duality" | "l1c_general_certificate" | "l1c_t01_attainment" | "l1c_t02_quotient_norm" | "l1c_lp_cochains" | "l1c_lp_strict_uniqueness" =>
            Some("dag/derivations/integration/recovered_sources/l1_native_cohomology"),
        "FiniteAuthority" =>
            Some("dag/derivations/integration/recovered_sources/external_sources/proposal_fidelity_protocol_pfp/papers/028_finite_authority_and_non_terminal_computation/lean4"),
        "Regulate" =>
            Some("dag/derivations/integration/recovered_sources/papers_lean_recovery/018_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/lean4"),
        "DegreeSeparation" =>
            Some("dag/derivations/integration/recovered_sources/papers_lean_recovery/004_degree_wise_dsl/lean4"),
        "Proposal" =>
            Some("dag/derivations/integration/recovered_sources/papers_lean_recovery/026_operator_proposal_layer_for_finite_l1_obstruction_systems/lean4"),
        "ResidualNonCreation" =>
            Some("dag/derivations/integration/recovered_sources/papers_lean_recovery/027_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/lean4"),
        "Diagonalization" => Some("dag/derivations/integration/recovered_sources/19L57G1"),
        "ObserverHierarchy" | "SeparationCapacity" => Some("dag/derivations/integration/shortlist_44/observer"),
        "RelationalRsiNoGo" | "RsiImpossible" | "ReviewCountermodels" =>
            Some("atlas/archive/100_cognitive_warfare/010_relational_reasoning_and_rsi_impossibility/lean4"),
        _ => None,
    };
    if let Some(dir) = recovered_dir {
        return format!("{dir}/{suffix}");
    }
    let archive = "dag/derivations/integration/recovered_sources/external_sources";
    let directory = match module {
        _ if module.starts_with("Derivation.") => "19L57G1/lean4",
        "AntimorphicInvolution" | "Demo3ProtocolInvariants" | "Expressivity"
        | "ConfluenceFlip" | "FidelityAdequacy" | "NormalFormsCore" | "SLevel"
        | "ExactRat" | "ExactRat.Basic" | "ExactRat.Laws" | "ExactRat.Linear" | "ExactRat.Poly" => "anomalon/lean4",
        "ClassOperations" | "ClosedFaces" | "CommutingChecks" | "DistanceForm" | "FarBlind" | "FilteredPages"
        | "ForcedDifferences" | "JointRank" | "OrderedSplits" | "SideReduction" | "SplitWeights" | "SquareOne"
        | "RefinedSums" => "anomalon/lean4/research_programs/level_engine",
        "ProtectedRewrite" | "ConcretePromptRewrite" | "ConcreteHintDPO" | "GateIdeal"
        | "PlanarTree" | "SlotSelection" | "ExplicitInputAction" | "ExplicitGraftLaws"
        | "SymmetricGateQuotient" => "anomalon/lean4/research_programs/woland",
        "C750Definitions" | "C750Purity" | "C750Reduction" | "CoupledRelationalProjectors" => "anomalon/lean4/quantum_mechanics",
        "Bicategory" | "DGCategory" | "DerivedCategory" | "HigherFunctor" | "HigherNaturalTransformation"
        | "Monoidal" | "Regression" | "Triangulated" | "TwoCategory" => "anomalon/lean4/research_programs/higher_category_theory",
        _ => return format!("lean4/{suffix}"),
    };
    format!("{archive}/{directory}/{suffix}")
}

/// A path relative to the repository root.
pub fn repo_path(rel: &str) -> PathBuf {
    repo_root().join(rel)
}

/// Read and parse a JSON file relative to the repository root.
pub fn read_json(rel: &str) -> Result<Value, String> {
    let p = repo_path(rel);
    let text = std::fs::read_to_string(&p).map_err(|e| format!("{}: {e}", p.display()))?;
    serde_json::from_str(&text).map_err(|e| format!("{}: {e}", p.display()))
}

/// Lower-case hex SHA-256 of raw bytes.
pub fn sha256_hex(bytes: &[u8]) -> String {
    let d = Sha256::digest(bytes);
    d.iter().map(|b| format!("{b:02x}")).collect()
}

/// Lower-case hex SHA-256 of a file's raw bytes (relative to the repository root).
pub fn sha256_file(rel: &str) -> Result<String, String> {
    let p = repo_path(rel);
    std::fs::read(&p).map(|b| sha256_hex(&b)).map_err(|e| format!("{}: {e}", p.display()))
}

/// The derivation DAG (`dag/derivation_dag.json`).
pub fn dag() -> Result<Value, String> {
    read_json("dag/derivation_dag.json")
}

/// The DAG nodes as a slice of JSON objects.
pub fn dag_nodes(dag: &Value) -> &[Value] {
    dag["nodes"].as_array().map(|v| v.as_slice()).unwrap_or(&[])
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn sha256_known_vector() {
        assert_eq!(sha256_hex(b"abc"), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
    }
    #[test]
    fn dag_loads() {
        let d = dag().unwrap();
        assert!(dag_nodes(&d).len() >= 490);
    }
}
