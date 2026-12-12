//! Shared helpers for the repository checks that replaced the Python scripts.
//! Kept small on purpose: repository root, JSON reading, SHA-256 of files, and the DAG.

pub mod papers_port;
pub mod python_port;

use serde_json::Value;
use sha2::{Digest, Sha256};
use std::path::{Path, PathBuf};

/// The omega_codex repository root: four directories above `code/rust/checks/common`,
/// or `OMEGA_CODEX_ROOT` when set.
pub fn repo_root() -> PathBuf {
    if let Ok(p) = std::env::var("OMEGA_CODEX_ROOT") {
        return PathBuf::from(p);
    }
    let here = Path::new(env!("CARGO_MANIFEST_DIR"));
    here.ancestors().nth(4).expect("repo root above code/rust/checks/common").to_path_buf()
}

fn starts_lean_identifier(c: char) -> bool {
    c.is_alphabetic() || c == '_'
}

/// Source-name components. Dots inside a quoted identifier belong to its filename.
pub fn lean_module_components(mut name: &str) -> Option<Vec<&str>> {
    let mut parts = Vec::new();
    let word = |c: char| c.is_alphanumeric() || c == '_' || c == '\'';
    loop {
        let (part, rest) = if let Some(quoted) = name.strip_prefix('«') {
            let (part, rest) = quoted.split_once('»')?;
            if !part.chars().any(word) || !part.chars().all(|c| word(c) || c == '.') {
                return None;
            }
            (part, rest)
        } else {
            let end = name.find('.').unwrap_or(name.len());
            let part = &name[..end];
            let mut chars = part.chars();
            if !chars.next().is_some_and(starts_lean_identifier) || !chars.all(word) {
                return None;
            }
            (part, &name[end..])
        };
        parts.push(part);
        if rest.is_empty() {
            return Some(parts);
        }
        name = rest.strip_prefix('.')?;
    }
}

fn skip_blank(s: &str) -> (&str, usize) {
    let t = s.trim_start_matches([' ', '\t']);
    (t, s.len() - t.len())
}

/// The module-name tails of Lean import commands, one per matching line:
/// `^[ \t]*(?:public[ \t]+)?(?:meta[ \t]+)?import[ \t]+(?:all[ \t]+)?([^\r\n]*)`.
pub fn lean_import_tails(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    for line in text.split('\n') {
        let line = line.split('\r').next().unwrap_or("");
        let (mut rest, _) = skip_blank(line);
        for modifier in ["public", "meta"] {
            if let Some(after) = rest.strip_prefix(modifier) {
                let (t, n) = skip_blank(after);
                if n > 0 {
                    rest = t;
                }
            }
        }
        let Some(after) = rest.strip_prefix("import") else { continue };
        let (mut tail, n) = skip_blank(after);
        if n == 0 {
            continue;
        }
        if let Some(after_all) = tail.strip_prefix("all") {
            let (t, n) = skip_blank(after_all);
            if n > 0 {
                tail = t;
            }
        }
        out.push(tail.to_string());
    }
    out
}

/// Module names of the Lean import commands of `text` (comment tails after `--` dropped).
pub fn lean_imported_names(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    for tail in lean_import_tails(text) {
        let code = tail.split("--").next().unwrap_or("");
        // A bare modifier is not a module. The quoted identifier «all» is.
        for name in code.split_whitespace().filter(|&name| name != "all") {
            if let Some(parts) = lean_module_components(name) {
                // A digit-leading or dotted component needs quoting when the name is parsed again.
                let spelling: Vec<String> = parts.into_iter().map(|part| {
                    if part.contains('.') || !part.starts_with(starts_lean_identifier) {
                        format!("«{part}»")
                    } else {
                        part.to_owned()
                    }
                }).collect();
                out.push(spelling.join("."));
            }
        }
    }
    out
}

/// Scoped receipt overrides name one physical Lean source inside the checkout.
pub fn validate_scoped_import(name: &str, source: &str) -> Result<(), String> {
    if lean_module_components(name).is_none() || !source.ends_with(".lean") ||
        source.contains(['\\', ':']) ||
        source.split('/').any(|part| matches!(part, "" | "." | ".."))
    {
        return Err(format!("Invalid scoped Lean import {name} at {source}"));
    }
    Ok(())
}

/// Locate registered Lean sources, including the source roots declared in lakefile.toml.
pub fn lean_module_source(module: &str) -> String {
    let path = lean_module_components(module)
        .map(|parts| parts.join("/"))
        .unwrap_or_else(|| module.replace('.', "/"));
    let suffix = format!("{path}.lean");
    if module == "Aleph" || module.starts_with("Aleph.") {
        return format!("fm/lean/{suffix}");
    }
    let recovered_dir = match module {
        "PointedObstructionClassifier" | "PrimitiveAdmissibleRepair" | "PrimitiveLiftCandidate" |
        "PrimitiveLiftCertificate" | "PrimitiveObstructionPipeline" | "PrimitiveRepairBoundary" |
        "PrimitiveRepairCertificate" | "PrimitiveRepairWitness" | "PrimitiveSpineSummary" |
        "PrimitiveTerminalPacket" => Some("lean4/Tfqm"),
        _ if module.starts_with("Imported.LegacyTopLevel.") => Some("lean4/Tfqm"),
        "AnswerKeeping" | "BoundAxioms" | "BudgetedReleases" | "ConfirmedRuns" | "CycleWords" |
        "DualEndpoints" | "FaceProducts" | "HingeDeficits" | "IsolatedRoots" | "JointPayoffs" |
        "LoopProducts" | "MirrorPairs" | "NamedFrames" | "OrderedLog" | "OutwardBounds" |
        "OverlapChoices" | "PatchedViews" | "ReindexedFibres" | "RimCochains" | "SameBackground" |
        "ScaleSteps" | "ScopeFence" | "SignedCells" | "SignedTotals" | "SizeKeeping" |
        "StableProfiles" | "StepWeights" | "TablePolynomial" | "TableRoots" | "UnitRows" |
        "UseOnceTerms" | "WeightedUpdate" | "WitnessedTriples" =>
            Some("lean4/DerivationSources/Integration/RecoveredSources/ExternalSources/Anomalon/Lean4/ResearchPrograms/LevelEngine"),
        "AuthorityGap" =>
            Some("lean4/DerivationSources/Integration/RecoveredSources/ExternalSources/ProposalFidelityProtocolPfp/Papers/N005TheAuthorityGap/Lean4"),
        "AuthorityResidual" | "ExceptionPipeline" | "QuotientBoundary" | "RoleFailure" =>
            Some("lean4/DerivationSources/Integration/RecoveredSources/ExternalSources/ProposalFidelityProtocolPfp/Papers/N004RoleNonImpersonationAndAuthorityPreservation/Lean4"),
        "BoundedStabilization" =>
            Some("lean4/DerivationSources/Integration/RecoveredSources/ExternalSources/Anomalon/Lean4/ResearchPrograms/PromptCivilization"),
        "Braided" | "CoherenceTheorems" | "CompactlyGenerated" | "DendroidalSet" | "DoubleCategory" |
        "Enriched" | "ModelCategory" | "OperadicNerve" | "Ribbon" | "SimplicialSet" |
        "StableInfinityCategory" =>
            Some("lean4/DerivationSources/Integration/RecoveredSources/ExternalSources/Anomalon/Lean4/ResearchPrograms/HigherCategoryTheory"),
        "Family" | "GrammarCeiling" | "GrammarDepthCeiling" | "Level17HodgeDecomposition" | "Level18ZeroFloatLaw" |
        "LiftPatchSemantics" | "OperationTreeFold" | "RuntimeLimits" | "Sweeper" | "TokenFrontier" |
        "TowerZeta" | "TriggerNotLicense" | "TypedPacketShadow" =>
            Some("lean4/DerivationSources/Integration/RecoveredSources/ExternalSources/Anomalon/Lean4"),
        "FiniteBoundary" =>
            Some("lean4/DerivationSources/Integration/RecoveredSources/PapersLeanRecovery/N029TheAnomalonBoundary/Lean4"),
        "IdentityTypes" | "TotalUnimodularity" =>
            Some("lean4/DerivationSources/Integration/RecoveredSources/PapersLeanRecovery/Publication/AuthorReview20261023/N004/Lean4"),
        "Kernel" | "Semantics" | "Syntax" =>
            Some("lean4/DerivationSources/Integration/RecoveredSources/ExternalSources/Anomalon/Lean4/Simplex/AutoP"),
        "Level20AutopoieticCohomology" =>
            Some("lean4/DerivationSources/Integration/RecoveredSources/Tfqm/Legacy"),
        "Representation" =>
            Some("lean4/DerivationSources/Integration/RecoveredSources/PapersLeanRecovery/N003RepresentationAbundanceIsNotPhysicalAuthority/Lean4"),
        "Topology50" =>
            Some("lean4/DerivationSources/Integration/RecoveredSources/ExternalSources/ProposalFidelityProtocolPfp/Papers/Publication/AuthorReview20261023/N004/Lean4"),
        "CoreL02530DiagonalShortcutRefusal" =>
            Some("lean4/DerivationSources/Integration/RecoveredSources/Archive/Core"),
        "L1cLpDuality" | "L1cT04ComplementarySlackness" =>
            Some("lean4/DerivationSources/Integration/RecoveredSources/L1NativeCohomology"),
        "Legacy.PrimitiveDifference" =>
            Some("lean4/DerivationSources/Integration/RecoveredSources/Tfqm"),
        "LpCochains" =>
            Some("lean4/DerivationSources/Integration/RecoveredSources/PapersLeanRecovery/N003L1ObstructionFramework/Lean4"),
        _ if module.starts_with("AutoPFinite.") => Some("lean4/AutoP"),
        "AtpuC5Circuit" => Some("lean4/Atpu"),
        "RationalForest" => Some("lean4/DerivationSources/N06Wdp/LggrCochainRecovery"),
        "MinimaxRecovery" => Some("lean4/DerivationSources/N09Information/LggrMinimaxRecovery"),
        "L1cT03WeakDuality" | "L1cGeneralCertificate" | "L1cT01Attainment" | "L1cT02QuotientNorm" | "L1cLpCochains" | "L1cLpStrictUniqueness" =>
            Some("lean4/DerivationSources/Integration/RecoveredSources/L1NativeCohomology"),
        "FiniteAuthority" =>
            Some("lean4/DerivationSources/Integration/RecoveredSources/ExternalSources/ProposalFidelityProtocolPfp/Papers/N028FiniteAuthorityAndNonTerminalComputation/Lean4"),
        "Regulate" =>
            Some("lean4/DerivationSources/Integration/RecoveredSources/PapersLeanRecovery/N018ConstraintLevelRegulationViaMultiChannelObstructionDiagnostics/Lean4"),
        "DegreeSeparation" =>
            Some("lean4/DerivationSources/Integration/RecoveredSources/PapersLeanRecovery/N004DegreeWiseDsl/Lean4"),
        "Proposal" =>
            Some("lean4/DerivationSources/Integration/RecoveredSources/PapersLeanRecovery/N026OperatorProposalLayerForFiniteL1ObstructionSystems/Lean4"),
        "ResidualNonCreation" =>
            Some("lean4/DerivationSources/Integration/RecoveredSources/PapersLeanRecovery/N027TheAuthorityFirewallAMachineCheckedSeparationOfEvidenceFromAuthorityInFiniteSystems/Lean4"),
        "Diagonalization" => Some("lean4/DerivationSources/Integration/RecoveredSources/N19L57G1"),
        "ObserverHierarchy" | "SeparationCapacity" => Some("lean4/DerivationSources/Integration/Shortlist44/Observer"),
        "RelationalRsiNoGo" | "RsiImpossible" | "ReviewCountermodels" =>
            Some("atlas/archive/100_cognitive_warfare/010_relational_reasoning_and_rsi_impossibility/lean4"),
        _ => None,
    };
    if let Some(dir) = recovered_dir {
        return format!("{dir}/{suffix}");
    }
    let archive = "lean4/DerivationSources/Integration/RecoveredSources/ExternalSources";
    let directory = match module {
        _ if module.starts_with("Derivation.") => "N19L57G1/Lean4",
        "AntimorphicInvolution" | "Demo3ProtocolInvariants" | "Expressivity"
        | "ConfluenceFlip" | "FidelityAdequacy" | "NormalFormsCore" | "SLevel"
        | "ExactRat" | "ExactRat.Basic" | "ExactRat.Laws" | "ExactRat.Linear" | "ExactRat.Poly" => "Anomalon/Lean4",
        "ClassOperations" | "ClosedFaces" | "CommutingChecks" | "DistanceForm" | "FarBlind" | "FilteredPages"
        | "ForcedDifferences" | "JointRank" | "OrderedSplits" | "SideReduction" | "SplitWeights" | "SquareOne"
        | "RefinedSums" => "Anomalon/Lean4/ResearchPrograms/LevelEngine",
        "ProtectedRewrite" | "ConcretePromptRewrite" | "ConcreteHintDPO" | "GateIdeal"
        | "PlanarTree" | "SlotSelection" | "ExplicitInputAction" | "ExplicitGraftLaws"
        | "SymmetricGateQuotient" => "Anomalon/Lean4/ResearchPrograms/Woland",
        "C750Definitions" | "C750Purity" | "C750Reduction" | "CoupledRelationalProjectors" => "Anomalon/Lean4/QuantumMechanics",
        "Bicategory" | "DGCategory" | "DerivedCategory" | "HigherFunctor" | "HigherNaturalTransformation"
        | "Monoidal" | "Regression" | "Triangulated" | "TwoCategory" => "Anomalon/Lean4/ResearchPrograms/HigherCategoryTheory",
        _ => return format!("lean4/{suffix}"),
    };
    format!("{archive}/{directory}/{suffix}")
}

/// A checkout path for a repository-relative input, including relocated Lean receipts.
pub fn repo_path(rel: &str) -> PathBuf {
    recorded_lean_path(&repo_root(), rel)
}

/// Read and parse a JSON file relative to the repository root.
pub fn read_json(rel: &str) -> Result<Value, String> {
    let p = repo_path(rel);
    let text = std::fs::read_to_string(&p).map_err(|e| format!("{}: {e}", p.display()))?;
    serde_json::from_str(&text).map_err(|e| format!("{}: {e}", p.display()))
}

/// The repository-relative path that currently owns the bytes of a Lean source.
pub fn current_lean_source(relative: &str) -> &str {
    if relative.ends_with(".lean") { relocated_input(relative) } else { relative }
}

fn relocated_input(relative: &str) -> &str {
    use std::collections::HashMap;
    use std::sync::OnceLock;

    static MOVES: OnceLock<HashMap<&str, &str>> = OnceLock::new();
    let moves = MOVES.get_or_init(|| serde_json::from_str(include_str!(
        "../../../../dag/derivations/lean_receipt_relocations.json"
    )).expect("valid Lean receipt relocation map"));
    if relative.contains('\\') {
        return moves.get(relative.replace('\\', "/").as_str()).copied().unwrap_or(relative);
    }
    moves.get(relative).copied().unwrap_or(relative)
}

fn archive_papers_fallback(root: &Path, key: &str, direct: PathBuf) -> PathBuf {
    if direct.exists() {
        return direct;
    }
    if let Some(rest) = key.strip_prefix("atlas/archive/") {
        let papers = root.join("atlas/papers").join(rest);
        if papers.exists() {
            return papers;
        }
        if let Some(sub) = rest.strip_prefix("004_cognitive_warfare_and_limits_of_knowing/") {
            let moved = root.join("atlas/papers/000_anomalon_cosmos/ANA-006-COGOPS").join(sub);
            if moved.exists() {
                return moved;
            }
        }
        if let Some(sub) = rest.strip_prefix("005_local_green_global_red_lggr/") {
            let moved = root.join("atlas/papers/000_anomalon_cosmos/ANA-005-LGGR").join(sub);
            if moved.exists() {
                return moved;
            }
        }
        return direct;
    }
    for (old_prefix, new_prefix) in [
        ("atlas/papers/004_cognitive_warfare_and_limits_of_knowing/", "atlas/papers/000_anomalon_cosmos/ANA-006-COGOPS/"),
        ("atlas/papers/005_local_green_global_red_lggr/", "atlas/papers/000_anomalon_cosmos/ANA-005-LGGR/"),
        ("experiments/0_u0_u1_genesis_results/authorization_incompleteness/", "atlas/papers/000_anomalon_cosmos/ANA-004-WDP/docs/authorization_incompleteness/"),
    ] {
        if let Some(rest) = key.strip_prefix(old_prefix) {
            let moved = root.join(new_prefix).join(rest);
            if moved.exists() {
                return moved;
            }
        }
    }
    direct
}

/// A registered Lean move fixes the source used by both builds and receipt readers.
pub fn recorded_lean_path(root: &Path, relative: &str) -> PathBuf {
    let target = current_lean_source(relative);
    archive_papers_fallback(root, target, root.join(target))
}

/// Locate the current bytes of a repository-relative input named in an older receipt.
/// Current files and unrelated paths continue to use their own names.
pub fn recorded_path(root: &Path, relative: impl AsRef<Path>) -> PathBuf {
    use std::collections::HashMap;
    use std::sync::OnceLock;

    let relative = relative.as_ref();
    let direct = root.join(relative);
    let key = relative.strip_prefix(root).unwrap_or(relative).to_string_lossy().replace('\\', "/");
    // Some historical document links still have forwarding files at the old name.
    // Receipt readers need the bytes of the implementation in its declared directory.
    for line in include_str!("../../math/directory_moves.tsv").lines().skip(1) {
        if let Some((old, new)) = line.split_once('\t') {
            if let Ok(suffix) = Path::new(&key).strip_prefix(old) {
                return root.join(new).join(suffix);
            }
        }
    }
    let target = if key.starts_with("lean4/") { relocated_input(&key) } else { current_lean_source(&key) };
    if target != key {
        return archive_papers_fallback(root, target, root.join(target));
    }
    let resolved = archive_papers_fallback(root, &key, direct);
    if resolved.exists() {
        return resolved;
    }
    static MOVES: OnceLock<HashMap<&str, &str>> = OnceLock::new();
    let moves = MOVES.get_or_init(|| {
        include_str!("../../../../dag/derivation_layout.tsv").lines().skip(1)
            .filter_map(|line| {
                let mut fields = line.split('\t');
                Some((fields.next()?, fields.next()?))
            })
            .collect()
    });
    moves.get(key.as_str()).map_or(resolved, |target| recorded_lean_path(root, target))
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
    fn historical_signed_tensor_link_resolves_to_the_implementation() {
        let root = repo_root();
        let old = "code/rust/spine/signed_tensor_crossing.rs";
        let current = root.join("code/rust/math/information_theory/signed_tensor_crossing.rs");
        assert!(root.join(old).is_file());
        assert!(current.is_file());
        assert_eq!(recorded_path(&root, old), current);
    }
    #[test]
    fn archived_package_toolchain_resolves_from_its_recorded_location() {
        let root = repo_root();
        let old = "lean4/DerivationSources/N10FiniteQmCore/BookedPhase/Lean/lean-toolchain";
        let current = root.join("fm/lean/Archive/BookedPhase/lean-toolchain");
        assert_eq!(recorded_path(&root, old), current);
        assert_eq!(std::fs::read_to_string(current).unwrap().trim(), "leanprover/lean4:v4.33.0");
    }

    #[test]
    fn sha256_known_vector() {
        assert_eq!(sha256_hex(b"abc"), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
    }
    #[test]
    fn dag_loads() {
        let d = dag().unwrap();
        assert!(dag_nodes(&d).len() >= 490);
    }

    #[test]
    fn recorded_archive_lean_paths_resolve_to_atlas_papers() {
        let root = repo_root();
        let expected = root.join(
            "atlas/papers/004_cognitive_warfare_and_limits_of_knowing/010_relational_reasoning_and_rsi_impossibility/lean4/RelationalRsiNoGo.lean",
            "atlas/papers/000_anomalon_cosmos/ANA-006-COGOPS/010_relational_reasoning_and_rsi_impossibility/lean4/RelationalRsiNoGo.lean",
        );
        assert!(expected.is_file(), "expected moved Lean source at {}", expected.display());

        let legacy_100 = "atlas/archive/100_cognitive_warfare/010_relational_reasoning_and_rsi_impossibility/lean4/RelationalRsiNoGo.lean";
        assert_eq!(recorded_lean_path(&root, legacy_100), expected);
        assert_eq!(recorded_path(&root, legacy_100), expected);

        let moved_004 = "atlas/archive/004_cognitive_warfare_and_limits_of_knowing/010_relational_reasoning_and_rsi_impossibility/lean4/RelationalRsiNoGo.lean";
        assert_eq!(recorded_lean_path(&root, moved_004), expected);
        assert_eq!(recorded_path(&root, moved_004), expected);

        let missing = "atlas/archive/nonexistent_sentinel.lean";
        assert_eq!(recorded_lean_path(&root, missing), root.join(missing));
        assert_eq!(recorded_path(&root, missing), root.join(missing));
    }
}
