//! Paths after the import into Omega Codex.
//!
//! The DAG, manifests and receipts keep their original LGGR repository-relative paths
//! (their bytes are preserved). `map` translates such a path to its location in the
//! Omega Codex checkout, and `unmap` reverses it.

use std::path::{Path, PathBuf};

/// (original LGGR prefix, Omega Codex prefix); the first match wins.
///
/// Paper directories are resolved through [`PAPER_COLLECTIONS`].
/// `map` and `unmap` apply it before this table, so a paper path cannot fall
/// through to `atlas/archive/papers`.
const MAP: [(&str, &str); 17] = [
    ("dag/derivation_dag.json", "dag/derivations/lggr/derivation_dag.json"),
    ("dag/derivations", "dag/derivations/lggr"),
    ("atlas/archive/papers", LGGR_ARCHIVE),
    ("atlas/retired_code", "atlas/archive/120_lggr_retired_code"),
    ("atlas", "atlas"),
    ("lean4/LggrVII.lean", "fm/lean/Math/LGGR/LggrVII.lean"),
    ("lean4/LggrVIII.lean", "fm/lean/LGGR/LggrVIII.lean"),
    ("lean4", "lean4/LGGR"),
    ("code/rust/tests", "code/rust/tests/lggr"),
    ("code/rust/Cargo.toml", "code/rust/lggr/Cargo.toml"),
    ("code/rust/README.md", "code/rust/lggr/README.md"),
    ("code/rust/src", "code/rust/lggr"),
    ("MANIFEST.sha256", "dag/derivations/lggr/MANIFEST.sha256"),
    ("provenance.json", "dag/derivations/lggr/provenance.json"),
    ("README.md", "dag/derivations/lggr/LGGR_README.md"),
    ("LICENSE", "dag/derivations/lggr/LICENSE"),
    (".github", "dag/derivations/lggr/.github"),
];

/// (folder under `atlas/archive/papers/`, folder in the destination archive).
/// The left name is the folder from the pinned LGGR commit, so a blob URL built
/// from it still names the file at that commit. A paper that already carried a
/// number keeps its title and takes the new number: `003_representation_…`
/// is `090_representation_…` on disk, not `090_003_representation_…`.
const LGGR_PAPERS: &[(&str, &str)] = &[
    ("lggr_i_evaluated_path_kernels", "010_lggr_i_evaluated_path_kernels"),
    ("lggr_ii_organizational_gluing", "020_lggr_ii_organizational_gluing"),
    ("lggr_iii_epk_gtla_overlay", "030_lggr_iii_epk_gtla_overlay"),
    ("lggr_iv_finite_presentations_completion_relative", "040_lggr_iv_finite_presentations_completion_relative"),
    ("lggr_v_local_green_global_red", "050_lggr_v_local_green_global_red"),
    ("lggr_vi_nonlinear_aggregation_and_adjoint_probing", "060_lggr_vi_nonlinear_aggregation_and_adjoint_probing"),
    ("lggr_vii_projection_residuals_and_witness_composition", "070_lggr_vii_projection_residuals_and_witness_composition"),
    ("lggr_viii_online_streaming_discovery_and_runtime_gluing", "080_lggr_viii_online_streaming_discovery_and_runtime_gluing"),
];

const PEA_PAPERS: &[(&str, &str)] = &[
    ("003_representation_abundance_is_not_physical_authority", "090_representation_abundance_is_not_physical_authority"),
    ("004_role_non_impersonation_and_authority_preservation", "100_role_non_impersonation_and_authority_preservation"),
    ("009_conditional_density_lift_and_dual_witness_xi_functional", "110_conditional_density_lift_and_dual_witness_xi_functional"),
    ("013_operator_lifts_trace_metrics_and_representation_limits", "120_operator_lifts_trace_metrics_and_representation_limits"),
    ("018_constraint_level_regulation_via_multi_channel_obstruction_diagnostics", "130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics"),
    ("019_observer_robust_control_of_obstruction_diagnostics", "140_observer_robust_control_of_obstruction_diagnostics"),
    ("026_operator_proposal_layer_for_finite_l1_obstruction_systems", "150_operator_proposal_layer_for_finite_l1_obstruction_systems"),
    ("027_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems", "160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems"),
    ("028_finite_authority_and_non_terminal_computation", "170_finite_authority_and_non_terminal_computation"),
    ("029_the_anomalon_boundary", "180_the_anomalon_boundary"),
    ("030_authority_firewall_and_verification_limits", "190_authority_firewall_and_verification_limits"),
];

pub const LGGR_ARCHIVE: &str = "atlas/papers/005_local_green_global_red_lggr";
/// Cosmos reading path. Not substituted for `LGGR_ARCHIVE`. The two paths are not reconciled.
pub const LGGR_COSMOS_ARCHIVE: &str = "atlas/papers/000_anomalon_cosmos/ANA-005-LGGR";
pub const PEA_ARCHIVE: &str = "atlas/papers/002_finite_obstruction_calculus";

const PAPER_COLLECTIONS: [(&str, &[(&str, &str)]); 2] = [
    (LGGR_ARCHIVE, LGGR_PAPERS),
    (PEA_ARCHIVE, PEA_PAPERS),
];

fn swap(p: &str, from: &str, to: &str) -> Option<String> {
    if p == from {
        Some(to.to_string())
    } else {
        p.strip_prefix(from)
            .filter(|r| r.starts_with('/'))
            .map(|r| format!("{to}{r}"))
    }
}

/// Longest matching paper rename. `rest` is the path under `papers/`.
fn rename_paper(rest: &str, papers: &[(&str, &str)], from_slot: bool) -> Option<String> {
    let mut hit: Option<(usize, String)> = None;
    for (logical, omega) in papers {
        let (from, to) = if from_slot { (*omega, *logical) } else { (*logical, *omega) };
        let Some(tail) = swap(rest, from, to) else { continue };
        let len = from.len();
        if hit.as_ref().is_some_and(|(best, _)| len <= *best) {
            continue;
        }
        hit = Some((len, tail));
    }
    hit.map(|(_, tail)| tail)
}

fn map_paper(p: &str) -> Option<String> {
    let rest = p.strip_prefix("atlas/archive/papers/")?;
    PAPER_COLLECTIONS.into_iter().find_map(|(archive, papers)| {
        rename_paper(rest, papers, false).map(|tail| format!("{archive}/{tail}"))
    })
}

fn unmap_paper(p: &str) -> Option<String> {
    PAPER_COLLECTIONS.into_iter().find_map(|(archive, papers)| {
        let rest = p.strip_prefix(archive)?.strip_prefix('/')?;
        rename_paper(rest, papers, true).map(|tail| format!("atlas/archive/papers/{tail}"))
    })
}

/// Original LGGR path -> Omega Codex path.
pub fn map(p: &str) -> String {
    if p.ends_with(".lean") {
        if let Some(tail) = p.strip_prefix("dag/derivations/11_archive_papers/volume_i/") {
            return format!("lean4/DerivationSources/Lggr/N11ArchivePapers/VolumeI/{tail}");
        }
        if let Some(source) = p.strip_prefix("dag/derivations/") {
            return format!("lean4/DerivationSources/Lggr/{source}");
        }
    }
    if let Some(path) = map_paper(p) {
        return path;
    }
    MAP.iter().find_map(|(a, b)| swap(p, a, b)).unwrap_or_else(|| p.to_string())
}

/// Omega Codex path -> original LGGR path (longest Omega prefix first).
pub fn unmap(p: &str) -> String {
    if let Some(tail) = p.strip_prefix("lean4/DerivationSources/Lggr/N11ArchivePapers/VolumeI/") {
        return format!("dag/derivations/11_archive_papers/volume_i/{tail}");
    }
    if let Some(source) = p.strip_prefix("lean4/DerivationSources/Lggr/") {
        return format!("dag/derivations/{source}");
    }
    if let Some(path) = unmap_paper(p) {
        return path;
    }
    let mut m: Vec<_> = MAP.iter().collect();
    m.sort_by_key(|(_, b)| std::cmp::Reverse(b.len()));
    m.iter().find_map(|(a, b)| swap(p, b, a)).unwrap_or_else(|| p.to_string())
}

/// The Omega Codex checkout root.
pub fn omega_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

/// Stand-in for the former LGGR repository root: `join` takes an original LGGR path.
#[derive(Clone, Copy, Debug, Default)]
pub struct Root;

impl Root {
    pub fn join<P: AsRef<Path>>(&self, p: P) -> PathBuf {
        let s = p.as_ref().to_string_lossy().replace('\\', "/");
        omega_root().join(map(&s))
    }
    /// Original LGGR path of a file found under the checkout.
    pub fn relative(&self, abs: &Path) -> String {
        let r = abs.strip_prefix(omega_root()).unwrap().to_string_lossy().replace('\\', "/");
        unmap(&r)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    #[test]
    fn map_round_trips() {
        for p in ["dag/derivation_dag.json", "dag/derivations/01_descent/x.json", "atlas/archive/papers/a.md",
                  "atlas/retired_code/README.md", "atlas/atlas.md", "lean4/LggrVII.lean", "lean4/LggrVIII.lean", "code/rust/src/lib.rs", "code/rust/tests/archive_review.rs", "code/rust/Cargo.toml",
                  "README.md", "MANIFEST.sha256"] {
            assert_eq!(unmap(&map(p)), p, "{p}");
        }
        let lean = "dag/derivations/11_archive_papers/volume_i/ReuseExamples.lean";
        let relocated = "fm/lean/ProofChecks/DerivationSources/Lggr/N11ArchivePapers/VolumeI/ReuseExamples.lean";
        assert_eq!(map(lean), relocated);
        assert_eq!(unmap(relocated), lean);
        assert_eq!(map("atlas/archive/papers"), LGGR_ARCHIVE);
        assert_eq!(map("dag/derivations_other"), "dag/derivations_other");

        let papers = omega_root().join(LGGR_ARCHIVE);
        assert!(!omega_root().join("atlas/archive/100_lggr").exists());
        assert!(!papers.join("papers").exists(), "legacy papers/ wrapper must stay removed");
        assert!(!papers.join("source").exists(), "retired source/ wrapper must stay removed");
        assert!(
            !omega_root().join("atlas/archive/050_lggr_local_green_global_red").exists(),
            "050_lggr_local_green_global_red must stay combined into 005_local_green_global_red_lggr"
        );
        assert!(
            !omega_root().join("atlas/lggr").exists(),
            "atlas/lggr must stay integrated into atlas/ and dag/derivations/lggr/"
        );
        for (archive, paper_dirs) in PAPER_COLLECTIONS {
            let mut expected = BTreeSet::new();
            for (stem, folder) in paper_dirs {
                let logical = format!("atlas/archive/papers/{stem}");
                let omega = format!("{archive}/{folder}");
                assert_eq!(map(&logical), omega, "{stem}");
                assert_eq!(unmap(&omega), logical, "{stem}");
                let file = format!("{logical}/claim.md");
                assert_eq!(map(&file), format!("{omega}/claim.md"), "{stem}");
                assert_eq!(unmap(&map(&file)), file, "{stem}");
                assert!(expected.insert((*folder).to_string()), "duplicate paper {stem}");
            }
            let directory = omega_root().join(archive);
            let actual: BTreeSet<_> = std::fs::read_dir(&directory)
                .unwrap_or_else(|err| panic!("read {}: {err}", directory.display()))
                .map(|entry| entry.unwrap())
                .filter(|entry| entry.file_type().unwrap().is_dir())
                .filter(|entry| Root.relative(&entry.path()).starts_with("atlas/archive/papers/"))
                .map(|entry| entry.file_name().to_string_lossy().into_owned())
                .filter(|name| name != "_support")
                .collect();
            assert_eq!(actual, expected, "paper directories drifted from the archive path map");
        }
    }
}
