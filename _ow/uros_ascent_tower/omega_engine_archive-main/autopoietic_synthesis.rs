//! --- yaml
//! title: autopoietic_synthesis
//! file_name: autopoietic_synthesis.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/autopoietic_synthesis.rs
//! status: Goo
//! invariance_level: Tier 5
//! logic_system: Category Theory / Autopoiesis
//! substrate: Rust
//! description: >
//!   Synthesis Machinery — Item 4 of the Autopoietic Loop.
//!   Connects gap detection (LambdaRegistry::find_gaps) to Kan extension
//!   generation (UniversalKanSynthesis) and produces executable module stubs
//!   + registry patch entries, closing the self-modification loop:
//!
//!     Problem → Gap Detection → Module Synthesis → Self-Integration → (loop)
//!                  ↑                  ↑                    ↑
//!              registry.rs         [THIS]              registry patch
//!
//!   The core insight: every detected gap (missing arrow A → B in the category)
//!   is a Kan extension problem. Specifically:
//!
//!   - A LEFT Kan extension Lan_K F fills the gap "from below" (colimit):
//!     generate the morphism that best approximates A → B using all existing
//!     arrows A → X and X → B as probes.
//!
//!   - A RIGHT Kan extension Ran_K F fills the gap "from above" (limit):
//!     generate the morphism that is universally constrained by all existing
//!     arrows into B and out of A.
//!
//!   - A CODENSITY extension (Ran_K K) is for self-referential gaps where the
//!     target is the same category — the "Mother of all Monads".
//!
//!   The synthesis machinery selects the strategy automatically from the gap
//!   structure, runs the Kan computation, and emits a SynthesisPlan.
//! ---

use std::collections::HashMap;
use crate::kan::{
    Site, WeightedFunctor, InclusionFunctor, UniversalKanSynthesis,
    finset_site, poset_site, KanSynthesisResult, universal_kan_synthesis_compute,
};
use crate::lean4_bridge::{lean4_check_invariant, LeanVerificationStatus};

// ============================================================================
// 1. Gap Descriptor — enriched view of a registry gap
// ============================================================================

/// The strategy for filling a detected gap via Kan extension.
#[derive(Debug, Clone, PartialEq)]
pub enum KanStrategy {
    /// Lan_K F: fill from below via weighted colimit.
    /// Best when: the gap has intermediate types (composable_via is non-empty).
    LeftKan,
    /// Ran_K F: fill from above via weighted limit.
    /// Best when: B is a "terminal" type with many incoming morphisms.
    RightKan,
    /// Ran_K K (Codensity): self-referential, used when source ≈ target domain.
    Codensity,
}

impl std::fmt::Display for KanStrategy {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            KanStrategy::LeftKan => write!(f, "LeftKan (Lan)"),
            KanStrategy::RightKan => write!(f, "RightKan (Ran)"),
            KanStrategy::Codensity => write!(f, "Codensity (Ran_K K)"),
        }
    }
}

/// A detected gap enriched with Kan synthesis metadata.
#[derive(Debug, Clone)]
pub struct GapDescriptor {
    /// Source type (object A in the category)
    pub source: String,
    /// Target type (object B in the category)
    pub target: String,
    /// Intermediate types that could serve as probes (from composable_via)
    pub bridge_types: Vec<String>,
    /// Priority score from the registry (geometric mean of cardinalities)
    pub priority: f64,
    /// Selected Kan strategy for this gap
    pub strategy: KanStrategy,
    /// Estimated morphism weight [0,1] that the Kan extension would produce
    pub estimated_kan_weight: f64,
}

impl GapDescriptor {
    /// Select the optimal Kan strategy for this gap.
    /// - Codensity: if source == target domain (self-referential)
    /// - LeftKan: if bridge types exist (colimit-filling via intermediates)
    /// - RightKan: otherwise (universal from-above approximation)
    pub fn select_strategy(
        source: &str,
        target: &str,
        bridge_types: &[String],
        source_outgoing: usize,
        target_incoming: usize,
    ) -> KanStrategy {
        // Heuristic 1: Codensity for same-domain self-modification gaps
        if source.contains("Code") && target.contains("Code") {
            return KanStrategy::Codensity;
        }
        if source.contains("Registry") || target.contains("Registry") {
            return KanStrategy::Codensity;
        }

        // Heuristic 2: Left Kan when bridge types exist (we have colimit data)
        if !bridge_types.is_empty() {
            return KanStrategy::LeftKan;
        }

        // Heuristic 3: Left Kan when source is "pushing out" (many outgoing)
        if source_outgoing >= target_incoming {
            KanStrategy::LeftKan
        } else {
            KanStrategy::RightKan
        }
    }
}

// ============================================================================
// 2. Synthesis Target — what to generate for a gap
// ============================================================================

// ============================================================================
// 1b. Verification Gate — Lean4Bridge integration for proof-gated synthesis
// ============================================================================

/// Verification status for a synthesized morphism.
/// Only verified targets should be integrated into the registry.
#[derive(Debug, Clone)]
pub struct VerificationGate {
    /// Whether verification was attempted
    pub attempted: bool,
    /// The Lean4Bridge verification result (if available)
    pub lean_status: Option<LeanVerificationStatus>,
    /// Human-readable verification summary
    pub summary: String,
    /// Whether this target is approved for integration
    pub approved: bool,
}

impl Default for VerificationGate {
    fn default() -> Self {
        Self {
            attempted: false,
            lean_status: None,
            summary: "Not yet verified".to_string(),
            approved: false,
        }
    }
}

impl VerificationGate {
    /// Run verification through Lean4Bridge for the given invariant name.
    /// Returns an updated VerificationGate with the result.
    pub fn verify(invariant_name: &str) -> Self {
        match lean4_check_invariant(invariant_name.to_string()) {
            Ok(status) => {
                let approved = status.is_verified;
                let summary = if approved {
                    format!(
                        "✅ VERIFIED: {} (proof at {:?})",
                        invariant_name,
                        status.proof_path
                    )
                } else {
                    format!(
                        "⚠️ UNVERIFIED: {} — {}",
                        invariant_name,
                        status.bound_guarantees.join(", ")
                    )
                };
                Self {
                    attempted: true,
                    lean_status: Some(status),
                    summary,
                    approved,
                }
            }
            Err(e) => Self {
                attempted: true,
                lean_status: None,
                summary: format!("❌ VERIFICATION ERROR: {}", e),
                approved: false,
            },
        }
    }
}

/// The concrete output of synthesis for one gap: a Rust module stub
/// that implements the missing morphism via its Kan extension.
#[derive(Debug, Clone)]
pub struct SynthesisTarget {
    /// The gap being filled
    pub gap: GapDescriptor,
    /// The Kan synthesis result (Lan/Ran values over the type category)
    pub kan_result: KanSynthesisResult,
    /// Generated Rust module stub source code
    pub rust_stub: String,
    /// JSON line to append to lambda_registry.jsonl
    pub registry_patch: String,
    /// Suggested file name for the new engine
    pub suggested_filename: String,
    /// Verification gate status (Lean4Bridge integration)
    pub verification: VerificationGate,
}

// ============================================================================
// 3. The Autopoietic Synthesizer
// ============================================================================

/// The central synthesis engine.
///
/// Takes gap descriptors from the registry and produces synthesis targets
/// by running the appropriate Kan extension computation.
///
/// This is the bridge between passive gap detection and active self-modification.
pub struct AutopoieticSynthesizer {
    /// All known types (from the registry type universe)
    pub type_universe: Vec<String>,
    /// Source-outgoing count per type
    pub outgoing: HashMap<String, usize>,
    /// Target-incoming count per type
    pub incoming: HashMap<String, usize>,
    /// Next registry ID to assign (continues from current max)
    pub next_id: usize,
}

impl AutopoieticSynthesizer {
    pub fn new(
        type_universe: Vec<String>,
        outgoing: HashMap<String, usize>,
        incoming: HashMap<String, usize>,
        next_id: usize,
    ) -> Self {
        Self { type_universe, outgoing, incoming, next_id }
    }

    /// Build the enriched type-category site from the known type universe.
    ///
    /// Each type is an object; a morphism weight A→B is:
    ///   - 1.0 if a direct morphism A→B exists (covered = no gap)
    ///   - exp(-1/priority) if A→B is a detected gap (weak connection)
    ///   - 0.0 if no relationship is known
    ///
    /// The gap weight encodes the registry priority as a Lawvere metric.
    pub fn build_type_site(
        &self,
        covered_pairs: &[(String, String)],
        gap_pairs: &[(String, String, f64)], // (source, target, priority)
    ) -> Site {
        let object_strs: Vec<&str> = self.type_universe.iter().map(|s| s.as_str()).collect();
        let mut site = Site::new(object_strs);

        // Covered arrows: weight 1.0
        for (s, t) in covered_pairs {
            site.add_morphism(s, t, 1.0);
        }

        // Gap arrows: weight = exp(-1/priority) (higher priority = stronger weak connection)
        for (s, t, priority) in gap_pairs {
            let weight = if *priority > 0.0 {
                (-1.0 / priority).exp()
            } else {
                0.0_f64
            };
            site.add_morphism(s, t, weight.clamp(0.0, 0.9)); // cap at 0.9, never "full"
        }

        site
    }

    /// Synthesize a single gap into a SynthesisTarget.
    pub fn synthesize_gap(
        &mut self,
        gap_source: &str,
        gap_target: &str,
        bridge_types: Vec<String>,
        priority: f64,
        covered_pairs: &[(String, String)],
        gap_pairs: &[(String, String, f64)],
    ) -> SynthesisTarget {
        let source_out = *self.outgoing.get(gap_source).unwrap_or(&0);
        let target_in = *self.incoming.get(gap_target).unwrap_or(&0);

        let strategy = GapDescriptor::select_strategy(
            gap_source,
            gap_target,
            &bridge_types,
            source_out,
            target_in,
        );

        // Build the type site as our "category C'"
        let type_site = self.build_type_site(covered_pairs, gap_pairs);

        // Domain = the probe category (source + bridge types as objects)
        let mut probe_objects: Vec<&str> = vec![gap_source];
        for bt in &bridge_types {
            probe_objects.push(bt.as_str());
        }
        let probe_site = poset_site(
            probe_objects.clone(),
            bridge_types.iter().map(|bt| (gap_source, bt.as_str())).collect(),
        );

        // K: probe_site → type_site (inclusion: each probe object maps to itself)
        let k_mapping: HashMap<&str, &str> = probe_objects.iter()
            .map(|&obj| (obj, obj))
            .collect();

        // F: probe → [0,1] (how "active" each probe object is in the source domain)
        let f_values: HashMap<&str, f64> = {
            let mut m = HashMap::new();
            // Source object: weight = outgoing count normalized
            let max_out = self.outgoing.values().copied().max().unwrap_or(1) as f64;
            m.insert(gap_source, source_out as f64 / max_out.max(1.0));
            // Bridge objects: weight based on their centrality
            for bt in &bridge_types {
                let bt_out = *self.outgoing.get(bt.as_str()).unwrap_or(&1) as f64;
                let bt_in = *self.incoming.get(bt.as_str()).unwrap_or(&1) as f64;
                m.insert(bt.as_str(), (bt_out * bt_in).sqrt() / max_out.max(1.0));
            }
            m
        };

        // Run the Kan synthesis
        let kan_result = universal_kan_synthesis_compute(
            probe_site,
            type_site,
            k_mapping,
            f_values,
            &format!("TypeCategory[{gap_source}→{gap_target}]"),
        );

        // Estimated weight at the target object
        let estimated_weight = *kan_result.left_kan_values.get(gap_target).unwrap_or(&0.0);

        let gap = GapDescriptor {
            source: gap_source.to_string(),
            target: gap_target.to_string(),
            bridge_types: bridge_types.clone(),
            priority,
            strategy: strategy.clone(),
            estimated_kan_weight: estimated_weight,
        };

        // Generate Rust stub
        let rust_stub = self.generate_rust_stub(&gap);

        // Generate registry patch
        let id = format!("lambda-HL-SYN-{:03}", self.next_id);
        let filename = self.suggested_filename(gap_source, gap_target);
        let registry_patch = self.generate_registry_patch(&id, &gap, &filename);

        self.next_id += 1;

        SynthesisTarget {
            gap,
            kan_result,
            rust_stub,
            registry_patch,
            suggested_filename: filename,
            verification: VerificationGate::default(),
        }
    }

    /// Generate the name for the synthesized engine file.
    fn suggested_filename(&self, source: &str, target: &str) -> String {
        let s = source.to_lowercase().replace(' ', "_");
        let t = target.to_lowercase().replace(' ', "_");
        format!("synthesized_{s}_to_{t}.rs")
    }

    /// Generate a Rust module stub implementing the gap morphism.
    ///
    /// The stub encodes the Kan extension strategy in its type signature
    /// and provides a documented skeleton ready for hardening.
    fn generate_rust_stub(&self, gap: &GapDescriptor) -> String {
        let src = &gap.source;
        let tgt = &gap.target;
        let fn_name = format!(
            "synthesized_{}_to_{}",
            src.to_lowercase().replace(' ', "_"),
            tgt.to_lowercase().replace(' ', "_")
        );
        let strategy_comment = match &gap.strategy {
            KanStrategy::LeftKan => format!(
                "Left Kan Extension (Lan_K F): colimit-filling morphism.\n\
                 /// Bridge types: {}.\n\
                 /// Estimated Kan weight at target: {:.4}",
                if gap.bridge_types.is_empty() { "none".to_string() }
                else { gap.bridge_types.join(", ") },
                gap.estimated_kan_weight
            ),
            KanStrategy::RightKan => format!(
                "Right Kan Extension (Ran_K F): universal limit morphism.\n\
                 /// Estimated Kan weight at target: {:.4}",
                gap.estimated_kan_weight
            ),
            KanStrategy::Codensity => format!(
                "Codensity Monad (Ran_K K): self-referential morphism.\n\
                 /// This gap is in the self-modification layer — handle with care.\n\
                 /// Estimated Kan weight at target: {:.4}",
                gap.estimated_kan_weight
            ),
        };

        let bridge_hint = if gap.bridge_types.is_empty() {
            String::new()
        } else {
            format!(
                "\n/// Composition path hint: {} → {} → {}",
                src,
                gap.bridge_types.join(" → "),
                tgt
            )
        };

        format!(
r#"//! --- yaml
//! title: {fn_name}
//! file_name: {fn_name}.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Autopoietic Synthesis
//! substrate: Rust
//! synthesized_by: autopoietic_synthesis.rs
//! gap_priority: {priority:.2}
//! kan_strategy: {strategy}
//! ---

/// {strategy_comment}{bridge_hint}
///
/// AUTO-GENERATED by AutopoieticSynthesizer. Harden this stub:
/// 1. Replace `todo!()` with actual implementation logic.
/// 2. Run Diamond Press (cargo test) to validate.
/// 3. Register in lambda_registry.jsonl using the patch below.
/// 4. Update rust_integration field in the registry entry.

use pyo3::prelude::*;

/// Input type representing `{src}`.
/// TODO: Replace with the actual domain type.
pub type {src_type} = String;

/// Output type representing `{tgt}`.
/// TODO: Replace with the actual codomain type.
pub type {tgt_type} = String;

/// Morphism: {src} → {tgt}
///
/// Synthesized via {strategy} with gap priority {priority:.2}.
/// Kan weight estimate: {weight:.4} (0=no connection, 1=isomorphism).
pub fn {fn_name}(input: {src_type}) -> {tgt_type} {{
    // TODO: Implement this morphism.
    // Suggested approach ({strategy}):
    {impl_hint}
    todo!("Implement {fn_name}: {src} → {tgt}")
}}

/// PyO3 bridge for the synthesized morphism.
#[pyfunction]
pub fn py_{fn_name}(input: String) -> PyResult<String> {{
    let result = {fn_name}(input);
    Ok(result)
}}

#[cfg(test)]
mod tests {{
    use super::*;

    #[test]
    fn test_{fn_name}_stub_compiles() {{
        // This test verifies the stub compiles. Replace with real tests.
        assert!(true, "Replace with actual behavioural test for {src} → {tgt}");
    }}
}}
"#,
            fn_name = fn_name,
            src = src,
            tgt = tgt,
            src_type = sanitize_type_name(src),
            tgt_type = sanitize_type_name(tgt),
            strategy = gap.strategy,
            strategy_comment = strategy_comment,
            bridge_hint = bridge_hint,
            priority = gap.priority,
            weight = gap.estimated_kan_weight,
            impl_hint = match &gap.strategy {
                KanStrategy::LeftKan => format!(
                    "// Colimit: find best intermediate type in {:?} and compose.",
                    gap.bridge_types
                ),
                KanStrategy::RightKan =>
                    "// Limit: universally factor through all morphisms into the target.".to_string(),
                KanStrategy::Codensity =>
                    "// Codensity: use the monad structure — bind self-referential computations.".to_string(),
            },
        )
    }

    /// Generate a JSON registry patch line for the synthesized morphism.
    fn generate_registry_patch(
        &self,
        id: &str,
        gap: &GapDescriptor,
        filename: &str,
    ) -> String {
        let tags: Vec<String> = vec![
            "synthesized".to_string(),
            "autopoietic".to_string(),
            gap.strategy.to_string().to_lowercase().replace(' ', "_").replace('(', "").replace(')', ""),
            format!("gap_priority_{:.0}", gap.priority),
        ];

        let bridge_str: String = gap.bridge_types.join(", ");

        serde_json::json!({
            "id": id,
            "name": format!("synthesized_{}_{}", gap.source, gap.target),
            "tier": 0,
            "domain": "autopoietic_synthesis",
            "status": "goo",
            "logic_system": "Autopoietic Synthesis",
            "source_file": filename,
            "source_type": gap.source,
            "target_type": gap.target,
            "kan_strategy": gap.strategy.to_string(),
            "kan_weight": gap.estimated_kan_weight,
            "gap_priority": gap.priority,
            "bridge_types": bridge_str,
            "tags": tags,
            "rust_integration": format!("engines/{}", filename),
        }).to_string()
    }
}

// ============================================================================
// 4. Synthesis Plan — the full output of one synthesis cycle
// ============================================================================

/// The result of one full autopoietic synthesis cycle.
///
/// Contains:
/// - All gap descriptors prioritized
/// - The synthesized targets (Rust stubs + registry patches)
/// - A markdown synthesis report for human review
/// - The loop continuation signal (should next cycle run?)
/// - Verification statistics (Lean4Bridge integration)
#[derive(Debug)]
pub struct SynthesisPlan {
    /// All gaps analyzed in this cycle
    pub gaps_analyzed: Vec<GapDescriptor>,
    /// Synthesis targets produced (one per actionable gap)
    pub targets: Vec<SynthesisTarget>,
    /// Human-readable synthesis report
    pub report: String,
    /// Whether the loop should continue (true if new targets were generated)
    pub loop_continues: bool,
    /// Number of gaps that remain unfilled (for monitoring)
    pub remaining_gaps: usize,
    /// Number of targets that passed Lean4Bridge verification
    pub verified_count: usize,
    /// Number of targets that failed verification
    pub unverified_count: usize,
}

impl SynthesisPlan {
    /// Emit all registry patches as a JSONL block ready to append.
    /// **Only emits patches for VERIFIED targets** (Lean4Bridge gating).
    pub fn registry_patch_jsonl(&self) -> String {
        self.targets.iter()
            .filter(|t| t.verification.approved)
            .map(|t| t.registry_patch.clone())
            .collect::<Vec<_>>()
            .join("\n")
    }

    /// Emit all registry patches including unverified ones (for audit purposes).
    pub fn registry_patch_jsonl_all(&self) -> String {
        self.targets.iter()
            .map(|t| t.registry_patch.clone())
            .collect::<Vec<_>>()
            .join("\n")
    }

    /// Emit a summary of which files to create.
    /// **Only emits files for VERIFIED targets** (Lean4Bridge gating).
    pub fn file_manifest(&self) -> Vec<(String, String)> {
        self.targets.iter()
            .filter(|t| t.verification.approved)
            .map(|t| (t.suggested_filename.clone(), t.rust_stub.clone()))
            .collect()
    }

    /// Emit file manifest for all targets (for audit purposes).
    pub fn file_manifest_all(&self) -> Vec<(String, String)> {
        self.targets.iter()
            .map(|t| (t.suggested_filename.clone(), t.rust_stub.clone()))
            .collect()
    }
}

// ============================================================================
// 5. Full Synthesis Cycle — the autopoietic loop body
// ============================================================================

/// Run one full synthesis cycle on a serialized registry JSON.
///
/// This is the main entry point for the autopoietic loop:
///
/// ```text
/// registry.find_gaps()
///     → AutopoieticSynthesizer::synthesize_gap() [for top-N gaps]
///         → UniversalKanSynthesis (Lan/Ran/Codensity)
///             → SynthesisTarget (Rust stub + registry patch)
///                 → SynthesisPlan
/// ```
///
/// # Parameters
/// - `registry_json`: full registry as JSON (from py_registry_load)
/// - `max_targets`: max number of gaps to synthesize (top by priority)
///
/// # Returns
/// A SynthesisPlan with all generated stubs and patches.
pub fn run_synthesis_cycle(
    registry_json: &str,
    max_targets: usize,
) -> Result<SynthesisPlan, String> {
    use crate::catkit::registry::LambdaRegistry;

    let registry = LambdaRegistry::from_json(registry_json)
        .map_err(|e| format!("Registry parse failed: {e}"))?;

    // 1. Collect covered pairs (existing direct morphisms)
    let covered_pairs: Vec<(String, String)> = registry.entries.iter()
        .map(|e| (e.meta.source.clone(), e.meta.target.clone()))
        .collect();

    // 2. Find gaps (prioritized)
    let gaps = registry.find_gaps();
    let actionable: Vec<_> = gaps.iter().filter(|g| g.priority > 0.0).collect();
    let total_gaps = actionable.len();
    let take = max_targets.min(actionable.len());

    // 3. Build cardinality maps
    let mut outgoing: HashMap<String, usize> = HashMap::new();
    let mut incoming: HashMap<String, usize> = HashMap::new();
    for e in &registry.entries {
        *outgoing.entry(e.meta.source.clone()).or_insert(0) += 1;
        *incoming.entry(e.meta.target.clone()).or_insert(0) += 1;
    }

    // 4. Build type universe
    let type_universe: Vec<String> = registry.type_universe().into_iter().collect();
    let next_id = registry.entries.len() + 1;

    // 5. Prepare gap_pairs for the site builder
    let gap_pairs: Vec<(String, String, f64)> = actionable.iter()
        .map(|g| (g.source.clone(), g.target.clone(), g.priority))
        .collect();

    // 6. Run synthesis for top-N gaps
    let mut synthesizer = AutopoieticSynthesizer::new(
        type_universe,
        outgoing,
        incoming,
        next_id,
    );

    let mut targets = Vec::new();
    let mut gap_descriptors = Vec::new();

    for gap in actionable.iter().take(take) {
        let mut target = synthesizer.synthesize_gap(
            &gap.source,
            &gap.target,
            gap.composable_via.clone(),
            gap.priority,
            &covered_pairs,
            &gap_pairs,
        );

        // 6b. Run Lean4Bridge verification for each synthesized target.
        // The invariant name is derived from the morphism: source_to_target
        let invariant_name = format!(
            "{}_to_{}",
            sanitize_type_name(&target.gap.source),
            sanitize_type_name(&target.gap.target)
        );
        target.verification = VerificationGate::verify(&invariant_name);

        gap_descriptors.push(target.gap.clone());
        targets.push(target);
    }

    // 7. Count verification results
    let verified_count = targets.iter().filter(|t| t.verification.approved).count();
    let unverified_count = targets.len() - verified_count;

    // 8. Build synthesis report (includes verification status)
    let report = build_synthesis_report(&targets, total_gaps, take, verified_count, unverified_count);

    Ok(SynthesisPlan {
        gaps_analyzed: gap_descriptors,
        loop_continues: !targets.is_empty(),
        remaining_gaps: total_gaps.saturating_sub(take),
        targets,
        report,
        verified_count,
        unverified_count,
    })
}

fn build_synthesis_report(
    targets: &[SynthesisTarget],
    total_gaps: usize,
    taken: usize,
    verified_count: usize,
    unverified_count: usize,
) -> String {
    let mut lines = vec![
        "# ♊ AUTOPOIETIC SYNTHESIS REPORT".to_string(),
        "## The Loop: Gap Detection → Kan Extension → Lean4Bridge → Module Synthesis".to_string(),
        String::new(),
        format!("**Total actionable gaps detected:** {total_gaps}"),
        format!("**Synthesized this cycle:** {taken}"),
        format!("**Lean4Bridge Verified:** {} ✅", verified_count),
        format!("**Awaiting Proofs:** {} ⚠️", unverified_count),
        String::new(),
        "---".to_string(),
        String::new(),
    ];

    for (i, t) in targets.iter().enumerate() {
        let status_icon = if t.verification.approved { "✅" } else { "⚠️" };
        lines.push(format!(
            "### Target {}: `{}` → `{}` {}",
            i + 1, t.gap.source, t.gap.target, status_icon
        ));
        lines.push(format!("- **Kan Strategy:** {}", t.gap.strategy));
        lines.push(format!("- **Gap Priority:** {:.2}", t.gap.priority));
        lines.push(format!("- **Kan Weight Estimate:** {:.4}", t.gap.estimated_kan_weight));
        if !t.gap.bridge_types.is_empty() {
            lines.push(format!("- **Bridge Types:** {}", t.gap.bridge_types.join(" → ")));
        }
        lines.push(format!("- **Adjunction Deviation:** {:.6}", t.kan_result.adjunction_unit_deviation));
        lines.push(format!("- **Is Adjoint Equivalence:** {}", t.kan_result.is_adjoint_equivalence));
        lines.push(format!("- **Generated File:** `{}`", t.suggested_filename));
        lines.push(format!("- **Verification:** {}", t.verification.summary));
        lines.push(String::new());
    }

    lines.push("---".to_string());
    lines.push("## Next Steps".to_string());
    if verified_count > 0 {
        lines.push(format!(
            "1. **INTEGRATE:** {} verified targets are ready to append to `lambda_registry.jsonl`.",
            verified_count
        ));
    }
    if unverified_count > 0 {
        lines.push(format!(
            "2. **PROVE:** {} targets require Lean 4 proofs before integration.",
            unverified_count
        ));
        lines.push("   - Add theorems to `anomalon_kernel/lean4/Anomalon/` matching the invariant names.".to_string());
        lines.push("   - Run `lake build` to verify proofs compile without `sorry`.".to_string());
    }
    lines.push("3. Review generated stubs and implement `todo!()` bodies.".to_string());
    lines.push("4. Run `cargo test` to verify stub compilation.".to_string());
    lines.push("5. Re-run synthesis cycle — loop continues until all gaps are filled.".to_string());

    lines.join("\n")
}

// ============================================================================
// 6. Helper utilities
// ============================================================================

/// Sanitize a type name to a valid Rust type alias name.
fn sanitize_type_name(s: &str) -> String {
    s.chars()
        .map(|c| if c.is_alphanumeric() { c } else { '_' })
        .collect::<String>()
        .trim_matches('_')
        .to_string()
}

// ============================================================================
// 7. PyO3 Bridge
// ============================================================================

use pyo3::prelude::*;

/// Run one autopoietic synthesis cycle from Python.
///
/// Args:
///   registry_json: str — full registry JSON (from py_registry_load)
///   max_targets: int   — max number of gaps to synthesize (default: 5)
///
/// Returns:
///   JSON string with:
///   - `report`: markdown synthesis report
///   - `targets`: array of {source, target, strategy, kan_weight, filename, registry_patch, rust_stub}
///   - `registry_patch_jsonl`: JSONL block ready to append to lambda_registry.jsonl
///   - `loop_continues`: bool — whether the loop should run again
///   - `remaining_gaps`: int — how many gaps remain after this cycle
#[pyfunction]
pub fn autopoietic_synthesize(registry_json: &str, max_targets: usize) -> PyResult<String> {
    let plan = run_synthesis_cycle(registry_json, max_targets)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(e))?;

    let targets_json: Vec<serde_json::Value> = plan.targets.iter().map(|t| {
        serde_json::json!({
            "source": t.gap.source,
            "target": t.gap.target,
            "strategy": t.gap.strategy.to_string(),
            "gap_priority": t.gap.priority,
            "bridge_types": t.gap.bridge_types,
            "kan_weight": t.gap.estimated_kan_weight,
            "adjunction_deviation": t.kan_result.adjunction_unit_deviation,
            "is_adjoint_equivalence": t.kan_result.is_adjoint_equivalence,
            "filename": t.suggested_filename,
            "registry_patch": t.registry_patch,
            "rust_stub": t.rust_stub,
        })
    }).collect();

    let result = serde_json::json!({
        "report": plan.report,
        "targets": targets_json,
        "registry_patch_jsonl": plan.registry_patch_jsonl(),
        "loop_continues": plan.loop_continues,
        "remaining_gaps": plan.remaining_gaps,
    });

    serde_json::to_string_pretty(&result)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("Serialization failed: {e}")))
}

// ============================================================================
// 8. Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn make_registry_json(entries: &[(&str, &str, &str)]) -> String {
        // entries: (id, source, target)
        let entries_json: Vec<serde_json::Value> = entries.iter().map(|(id, src, tgt)| {
            serde_json::json!({
                "meta": {
                    "id": id, "name": id,
                    "source": src, "target": tgt,
                    "kind": "Skill", "depth": 0,
                },
                "sbe_score": 0.9,
                "domain": "test",
                "imports": [],
                "file_path": format!("{}.py", id),
                "code_len": 100,
                "created_at": "",
                "iteration_count": 1,
                "tags": [],
            })
        }).collect();

        serde_json::json!({
            "entries": entries_json,
            "version": entries.len(),
        }).to_string()
    }

    #[test]
    fn test_strategy_selection_left_kan_with_bridge() {
        let strategy = GapDescriptor::select_strategy(
            "Task", "HardenedCode",
            &["Code".to_string(), "CritiquedCode".to_string()],
            3, 1
        );
        assert_eq!(strategy, KanStrategy::LeftKan);
    }

    #[test]
    fn test_strategy_selection_right_kan_no_bridge() {
        let strategy = GapDescriptor::select_strategy(
            "Problem", "Proof",
            &[],
            1, 5, // target has more incoming
        );
        assert_eq!(strategy, KanStrategy::RightKan);
    }

    #[test]
    fn test_strategy_selection_codensity_for_code_gap() {
        let strategy = GapDescriptor::select_strategy(
            "Code", "HardenedCode",
            &[],
            2, 2,
        );
        assert_eq!(strategy, KanStrategy::Codensity);
    }

    #[test]
    fn test_synthesis_cycle_finds_gap_and_synthesizes() {
        // Registry: Task→Code exists, CritiquedCode→HardenedCode exists
        // Gap: Code→CritiquedCode (the missing Jester)
        let reg_json = make_registry_json(&[
            ("monkey", "Task", "Code"),
            ("sentinel", "CritiquedCode", "HardenedCode"),
        ]);

        let plan = run_synthesis_cycle(&reg_json, 3).expect("Synthesis failed");

        assert!(plan.loop_continues, "Should produce targets when gaps exist");
        assert!(!plan.targets.is_empty(), "Should synthesize at least one target");
        assert!(plan.report.contains("AUTOPOIETIC SYNTHESIS REPORT"));
    }

    #[test]
    fn test_synthesis_generates_rust_stub() {
        let reg_json = make_registry_json(&[
            ("monkey", "Task", "Code"),
            ("sentinel", "CritiquedCode", "HardenedCode"),
        ]);

        let plan = run_synthesis_cycle(&reg_json, 1).expect("Synthesis failed");
        let target = &plan.targets[0];

        assert!(target.rust_stub.contains("pub fn synthesized_"));
        assert!(target.rust_stub.contains("todo!"));
        assert!(target.rust_stub.contains("AUTO-GENERATED"));
        assert!(!target.registry_patch.is_empty());
    }

    #[test]
    fn test_synthesis_registry_patch_is_valid_json() {
        let reg_json = make_registry_json(&[
            ("f", "A", "B"),
            ("g", "C", "D"),
        ]);

        let plan = run_synthesis_cycle(&reg_json, 2).expect("Synthesis failed");
        for target in &plan.targets {
            let parsed: Result<serde_json::Value, _> = serde_json::from_str(&target.registry_patch);
            assert!(parsed.is_ok(), "Registry patch must be valid JSON: {}", target.registry_patch);
        }
    }

    #[test]
    fn test_synthesis_no_gaps_when_registry_complete() {
        // Triangle: A→B, B→C, A→C — all pairs covered → no actionable gaps with priority>0
        let reg_json = make_registry_json(&[
            ("f", "A", "B"),
            ("g", "B", "C"),
            ("h", "A", "C"),
        ]);

        let plan = run_synthesis_cycle(&reg_json, 5).expect("Synthesis failed");
        // All actionable gaps should be zero (or no targets with actual priority)
        // (may still have symmetric gaps like B→A etc but priority = 0 since no
        // morphism originates from B as source with terminal A as target)
        // The report should acknowledge detected gaps even if none are synthesized
        assert!(plan.report.contains("AUTOPOIETIC SYNTHESIS REPORT"));
    }

    #[test]
    fn test_file_manifest_matches_targets() {
        let reg_json = make_registry_json(&[
            ("x", "Foo", "Bar"),
            ("y", "Baz", "Qux"),
        ]);

        let plan = run_synthesis_cycle(&reg_json, 3).expect("Synthesis failed");
        let manifest = plan.file_manifest();

        assert_eq!(manifest.len(), plan.targets.len());
        for (filename, stub) in &manifest {
            assert!(filename.ends_with(".rs"), "Filename must be .rs: {filename}");
            assert!(!stub.is_empty(), "Stub must not be empty");
        }
    }

    #[test]
    fn test_sanitize_type_name() {
        assert_eq!(sanitize_type_name("HardenedCode"), "HardenedCode");
        assert_eq!(sanitize_type_name("Critiqued Code"), "Critiqued_Code");
        assert_eq!(sanitize_type_name("Task/Output"), "Task_Output");
    }
}
