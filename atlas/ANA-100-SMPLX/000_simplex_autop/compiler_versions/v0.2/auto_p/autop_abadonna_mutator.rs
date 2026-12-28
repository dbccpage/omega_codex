//! # AutoP Abadonna Mutator
//! Physically alters the categorical boundary by compiling Kan-extension directives
//! directly from continuous operator feedback (Trace Distance).
//!
//! Strike 2: Enriched with Ring 3 topology data — the LLM receives the exact
//! localized subgraph and continuous l1 coboundary norm, not a generic trace norm.

use crate::omega_engine::omega_engine_frustration_transport::{FrustratedRegion, Ring3Result};

pub struct AbadonnaMutator;

impl Default for AbadonnaMutator {
    fn default() -> Self {
        Self::new()
    }
}

impl AbadonnaMutator {
    pub fn new() -> Self {
        Self
    }

    /// Original mutation: generic trace-norm feedback.
    pub fn generate_kan_extension(&self, base_prompt: &str, trace_norm: f64) -> String {
        format!(
            "{}\n\n## ABADONNA'S MUTATION DIRECTIVE (CONSTRUCTIVE OMEGA-ENGINEERING)\n\
            The previous geometric evaluation exhibited a severe non-trivial Z\u{2082} cocycle (an H2 logical contradiction on the configuration graph).\n\
            The exact operator-valued Schatten 1-norm (Trace Distance) of the partial trace information loss is {:.4}.\n\
            This trace loss acts as the `L1 Total Variation` across your reasoning graph.\n\n\
            Your task is to act as a CONSTRUCTOR and execute MIN-CUT GRAPH PRUNING.\n\
            Since L1 norm serves as a sparsity detector, the specific reasoning branch generating this total variation must be dynamically excised.\n\
            Do NOT restate the failed proof linearly. You must route your mathematical search around the obstruction: \n\
            1. Formulate a new Sub-Lemma bypassing the specific failure (Left Kan Extension over the cut).\n\
            2. Bind the new ontology exactly without violating the global worldline parity (e.g. `sign(\u{03c6}(C)) = -sign(C)` must hold inherently).\n\
            3. Explicitly construct the covering map trivializing this exact variance metric.",
            base_prompt, trace_norm
        )
    }

    /// Enriched mutation: injects Ring 3 frustration topology directly.
    ///
    /// Instead of a generic trace norm, the LLM receives:
    /// - The exact frustrated vertex set from `localize_frustration()`
    /// - The boundary sign estimate from domain decomposition
    /// - The transport cost from defect concentration
    /// - The continuous l1 coboundary norm
    ///
    /// This is the autopoietic strike: the Rust engine boxes the LLM by
    /// injecting the exact geometric location of topological frustration.
    pub fn generate_kan_extension_with_topology(
        &self,
        base_prompt: &str,
        ring3: &Ring3Result,
        l1_norm: f64,
    ) -> String {
        let frustrated = &ring3.frustrated_region;
        let decomp = &ring3.decomposition;
        let transport = &ring3.transport;

        // Format the frustrated subgraph vertices for injection.
        let vertex_list = if frustrated.vertices.len() <= 20 {
            format!("{:?}", frustrated.vertices)
        } else {
            format!(
                "[{} vertices, first 10: {:?}]",
                frustrated.vertices.len(),
                &frustrated.vertices[..10]
            )
        };

        format!(
            "{base}\n\n\
            ## ABADONNA'S MUTATION DIRECTIVE (TOPOLOGY-ENRICHED)\n\n\
            The Rust-native FSP Three-Ring Pipeline has analyzed the configuration graph \
            and identified the EXACT geometric location of the topological tear.\n\n\
            ### Localized Frustration (Ring 3 Output)\n\
            - **Frustrated vertices:** {verts}\n\
            - **Frustrated edge count:** {n_edges}\n\
            - **Volume fraction:** {vol:.2}% of total graph\n\
            - **Frustrated cycles:** {n_cycles}\n\n\
            ### Domain Decomposition\n\
            - **Sign-free domains:** {n_domains}\n\
            - **Sign-free fraction:** {sf:.2}%\n\
            - **Boundary vertices:** {n_bv}\n\
            - **Boundary <sgn> estimate:** {bse:.6}\n\n\
            ### Transport Concentration\n\
            - **Defect density before:** {dd_before:.4}\n\
            - **Defect density after:** {dd_after:.4}\n\
            - **Transport cost:** {tc:.4}\n\
            - **Moves executed:** {n_moves}\n\n\
            ### Continuous Metric\n\
            - **L1 coboundary norm:** {l1:.6}\n\n\
            The frustration is LOCALIZED to the vertices listed above. \
            Do NOT attempt to solve the full graph. Instead:\n\
            1. Treat vertices {verts} as the BOUNDARY of a Left Kan Extension.\n\
            2. Construct a covering map that trivializes H\u{00b9}(G; Z\u{2082}) on the \
            {n_domains} sign-free domains.\n\
            3. The boundary correction factor is {bse:.6} — this is the defect \
            contribution you must account for in the colimit.\n\
            4. Route around the {n_cycles} frustrated cycles using MIN-CUT on the \
            frustrated subgraph, not the full graph.",
            base = base_prompt,
            verts = vertex_list,
            n_edges = frustrated.edge_indices.len(),
            vol = frustrated.volume_fraction * 100.0,
            n_cycles = frustrated.n_frustrated_cycles,
            n_domains = decomp.sign_free_domains.len(),
            sf = decomp.sign_free_fraction * 100.0,
            n_bv = decomp.n_boundary_vertices,
            bse = ring3.boundary_sign_estimate,
            dd_before = transport.defect_density_before,
            dd_after = transport.defect_density_after,
            tc = transport.transport_cost,
            n_moves = transport.n_moves,
            l1 = l1_norm,
        )
    }

    /// Generate mutation from a FrustratedRegion alone (lightweight path).
    pub fn generate_frustration_injection(
        &self,
        base_prompt: &str,
        region: &FrustratedRegion,
        boundary_sign: f64,
    ) -> String {
        format!(
            "{}\n\n## TOPOLOGICAL FRUSTRATION INJECTION\n\
            Frustrated subgraph: {} vertices, {} edges, {:.1}% volume.\n\
            Boundary <sgn> = {:.6}. Route your proof around vertices {:?}.",
            base_prompt,
            region.vertices.len(),
            region.edge_indices.len(),
            region.volume_fraction * 100.0,
            boundary_sign,
            if region.vertices.len() <= 10 {
                region.vertices.clone()
            } else {
                region.vertices[..10].to_vec()
            }
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::omega_engine::omega_engine_frustration_transport::{
        decompose_domains, localize_frustration, run_ring3,
    };

    #[test]
    fn test_basic_kan_extension_preserves_content() {
        let mutator = AbadonnaMutator::new();
        let result = mutator.generate_kan_extension("BASE", 0.42);
        assert!(result.contains("BASE"));
        assert!(result.contains("0.4200"));
        assert!(result.contains("ABADONNA"));
    }

    #[test]
    fn test_topology_enriched_mutation() {
        // Build a simple frustrated system.
        let ring3 = run_ring3(
            4,
            vec![(0, 1), (1, 2), (2, 3), (3, 0)],
            vec![true, true, false, true],
            10,
        );
        let mutator = AbadonnaMutator::new();
        let result = mutator.generate_kan_extension_with_topology("BASE", &ring3, 0.75);

        assert!(result.contains("TOPOLOGY-ENRICHED"));
        assert!(result.contains("Frustrated vertices"));
        assert!(result.contains("Sign-free domains"));
        assert!(result.contains("L1 coboundary norm"));
        assert!(result.contains("0.750000"));
    }

    #[test]
    fn test_frustration_injection_clean_system() {
        let region = localize_frustration(4, &[(0, 1), (1, 2), (2, 3)], &[true, true, true, true]);
        let mutator = AbadonnaMutator::new();
        let result = mutator.generate_frustration_injection("BASE", &region, 1.0);
        assert!(result.contains("0 vertices"));
        assert!(result.contains("1.000000"));
    }
}
