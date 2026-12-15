//! --- yaml
//! title: hamiltonian_functor
//! file_name: hamiltonian_functor.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/hamiltonian_functor.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//!
//! # Hamiltonian Functor F: FermionHamiltonian → DescentBridge
//!
//! The explicit functor from the physics model (Hamiltonian) to the categorical
//! descent bridge: graph from adjacency, Z₂ cocycle from hopping signs, chain
//! complex with parity, context truth, and full bridge assembly.

use std::collections::BTreeSet;

use crate::catkit::descent_bridge::{boundary, derived_boundary, DescentBridge};
use crate::catkit::fermionic_complex::FermionicChainComplex;
use crate::catkit::grassmann::Parity;
use crate::catkit::heyting::ContextTruth;
use crate::catkit::weighted_complex::WeightedFermionicComplex;
use crate::coend_sign::compute_h1_kernel_basis;
use crate::reactor::FermionHamiltonian;

// ============================================================================
// Z₂ cocycle from hopping signs
// ============================================================================

/// Build edge parities from hopping terms: h_ij < 0 ⇒ Odd (Z₂ sign 1), h_ij ≥ 0 ⇒ Even (0).
/// Edges must match the order of `edges`; for each (u, v) we aggregate all hopping (i,j,h) with
/// {i,j} = {u,v} and take parity of the product of signs (negative count mod 2).
fn edge_parities_from_hopping(
    edges: &[(usize, usize)],
    hopping: &[(usize, usize, f64)],
) -> Vec<Parity> {
    let mut out = Vec::with_capacity(edges.len());
    for &(u, v) in edges {
        // Determine parity from the sign of the first matching hopping entry.
        // Hopping lists contain both (u,v,h) and (v,u,h); we only need one
        // direction to determine the edge sign (h < 0 → Odd).
        let is_negative = hopping.iter()
            .find(|&&(i, j, _)| {
                let (a, b) = if i < j { (i, j) } else { (j, i) };
                (a, b) == (u, v)
            })
            .map_or(false, |&(_, _, h)| h < 0.0);
        out.push(if is_negative { Parity::Odd } else { Parity::Even });
    }
    out
}

// ============================================================================
// The functor: lift
// ============================================================================

/// The explicit functor F: FermionHamiltonian → DescentBridge.
///
/// 1. Graph from adjacency (hopping terms).
/// 2. Z₂ cocycle from hopping signs (h_ij < 0 ⇒ odd edge).
/// 3. H¹ and kernel basis via coend_sign.
/// 4. Fermionic chain complex with parity and cycle basis.
/// 5. Context truth: one global context; stoquastic ⟺ cocycle trivial.
/// 6. Assemble DescentBridge with chain_complex and cycle_basis.
pub fn lift(ham: &FermionHamiltonian) -> DescentBridge {
    let n = ham.n_modes;
    let edges = ham.adjacency();

    if edges.is_empty() {
        let universe = BTreeSet::from([0]);
        let context_truth = ContextTruth::from_true_in(universe.clone(), universe);
        return DescentBridge::with_complex(
            context_truth,
            true,
            Some(vec![(0..n).collect()]),
            None,
            None,
        );
    }

    // 1. Graph from Hamiltonian adjacency (implicitly built through components)
    // 2. Z₂ cocycle from hopping signs
    let edge_parity = edge_parities_from_hopping(&edges, &ham.hopping);
    let (h1_dim, cycle_basis) = compute_h1_kernel_basis(n, &edges);

    let complex = FermionicChainComplex::from_graph(
        n,
        &edges,
        edge_parity.clone(),
        Some(cycle_basis.clone()),
    );

    // 3. ContextCategory from commuting mode subsets (connected components)
    // Each connected component represents a spacelike separated, commuting domain.
    let mut adj = vec![vec![]; n];
    for &(u, v) in &edges {
        adj[u].push(v);
        adj[v].push(u);
    }

    let mut visited = vec![false; n];
    let mut components = Vec::new();

    for i in 0..n {
        if !visited[i] {
            let mut comp = BTreeSet::new();
            let mut q = vec![i];
            visited[i] = true;
            while let Some(u) = q.pop() {
                comp.insert(u);
                for &v in &adj[u] {
                    if !visited[v] {
                        visited[v] = true;
                        q.push(v);
                    }
                }
            }
            components.push(comp);
        }
    }

    let mut context_cat = crate::topos_quantum::ContextCategory::new();
    let mut operadic_regions = Vec::new();
    let mut stoquastic_contexts = BTreeSet::new();

    // 4. ContextTruth from per-context stoquasticity
    for (ctx_id, comp) in components.into_iter().enumerate() {
        let ctx = crate::topos_quantum::Context {
            id: ctx_id,
            label: format!("Component_{}", ctx_id),
            observables: comp.iter().copied().collect(),
        };
        context_cat.add_context(ctx);
        operadic_regions.push(comp.clone());

        let mut is_stoquastic = true;
        // Check ONLY cycles contained within this component
        for cycle in &cycle_basis {
            if let Some(&first_edge_idx) = cycle.first() {
                let (u, _) = edges[first_edge_idx];
                if comp.contains(&u) {
                    let mut p = Parity::Even;
                    for &ei in cycle {
                        if ei < edge_parity.len() {
                            p = p.compose(edge_parity[ei]);
                        }
                    }
                    if p == Parity::Odd {
                        is_stoquastic = false;
                        break;
                    }
                }
            }
        }

        if is_stoquastic {
            stoquastic_contexts.insert(ctx_id);
        }
    }

    let universe = context_cat.universe();
    let context_truth = ContextTruth::from_true_in(universe.clone(), stoquastic_contexts);

    // Overall cocycle is trivial if every context is stoquastic
    let cocycle_trivial = context_truth.is_top();

    DescentBridge::with_complex(
        context_truth,
        cocycle_trivial,
        Some(operadic_regions),
        Some(complex),
        Some(cycle_basis),
    )
}

/// Convenience: lift then apply boundary (OmegaVerdict).
#[inline]
pub fn lift_then_boundary(ham: &FermionHamiltonian) -> crate::catkit::anomalon::OmegaVerdict {
    boundary(&lift(ham))
}

/// Convenience: lift then apply derived boundary (DerivedVerdict).
#[inline]
pub fn lift_then_derived_boundary(ham: &FermionHamiltonian) -> crate::catkit::derived_verdict::DerivedVerdict {
    derived_boundary(&lift(ham))
}

/// Weighted lift: sign topology (DescentBridge) plus weighted complex with Z_free and spectrum.
///
/// 1. Calls `lift(ham)` for the categorical bridge.
/// 2. Builds `WeightedFermionicComplex` from `ham` and `beta` (hopping matrix K, eigenvalues, Z_free).
/// 3. Returns both for use where physical invariants are needed.
#[inline]
pub fn lift_weighted(
    ham: &FermionHamiltonian,
    beta: f64,
) -> (DescentBridge, WeightedFermionicComplex) {
    let bridge = lift(ham);
    let weighted = WeightedFermionicComplex::from_hamiltonian(ham, beta);
    (bridge, weighted)
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::catkit::anomalon::OmegaVerdict;
    use crate::catkit::descent_bridge::derived_boundary_with_weighted;
    use crate::coend_sign::{analyze_coend_obstruction, boundary_verdict_from_obstruction};

    #[test]
    fn lift_chain_4_produces_diamond() {
        let ham = FermionHamiltonian::chain(4, 1.0);
        let verdict = lift_then_boundary(&ham);
        assert_eq!(verdict, OmegaVerdict::Diamond, "bipartite chain with positive t is sign-free");
    }

    #[test]
    fn lift_triangle_produces_coal() {
        // Standard tight-binding: H = -t Σ c†c, so hopping amplitude is -t.
        // With t > 0, the physical hop is negative → edge parity = Odd.
        // Odd-cycle (triangle) with all-odd edges → frustrated → Coal.
        let ham = FermionHamiltonian::triangle(-1.0);
        let verdict = lift_then_boundary(&ham);
        assert_eq!(verdict, OmegaVerdict::Coal, "triangle is frustrated");
    }

    #[test]
    fn lift_kagome_plaquette_produces_diamond() {
        // kagome_plaquette is a hexagon with 3 non-adjacent diagonals (0-3, 1-4, 2-5).
        // This graph is bipartite (no odd cycles): coloring A={0,2,4}, B={1,3,5}.
        // With uniform hopping sign, all Z₂ fluxes around even-length cycles are trivial.
        // Hence: stoquastic → Diamond (not Coal as originally expected).
        let ham = FermionHamiltonian::kagome_plaquette(-1.0);
        let verdict = lift_then_boundary(&ham);
        assert_eq!(verdict, OmegaVerdict::Diamond, "bipartite hexagon+diagonals is sign-free");
    }

    #[test]
    fn round_trip_lift_derived_decategorify_matches_boundary() {
        let ham = FermionHamiltonian::chain(4, 1.0);
        let bridge = lift(&ham);
        let derived = derived_boundary(&bridge);
        assert_eq!(boundary(&bridge), derived.decategorify());
    }

    #[test]
    fn lift_verdict_matches_coend_obstruction_chain() {
        let ham = FermionHamiltonian::chain(4, 1.0);
        let edges = ham.adjacency();
        let edge_signs: Vec<u8> = edges
            .iter()
            .map(|&(u, v)| {
                let neg = ham.hopping.iter().filter(|(i, j, h)| {
                    let (a, b) = if *i < *j { (*i, *j) } else { (*j, *i) };
                    (a, b) == (u, v) && *h < 0.0
                }).count();
                (neg % 2) as u8
            })
            .collect();
        let obs = analyze_coend_obstruction(ham.n_modes, edges, edge_signs, None);
        let coend_verdict = boundary_verdict_from_obstruction(&obs);
        let functor_verdict = lift_then_boundary(&ham);
        assert_eq!(functor_verdict, coend_verdict);
    }

    #[test]
    fn lift_verdict_matches_coend_obstruction_triangle() {
        let ham = FermionHamiltonian::triangle(1.0);
        let edges = ham.adjacency();
        let edge_signs: Vec<u8> = edges
            .iter()
            .map(|&(u, v)| {
                let neg = ham.hopping.iter().filter(|(i, j, h)| {
                    let (a, b) = if *i < *j { (*i, *j) } else { (*j, *i) };
                    (a, b) == (u, v) && *h < 0.0
                }).count();
                (neg % 2) as u8
            })
            .collect();
        let obs = analyze_coend_obstruction(ham.n_modes, edges, edge_signs, None);
        let coend_verdict = boundary_verdict_from_obstruction(&obs);
        let functor_verdict = lift_then_boundary(&ham);
        assert_eq!(functor_verdict, coend_verdict);
    }

    #[test]
    fn lift_weighted_z_free_positive_finite() {
        let ham = FermionHamiltonian::chain(4, 1.0);
        let beta = 1.0;
        let (_bridge, weighted) = lift_weighted(&ham, beta);
        let zf = weighted.z_free();
        assert!(zf.is_finite(), "Z_free must be finite");
        assert!(zf > 0.0, "Z_free must be positive");
        assert_eq!(weighted.sp_eigenvalues().len(), 4, "4 modes => 4 eigenvalues");
    }

    #[test]
    fn lift_weighted_then_derived_boundary_populates_physical() {
        let ham = FermionHamiltonian::chain(4, 1.0);
        let beta = 1.0;
        let (bridge, weighted) = lift_weighted(&ham, beta);
        let verdict = derived_boundary_with_weighted(&bridge, Some(&weighted), None);
        assert!(verdict.z_free.is_some(), "verdict should have z_free");
        assert_eq!(verdict.z_free.unwrap(), weighted.z_free());
        assert!(verdict.eta_invariant.is_some());
        assert_eq!(verdict.eta_invariant.unwrap(), weighted.eta_invariant());
        assert!(verdict.n_zero_modes.is_some());
        assert_eq!(verdict.n_zero_modes.unwrap(), weighted.n_zero_modes());
        assert_eq!(verdict.decategorify(), boundary(&bridge));
    }

    #[test]
    fn weighted_euler_consistency_chain() {
        let ham = FermionHamiltonian::chain(4, 1.0);
        let beta = 1.0;
        let (_bridge, weighted) = lift_weighted(&ham, beta);
        let chi_w = weighted.weighted_euler();
        assert!(chi_w.is_finite(), "weighted Euler must be finite");
        let sign_chi = weighted.sign_complex().euler_characteristic();
        assert_eq!(sign_chi, 1, "4 vertices - 3 edges = 1 for chain");
    }
}
