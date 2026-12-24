use anomalon_core::ascent::lambdas::l164::everett::{EverettNode, ManyWorldsDAG};
use anomalon_core::ascent::lambdas::l420::a20_root_lattice::{A20RootLattice, A20_DIMENSION};

#[test]
fn test_everett_quantum_branching() {
    let lattice = A20RootLattice::build();

    // Create a frustrated edge-sign state that violates the A20 cycle constraints.
    // Length is 420 for all roots.
    let mut frustrated_sign_field = vec![1i8; lattice.roots.len()];

    // Induce internal topological cycle breaking by negating a specific edge
    // that operates on the boundary of the fundamental cycles. We know this maps to an H^1 defect.
    frustrated_sign_field[0] = -1;

    let mut dag = ManyWorldsDAG::new_root("Univ_0", 1.0, frustrated_sign_field, &lattice);

    // Verify the initial state is NOT coherent (it has an H^1 obstruction)
    assert!(!dag.check_branch_coherence());

    // Execute the Everett Quantum branching.
    // The engine should automatically evaluate the H^1 obstruction and spawn
    // orthogonal sub-universes (A and B) attempting topological surgery to erase the defect.
    dag.enforce_stoquastic_leaves(&lattice);

    // After enforcing the stoquastic leaves, the engine will have branched
    // down until all active terminating leaves have an H^1 obstruction of 0.
    assert!(
        dag.check_branch_coherence(),
        "Failed to eliminate H^1 obstruction via Everett branching."
    );

    // Verify the topological surgery spawned at least 2 sub-universes.
    assert!(
        !dag.arena.nodes[dag.root_index].child_indices.is_empty(),
        "The root node failed to branch when faced with an H^1 obstruction."
    );
    let idx_0 = dag.arena.nodes[dag.root_index].child_indices[0];
    let idx_1 = dag.arena.nodes[dag.root_index].child_indices[1];
    assert_eq!(
        dag.arena.nodes[idx_0].amplitude, 0.5,
        "Born rule amplitude was not split properly across branches."
    );
    assert_eq!(
        dag.arena.nodes[idx_1].amplitude, 0.5,
        "Born rule amplitude was not split properly across branches."
    );
}
