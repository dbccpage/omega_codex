use anomalon_core::ascent::lambdas::l420::a20_root_lattice::{A20RootLattice, A20_DIMENSION};

#[test]
fn test_a20_lattice_geometry() {
    let lattice = A20RootLattice::build();

    // There are 21 nodes (dimensions). Valid root vectors = 21 * 20 = 420.
    assert_eq!(lattice.roots.len(), 420);

    // Initial configuration: flat, zero energy state.
    let flat_state = [0.0; A20_DIMENSION];
    let energy = lattice.compute_dirichlet_energy(&flat_state);
    assert_eq!(energy, 0.0, "Flat state should have zero Dirichlet energy.");

    // Frustrated configuration: one node is displaced.
    let mut frustrated_state = [0.0; A20_DIMENSION];
    frustrated_state[0] = 1.0;

    // Dirichlet Energy: 1/2 * \sum (x_i - x_j)^2
    // The displaced node (value 1.0) connects to 20 other nodes (value 0.0) via root vectors.
    // There are 20 positive roots pointing FROM node 0: (1 - 0)^2 = 1.0
    // There are 20 negative roots pointing TO node 0: (0 - 1)^2 = 1.0
    // Total sum = 40.0. Multiplying by 1/2 = 20.0
    let energy_frustrated = lattice.compute_dirichlet_energy(&frustrated_state);
    assert_eq!(
        energy_frustrated, 20.0,
        "Frustrated state should have 20.0 Dirichlet energy."
    );

    // Boolean topological cut testing
    let mut sign_state = [1i8; A20_DIMENSION];
    sign_state[0] = -1;
    sign_state[1] = -1;
    sign_state[2] = -1;

    // We have a set S of size 3 and V\S of size 18.
    // The number of boundaries crossing between S and V\S is |S| * |V\S| = 3 * 18 = 54.
    let defects = lattice.compute_l1_defect_density(&sign_state);
    assert_eq!(
        defects, 54,
        "L1 defect boundary size for |S|=3 should be 54."
    );
}
