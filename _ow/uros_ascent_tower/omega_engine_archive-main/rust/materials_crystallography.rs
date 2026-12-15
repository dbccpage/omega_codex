// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l038__materials_crystallography.rs bytes=42471 sha256=1c903ed0765a106ff93d0ba18ba5e92d3a69f4f0deb1aff514f64bbeaf4b5fac
//! --- yaml
//! title: materials_crystallography
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Crystallography / Discrete Lie Groups / Spectral Theory
//! substrate: Rust
//! ---
//! # L038 — Materials Crystallography
//!
//! Crystalline stability, stress, and metamaterials defined by discrete
//! geometry and Lie algebras:
//!   1. Crystal lattices as discrete Lie group subgroups (translation + rotation symmetry)
//!   2. Material stress and fractures as dislocation monodromy (path around defect
//!      fails to return to origin)
//!   3. Photonic bandgap as spectral gap on the crystal graph Laplacian
//!
//! Tower bridges:
//!   down -> l038::analnum (zeta functions for lattice sums)
//!   across -> l035::homolog (order theory, lattice structure)
//!   up -> l059 (QFT = condensed matter path integrals)

// ---------------------------------------------------------------------------
// 1. Crystal System Classification
// ---------------------------------------------------------------------------

/// The seven crystal systems, classified by lattice parameter relationships.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CrystalSystem {
    /// a != b != c, alpha != beta != gamma != 90
    Triclinic,
    /// a != b != c, alpha = gamma = 90 != beta
    Monoclinic,
    /// a != b != c, alpha = beta = gamma = 90
    Orthorhombic,
    /// a = b != c, alpha = beta = gamma = 90
    Tetragonal,
    /// a = b = c, alpha = beta = gamma != 90
    Trigonal,
    /// a = b != c, alpha = beta = 90, gamma = 120
    Hexagonal,
    /// a = b = c, alpha = beta = gamma = 90
    Cubic,
}

// ---------------------------------------------------------------------------
// 2. Crystal Lattice (Discrete Lie Group Subgroup)
// ---------------------------------------------------------------------------

/// A 3D crystal lattice defined by basis vectors.
///
/// Represents the discrete translational symmetry of a crystal as a subgroup
/// of the Euclidean group E(3). The lattice points form a Bravais lattice.
#[derive(Debug, Clone)]
pub struct CrystalLattice {
    /// Lattice basis vectors a1, a2, a3 (each is [f64; 3]).
    pub basis: [[f64; 3]; 3],
    /// Crystal system classification.
    pub system: CrystalSystem,
    /// Number of atoms in the unit cell.
    pub atoms_per_cell: usize,
    /// Atom positions within unit cell (fractional coordinates).
    pub positions: Vec<[f64; 3]>,
}

impl CrystalLattice {
    /// Create a new crystal lattice, automatically classifying the crystal system.
    pub fn new(basis: [[f64; 3]; 3], positions: Vec<[f64; 3]>) -> Self {
        let system = Self::classify_system(&basis);
        let atoms_per_cell = positions.len();
        Self {
            basis,
            system,
            atoms_per_cell,
            positions,
        }
    }

    /// Classify crystal system from basis vectors based on lattice parameter relationships.
    ///
    /// Computes a, b, c (lengths) and alpha, beta, gamma (angles) from basis vectors.
    pub fn classify_system(basis: &[[f64; 3]; 3]) -> CrystalSystem {
        let a = vec_norm(&basis[0]);
        let b = vec_norm(&basis[1]);
        let c = vec_norm(&basis[2]);

        // Angles between basis vectors (in degrees)
        let alpha = angle_deg(&basis[1], &basis[2]); // between b and c
        let beta = angle_deg(&basis[0], &basis[2]); // between a and c
        let gamma = angle_deg(&basis[0], &basis[1]); // between a and b

        let tol = 1e-6;
        let angle_tol = 0.1; // degrees

        let a_eq_b = (a - b).abs() < tol;
        let b_eq_c = (b - c).abs() < tol;
        let a_eq_c = (a - c).abs() < tol;

        let alpha_90 = (alpha - 90.0).abs() < angle_tol;
        let beta_90 = (beta - 90.0).abs() < angle_tol;
        let gamma_90 = (gamma - 90.0).abs() < angle_tol;
        let gamma_120 = (gamma - 120.0).abs() < angle_tol;

        // Cubic: a = b = c, all angles 90
        if a_eq_b && b_eq_c && alpha_90 && beta_90 && gamma_90 {
            return CrystalSystem::Cubic;
        }

        // Hexagonal: a = b != c, alpha = beta = 90, gamma = 120
        if a_eq_b && !b_eq_c && alpha_90 && beta_90 && gamma_120 {
            return CrystalSystem::Hexagonal;
        }

        // Trigonal: a = b = c, alpha = beta = gamma != 90
        let alpha_eq_beta = (alpha - beta).abs() < angle_tol;
        let beta_eq_gamma = (beta - gamma).abs() < angle_tol;
        if a_eq_b && b_eq_c && alpha_eq_beta && beta_eq_gamma && !alpha_90 {
            return CrystalSystem::Trigonal;
        }

        // Tetragonal: a = b != c, all angles 90
        if a_eq_b && !b_eq_c && alpha_90 && beta_90 && gamma_90 {
            return CrystalSystem::Tetragonal;
        }

        // Orthorhombic: a != b != c, all angles 90
        if !a_eq_b && !b_eq_c && !a_eq_c && alpha_90 && beta_90 && gamma_90 {
            return CrystalSystem::Orthorhombic;
        }

        // Monoclinic: a != b != c, alpha = gamma = 90 != beta
        if !a_eq_b && !b_eq_c && alpha_90 && gamma_90 && !beta_90 {
            return CrystalSystem::Monoclinic;
        }

        // Default: Triclinic (most general)
        CrystalSystem::Triclinic
    }

    /// Unit cell volume: |a1 . (a2 x a3)| (scalar triple product).
    pub fn unit_cell_volume(&self) -> f64 {
        let cross = cross_product(&self.basis[1], &self.basis[2]);
        dot(&self.basis[0], &cross).abs()
    }

    /// Reciprocal lattice vectors: b_i = 2*pi * (a_j x a_k) / V.
    ///
    /// The reciprocal lattice is the Fourier dual of the direct lattice.
    pub fn reciprocal_lattice(&self) -> [[f64; 3]; 3] {
        let v = self.unit_cell_volume();
        let two_pi_over_v = 2.0 * std::f64::consts::PI / v;

        let b0 = scale_vec(
            two_pi_over_v,
            &cross_product(&self.basis[1], &self.basis[2]),
        );
        let b1 = scale_vec(
            two_pi_over_v,
            &cross_product(&self.basis[2], &self.basis[0]),
        );
        let b2 = scale_vec(
            two_pi_over_v,
            &cross_product(&self.basis[0], &self.basis[1]),
        );

        [b0, b1, b2]
    }

    /// Compute lattice point: n1*a1 + n2*a2 + n3*a3.
    pub fn lattice_point(&self, n1: i32, n2: i32, n3: i32) -> [f64; 3] {
        let mut r = [0.0; 3];
        for i in 0..3 {
            r[i] = (n1 as f64) * self.basis[0][i]
                + (n2 as f64) * self.basis[1][i]
                + (n3 as f64) * self.basis[2][i];
        }
        r
    }

    /// Nearest neighbor distance: minimum basis vector length.
    pub fn nearest_neighbor_distance(&self) -> f64 {
        self.basis
            .iter()
            .map(|v| vec_norm(v))
            .fold(f64::INFINITY, f64::min)
    }

    /// Coordination number: number of nearest neighbors in the crystal.
    ///
    /// For standard lattices:
    /// - Simple cubic: 6
    /// - BCC: 8
    /// - FCC: 12
    /// - Hexagonal close-packed: 12
    pub fn coordination_number(&self) -> usize {
        // Heuristic based on atoms per cell and system
        match (self.system, self.atoms_per_cell) {
            (CrystalSystem::Cubic, 1) => 6,      // Simple cubic
            (CrystalSystem::Cubic, 2) => 8,      // BCC
            (CrystalSystem::Cubic, 4) => 12,     // FCC
            (CrystalSystem::Hexagonal, 2) => 12, // HCP
            _ => {
                // General: count atoms within 1.1 * nearest neighbor distance
                self.count_neighbors_within_radius(1.1 * self.nearest_neighbor_distance())
            }
        }
    }

    /// Count atoms within a given radius from the origin (for coordination number).
    fn count_neighbors_within_radius(&self, radius: f64) -> usize {
        let r2 = radius * radius;
        let mut count = 0;

        // Search in a reasonable range of lattice cells
        for n1 in -2..=2 {
            for n2 in -2..=2 {
                for n3 in -2..=2 {
                    let base = self.lattice_point(n1, n2, n3);
                    for pos in &self.positions {
                        let r = [
                            base[0]
                                + pos[0] * self.basis[0][0]
                                + pos[1] * self.basis[1][0]
                                + pos[2] * self.basis[2][0],
                            base[1]
                                + pos[0] * self.basis[0][1]
                                + pos[1] * self.basis[1][1]
                                + pos[2] * self.basis[2][1],
                            base[2]
                                + pos[0] * self.basis[0][2]
                                + pos[1] * self.basis[1][2]
                                + pos[2] * self.basis[2][2],
                        ];
                        let dist2 = r[0] * r[0] + r[1] * r[1] + r[2] * r[2];
                        if dist2 > 1e-10 && dist2 <= r2 {
                            count += 1;
                        }
                    }
                }
            }
        }
        count
    }
}

// ---------------------------------------------------------------------------
// 3. Point Group Symmetry Operations
// ---------------------------------------------------------------------------

/// A symmetry operation: rotation/reflection matrix (3x3 orthogonal).
#[derive(Debug, Clone)]
pub struct SymmetryOp {
    /// 3x3 orthogonal matrix representing the symmetry operation.
    pub matrix: [[f64; 3]; 3],
    /// Human-readable name for the operation.
    pub name: &'static str,
}

impl SymmetryOp {
    /// Identity operation E.
    pub fn identity() -> Self {
        Self {
            matrix: [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]],
            name: "E",
        }
    }

    /// Inversion operation i: diag(-1, -1, -1).
    pub fn inversion() -> Self {
        Self {
            matrix: [[-1.0, 0.0, 0.0], [0.0, -1.0, 0.0], [0.0, 0.0, -1.0]],
            name: "i",
        }
    }

    /// Rotation about the z-axis by angle_deg degrees.
    pub fn rotation_z(angle_deg: f64) -> Self {
        let theta = angle_deg.to_radians();
        let c = theta.cos();
        let s = theta.sin();
        Self {
            matrix: [[c, -s, 0.0], [s, c, 0.0], [0.0, 0.0, 1.0]],
            name: "C_z",
        }
    }

    /// Apply operation to a vector.
    pub fn apply(&self, v: &[f64; 3]) -> [f64; 3] {
        mat_vec_mul(&self.matrix, v)
    }
}

/// Compose two symmetry operations: a * b (apply b first, then a).
pub fn compose(a: &SymmetryOp, b: &SymmetryOp) -> SymmetryOp {
    let matrix = mat_mul(&a.matrix, &b.matrix);
    SymmetryOp {
        matrix,
        name: "composed",
    }
}

/// Check if an operation is a symmetry of the lattice (maps lattice to itself).
pub fn is_symmetry_of(op: &SymmetryOp, lattice: &CrystalLattice, tol: f64) -> bool {
    // Check that each transformed basis vector is a lattice vector
    for basis_vec in &lattice.basis {
        let transformed = op.apply(basis_vec);

        // Check if transformed is an integer combination of basis vectors
        // Solve: transformed = n1*a1 + n2*a2 + n3*a3 for integer n1, n2, n3
        if !is_lattice_vector(&transformed, lattice, tol) {
            return false;
        }
    }
    true
}

/// Check if a vector is a lattice vector (integer combination of basis).
fn is_lattice_vector(v: &[f64; 3], lattice: &CrystalLattice, tol: f64) -> bool {
    // Compute fractional coordinates by solving basis * n = v
    // For simplicity, use the reciprocal lattice: n_i = v . b_i / (2*pi)
    let recip = lattice.reciprocal_lattice();
    let two_pi = 2.0 * std::f64::consts::PI;

    for b in &recip {
        let n = dot(v, b) / two_pi;
        if (n - n.round()).abs() > tol {
            return false;
        }
    }
    true
}

/// Count the number of symmetry operations in the point group.
///
/// Checks a finite set of candidate operations (rotations, inversions, reflections).
pub fn point_group_order(lattice: &CrystalLattice) -> usize {
    let tol = 1e-6;
    let mut count = 0;

    // Identity always a symmetry
    if is_symmetry_of(&SymmetryOp::identity(), lattice, tol) {
        count += 1;
    }

    // Inversion
    if is_symmetry_of(&SymmetryOp::inversion(), lattice, tol) {
        count += 1;
    }

    // Rotations about z-axis: 60, 90, 120, 180, 240, 270, 300 degrees
    for angle in &[60.0, 90.0, 120.0, 180.0, 240.0, 270.0, 300.0] {
        if is_symmetry_of(&SymmetryOp::rotation_z(*angle), lattice, tol) {
            count += 1;
        }
    }

    // For a more complete enumeration, would need rotations about all axes
    // This is a simplified version
    count
}

// ---------------------------------------------------------------------------
// 4. Dislocation and Monodromy
// ---------------------------------------------------------------------------

/// Type of dislocation based on angle between Burgers vector and line direction.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DislocationType {
    /// Burgers vector perpendicular to dislocation line.
    Edge,
    /// Burgers vector parallel to dislocation line.
    Screw,
    /// General case: Burgers vector at angle to line.
    Mixed,
}

/// A dislocation in the crystal: a topological defect.
///
/// The Burgers vector is the monodromy: a loop around the dislocation
/// fails to close by this vector.
#[derive(Debug, Clone)]
pub struct Dislocation {
    /// Position of the dislocation line (a point on it).
    pub position: [f64; 3],
    /// Burgers vector: the monodromy (closure failure of a loop).
    pub burgers_vector: [f64; 3],
    /// Unit vector along the dislocation line.
    pub line_direction: [f64; 3],
    /// Classification of the dislocation type.
    pub dislocation_type: DislocationType,
}

impl Dislocation {
    /// Create a new dislocation, classifying type from angle between b and line.
    pub fn new(position: [f64; 3], burgers_vector: [f64; 3], line_direction: [f64; 3]) -> Self {
        let b_norm = vec_norm(&burgers_vector);
        let l_norm = vec_norm(&line_direction);

        let dislocation_type = if b_norm < 1e-10 || l_norm < 1e-10 {
            DislocationType::Mixed
        } else {
            let cos_angle = dot(&burgers_vector, &line_direction).abs() / (b_norm * l_norm);
            if cos_angle > 0.99 {
                DislocationType::Screw
            } else if cos_angle < 0.01 {
                DislocationType::Edge
            } else {
                DislocationType::Mixed
            }
        };

        // Normalize line direction
        let line_direction = if l_norm > 1e-10 {
            scale_vec(1.0 / l_norm, &line_direction)
        } else {
            [0.0, 0.0, 1.0]
        };

        Self {
            position,
            burgers_vector,
            line_direction,
            dislocation_type,
        }
    }

    /// Magnitude of the Burgers vector |b|.
    pub fn burgers_magnitude(&self) -> f64 {
        vec_norm(&self.burgers_vector)
    }
}

/// Net monodromy (closure failure) of a set of dislocations.
///
/// For a topologically consistent crystal, the sum of Burgers vectors
/// should be zero (all dislocations form closed loops or exit the crystal).
pub fn monodromy_closure_failure(dislocations: &[Dislocation]) -> [f64; 3] {
    let mut sum = [0.0; 3];
    for d in dislocations {
        for i in 0..3 {
            sum[i] += d.burgers_vector[i];
        }
    }
    sum
}

/// Strain energy of a dislocation per unit length.
///
/// For screw: E = mu * |b|^2 / (4*pi) * ln(R/r0)
/// For edge:  E = mu * |b|^2 / (4*pi*(1-nu)) * ln(R/r0)
/// Uses Poisson ratio nu = 0.3 for edge dislocations.
pub fn strain_energy(
    dislocation: &Dislocation,
    shear_modulus: f64,
    core_radius: f64,
    outer_radius: f64,
) -> f64 {
    let b2 = dislocation.burgers_magnitude().powi(2);
    let ln_ratio = (outer_radius / core_radius).ln();
    let four_pi = 4.0 * std::f64::consts::PI;

    match dislocation.dislocation_type {
        DislocationType::Screw => shear_modulus * b2 / four_pi * ln_ratio,
        DislocationType::Edge => {
            let nu = 0.3; // Poisson ratio
            shear_modulus * b2 / (four_pi * (1.0 - nu)) * ln_ratio
        }
        DislocationType::Mixed => {
            // Use average of screw and edge contributions
            let e_screw = shear_modulus * b2 / four_pi * ln_ratio;
            let nu = 0.3;
            let e_edge = shear_modulus * b2 / (four_pi * (1.0 - nu)) * ln_ratio;
            (e_screw + e_edge) / 2.0
        }
    }
}

/// Peach-Koehler force on a dislocation: F = (sigma . b) x xi.
///
/// This is the force per unit length on the dislocation line due to
/// an applied stress field.
pub fn peach_koehler_force(dislocation: &Dislocation, stress_tensor: &[[f64; 3]; 3]) -> [f64; 3] {
    // sigma . b
    let sigma_b = mat_vec_mul(stress_tensor, &dislocation.burgers_vector);
    // (sigma . b) x xi
    cross_product(&sigma_b, &dislocation.line_direction)
}

// ---------------------------------------------------------------------------
// 5. Stress and Fracture
// ---------------------------------------------------------------------------

/// Stress state at a point in the material.
///
/// The stress tensor is symmetric: sigma_ij = sigma_ji.
pub struct StressTensor {
    /// Symmetric 3x3 stress tensor components.
    pub components: [[f64; 3]; 3],
}

impl StressTensor {
    /// Create a stress tensor from components (will symmetrize).
    pub fn new(components: [[f64; 3]; 3]) -> Self {
        let mut sym = [[0.0; 3]; 3];
        for i in 0..3 {
            for j in 0..3 {
                sym[i][j] = (components[i][j] + components[j][i]) / 2.0;
            }
        }
        Self { components: sym }
    }

    /// Trace of the stress tensor: sigma_ii.
    pub fn trace(&self) -> f64 {
        self.components[0][0] + self.components[1][1] + self.components[2][2]
    }
}

/// Von Mises stress (equivalent stress for yielding criterion).
///
/// sigma_vm = sqrt(0.5 * [(s11-s22)^2 + (s22-s33)^2 + (s33-s11)^2 + 6*(s12^2 + s23^2 + s13^2)])
pub fn von_mises_stress(stress: &StressTensor) -> f64 {
    let s = &stress.components;
    let s11 = s[0][0];
    let s22 = s[1][1];
    let s33 = s[2][2];
    let s12 = s[0][1];
    let s23 = s[1][2];
    let s13 = s[0][2];

    let diff_sq = (s11 - s22).powi(2) + (s22 - s33).powi(2) + (s33 - s11).powi(2);
    let shear_sq = s12.powi(2) + s23.powi(2) + s13.powi(2);

    (0.5 * diff_sq + 3.0 * shear_sq).sqrt()
}

/// Hydrostatic pressure (negative of mean normal stress).
///
/// p = (sigma_11 + sigma_22 + sigma_33) / 3
pub fn hydrostatic_pressure(stress: &StressTensor) -> f64 {
    stress.trace() / 3.0
}

/// Check if material is yielding (von Mises > yield strength).
pub fn is_yielding(stress: &StressTensor, yield_strength: f64) -> bool {
    von_mises_stress(stress) > yield_strength
}

/// Principal stresses (eigenvalues of stress tensor), sorted descending.
///
/// Uses characteristic polynomial: det(sigma - lambda*I) = 0.
pub fn principal_stresses(stress: &StressTensor) -> [f64; 3] {
    let s = &stress.components;

    // Invariants of the stress tensor
    let i1 = stress.trace();
    let i2 = s[0][0] * s[1][1] + s[1][1] * s[2][2] + s[2][2] * s[0][0]
        - s[0][1].powi(2)
        - s[1][2].powi(2)
        - s[0][2].powi(2);
    let i3 = s[0][0] * s[1][1] * s[2][2] + 2.0 * s[0][1] * s[1][2] * s[0][2]
        - s[0][0] * s[1][2].powi(2)
        - s[1][1] * s[0][2].powi(2)
        - s[2][2] * s[0][1].powi(2);

    // Solve cubic: lambda^3 - I1*lambda^2 + I2*lambda - I3 = 0
    // Using trigonometric method (Cardano's formula for depressed cubic)
    let p = i2 - i1.powi(2) / 3.0;
    let q = 2.0 * i1.powi(3) / 27.0 - i1 * i2 / 3.0 + i3;

    let eigenvalues = if p.abs() < 1e-15 {
        // Degenerate case
        let root = i1 / 3.0;
        [root, root, root]
    } else {
        let discriminant = (q / 2.0).powi(2) + (p / 3.0).powi(3);

        if discriminant < -1e-15 {
            // Three real roots (typical for stress tensors)
            let m = 2.0 * (-p / 3.0).sqrt();
            let theta = (3.0 * q / (p * m)).acos() / 3.0;
            let shift = i1 / 3.0;

            let l1 = m * theta.cos() + shift;
            let l2 = m * (theta - 2.0 * std::f64::consts::PI / 3.0).cos() + shift;
            let l3 = m * (theta + 2.0 * std::f64::consts::PI / 3.0).cos() + shift;
            [l1, l2, l3]
        } else {
            // One real root, two complex (unusual for stress)
            let sqrt_d = discriminant.sqrt();
            let u = (-q / 2.0 + sqrt_d).cbrt();
            let v = (-q / 2.0 - sqrt_d).cbrt();
            let l1 = u + v + i1 / 3.0;
            [l1, l1, l1]
        }
    };

    // Sort descending
    let mut result = eigenvalues;
    result.sort_by(|a, b| b.partial_cmp(a).unwrap_or(std::cmp::Ordering::Equal));
    result
}

// ---------------------------------------------------------------------------
// 6. Graph Laplacian and Photonic Bandgap
// ---------------------------------------------------------------------------

/// Band structure information from spectral analysis.
pub struct BandStructure {
    /// Sorted eigenvalues of the crystal Laplacian.
    pub eigenvalues: Vec<f64>,
    /// Smallest nonzero eigenvalue (spectral gap).
    pub spectral_gap: f64,
    /// Largest gap between consecutive eigenvalues.
    pub bandgap: f64,
    /// Index where the bandgap occurs.
    pub bandgap_location: usize,
}

/// Build the graph Laplacian L = D - A for a crystal supercell.
///
/// Creates a graph where atoms are nodes and nearest-neighbor bonds are edges.
/// Returns an n x n matrix where n = supercell_size^3 * atoms_per_cell.
pub fn crystal_graph_laplacian(lattice: &CrystalLattice, supercell_size: usize) -> Vec<Vec<f64>> {
    let n_cells = supercell_size.pow(3);
    let n_atoms = n_cells * lattice.atoms_per_cell.max(1);

    // Atom index: (cell_x, cell_y, cell_z, atom_in_cell) -> linear index
    let atom_index = |cx: usize, cy: usize, cz: usize, a: usize| -> usize {
        ((cz * supercell_size + cy) * supercell_size + cx) * lattice.atoms_per_cell.max(1) + a
    };

    // Adjacency matrix (count bonds)
    let mut adj = vec![vec![0.0; n_atoms]; n_atoms];

    // Nearest neighbor threshold
    let nn_dist = lattice.nearest_neighbor_distance() * 1.1;
    let nn_dist2 = nn_dist * nn_dist;

    // Build adjacency by checking all pairs within supercell
    for cz1 in 0..supercell_size {
        for cy1 in 0..supercell_size {
            for cx1 in 0..supercell_size {
                for a1 in 0..lattice.atoms_per_cell.max(1) {
                    let i = atom_index(cx1, cy1, cz1, a1);

                    // Position of atom i
                    let pos1 = if lattice.atoms_per_cell > 0 && a1 < lattice.positions.len() {
                        lattice.positions[a1]
                    } else {
                        [0.0, 0.0, 0.0]
                    };
                    let r1 = [
                        (cx1 as f64) * lattice.basis[0][0] + pos1[0],
                        (cy1 as f64) * lattice.basis[1][1] + pos1[1],
                        (cz1 as f64) * lattice.basis[2][2] + pos1[2],
                    ];

                    // Check neighbors in adjacent cells
                    for dz in 0..=1 {
                        for dy in 0..=1 {
                            for dx in 0..=1 {
                                let cx2 = (cx1 + dx) % supercell_size;
                                let cy2 = (cy1 + dy) % supercell_size;
                                let cz2 = (cz1 + dz) % supercell_size;

                                for a2 in 0..lattice.atoms_per_cell.max(1) {
                                    let j = atom_index(cx2, cy2, cz2, a2);
                                    if i >= j {
                                        continue;
                                    }

                                    let pos2 = if lattice.atoms_per_cell > 0
                                        && a2 < lattice.positions.len()
                                    {
                                        lattice.positions[a2]
                                    } else {
                                        [0.0, 0.0, 0.0]
                                    };
                                    let r2 = [
                                        ((cx1 + dx) as f64) * lattice.basis[0][0] + pos2[0],
                                        ((cy1 + dy) as f64) * lattice.basis[1][1] + pos2[1],
                                        ((cz1 + dz) as f64) * lattice.basis[2][2] + pos2[2],
                                    ];

                                    let dist2 = (r1[0] - r2[0]).powi(2)
                                        + (r1[1] - r2[1]).powi(2)
                                        + (r1[2] - r2[2]).powi(2);

                                    if dist2 > 1e-10 && dist2 <= nn_dist2 {
                                        adj[i][j] = 1.0;
                                        adj[j][i] = 1.0;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // Laplacian L = D - A
    let mut laplacian = vec![vec![0.0; n_atoms]; n_atoms];
    for i in 0..n_atoms {
        let degree: f64 = adj[i].iter().sum();
        laplacian[i][i] = degree;
        for j in 0..n_atoms {
            laplacian[i][j] -= adj[i][j];
        }
    }

    laplacian
}

/// Compute band structure from the graph Laplacian.
///
/// Uses the Jacobi eigenvalue algorithm for symmetric matrices.
pub fn compute_band_structure(laplacian: &[Vec<f64>], max_iter: usize, tol: f64) -> BandStructure {
    let n = laplacian.len();
    if n == 0 {
        return BandStructure {
            eigenvalues: vec![],
            spectral_gap: 0.0,
            bandgap: 0.0,
            bandgap_location: 0,
        };
    }

    // Copy matrix for in-place modification
    let mut a: Vec<Vec<f64>> = laplacian.to_vec();

    // Jacobi method for eigenvalues
    for _ in 0..max_iter {
        // Find largest off-diagonal element
        let mut max_off = 0.0;
        let mut p = 0;
        let mut q = 1;

        for i in 0..n {
            for j in (i + 1)..n {
                if a[i][j].abs() > max_off {
                    max_off = a[i][j].abs();
                    p = i;
                    q = j;
                }
            }
        }

        if max_off < tol {
            break;
        }

        // Compute rotation angle
        let theta = if (a[q][q] - a[p][p]).abs() < 1e-15 {
            std::f64::consts::PI / 4.0
        } else {
            0.5 * (2.0 * a[p][q] / (a[q][q] - a[p][p])).atan()
        };

        let c = theta.cos();
        let s = theta.sin();

        // Apply rotation
        let app = a[p][p];
        let aqq = a[q][q];
        let apq = a[p][q];

        a[p][p] = c * c * app - 2.0 * c * s * apq + s * s * aqq;
        a[q][q] = s * s * app + 2.0 * c * s * apq + c * c * aqq;
        a[p][q] = 0.0;
        a[q][p] = 0.0;

        for i in 0..n {
            if i != p && i != q {
                let aip = a[i][p];
                let aiq = a[i][q];
                a[i][p] = c * aip - s * aiq;
                a[p][i] = a[i][p];
                a[i][q] = s * aip + c * aiq;
                a[q][i] = a[i][q];
            }
        }
    }

    // Extract eigenvalues (diagonal)
    let mut eigenvalues: Vec<f64> = (0..n).map(|i| a[i][i]).collect();
    eigenvalues.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));

    // Find spectral gap (smallest nonzero eigenvalue)
    let spectral_gap = eigenvalues
        .iter()
        .copied()
        .find(|&e| e > tol)
        .unwrap_or(0.0);

    // Find bandgap (largest gap between consecutive eigenvalues)
    let mut bandgap = 0.0;
    let mut bandgap_location = 0;

    for i in 1..eigenvalues.len() {
        let gap = eigenvalues[i] - eigenvalues[i - 1];
        if gap > bandgap {
            bandgap = gap;
            bandgap_location = i;
        }
    }

    BandStructure {
        eigenvalues,
        spectral_gap,
        bandgap,
        bandgap_location,
    }
}

/// Check if material has a significant bandgap.
pub fn has_bandgap(bands: &BandStructure, min_gap: f64) -> bool {
    bands.bandgap > min_gap
}

/// Density of states: histogram of eigenvalues.
///
/// Returns (bin_center, count) pairs.
pub fn density_of_states(eigenvalues: &[f64], bins: usize) -> Vec<(f64, usize)> {
    if eigenvalues.is_empty() || bins == 0 {
        return vec![];
    }

    let min_e = eigenvalues.iter().copied().fold(f64::INFINITY, f64::min);
    let max_e = eigenvalues
        .iter()
        .copied()
        .fold(f64::NEG_INFINITY, f64::max);

    if (max_e - min_e).abs() < 1e-10 {
        return vec![(min_e, eigenvalues.len())];
    }

    let bin_width = (max_e - min_e) / (bins as f64);
    let mut counts = vec![0usize; bins];

    for &e in eigenvalues {
        let bin = ((e - min_e) / bin_width).floor() as usize;
        let bin = bin.min(bins - 1);
        counts[bin] += 1;
    }

    (0..bins)
        .map(|i| {
            let center = min_e + (i as f64 + 0.5) * bin_width;
            (center, counts[i])
        })
        .collect()
}

// ---------------------------------------------------------------------------
// 7. Material Constructors
// ---------------------------------------------------------------------------

/// Simple cubic lattice with lattice constant a.
///
/// 1 atom per unit cell at the origin.
pub fn simple_cubic(a: f64) -> CrystalLattice {
    CrystalLattice::new(
        [[a, 0.0, 0.0], [0.0, a, 0.0], [0.0, 0.0, a]],
        vec![[0.0, 0.0, 0.0]],
    )
}

/// Body-centered cubic (BCC) lattice with lattice constant a.
///
/// 2 atoms per conventional cell: (0,0,0) and (0.5,0.5,0.5).
pub fn body_centered_cubic(a: f64) -> CrystalLattice {
    CrystalLattice::new(
        [[a, 0.0, 0.0], [0.0, a, 0.0], [0.0, 0.0, a]],
        vec![[0.0, 0.0, 0.0], [0.5, 0.5, 0.5]],
    )
}

/// Face-centered cubic (FCC) lattice with lattice constant a.
///
/// 4 atoms per conventional cell.
pub fn face_centered_cubic(a: f64) -> CrystalLattice {
    CrystalLattice::new(
        [[a, 0.0, 0.0], [0.0, a, 0.0], [0.0, 0.0, a]],
        vec![
            [0.0, 0.0, 0.0],
            [0.5, 0.5, 0.0],
            [0.5, 0.0, 0.5],
            [0.0, 0.5, 0.5],
        ],
    )
}

/// Hexagonal lattice with parameters a (in-plane) and c (out-of-plane).
///
/// Basis: a1 = (a, 0, 0), a2 = (-a/2, a*sqrt(3)/2, 0), a3 = (0, 0, c)
/// 2 atoms for HCP: (0,0,0) and (1/3, 1/3, 1/2).
pub fn hexagonal(a: f64, c: f64) -> CrystalLattice {
    let sqrt3_2 = 3.0_f64.sqrt() / 2.0;
    CrystalLattice::new(
        [[a, 0.0, 0.0], [-a / 2.0, a * sqrt3_2, 0.0], [0.0, 0.0, c]],
        vec![[0.0, 0.0, 0.0], [1.0 / 3.0, 1.0 / 3.0, 0.5]],
    )
}

// ---------------------------------------------------------------------------
// 8. Vector Utilities (pure std, no external crates)
// ---------------------------------------------------------------------------

/// Dot product of two 3-vectors.
fn dot(a: &[f64; 3], b: &[f64; 3]) -> f64 {
    a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
}

/// Cross product of two 3-vectors.
fn cross_product(a: &[f64; 3], b: &[f64; 3]) -> [f64; 3] {
    [
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    ]
}

/// Euclidean norm of a 3-vector.
fn vec_norm(v: &[f64; 3]) -> f64 {
    (v[0] * v[0] + v[1] * v[1] + v[2] * v[2]).sqrt()
}

/// Scale a vector by a scalar.
fn scale_vec(s: f64, v: &[f64; 3]) -> [f64; 3] {
    [s * v[0], s * v[1], s * v[2]]
}

/// Angle between two vectors in degrees.
fn angle_deg(a: &[f64; 3], b: &[f64; 3]) -> f64 {
    let na = vec_norm(a);
    let nb = vec_norm(b);
    if na < 1e-10 || nb < 1e-10 {
        return 0.0;
    }
    let cos_theta = (dot(a, b) / (na * nb)).clamp(-1.0, 1.0);
    cos_theta.acos().to_degrees()
}

/// Matrix-vector multiplication: M * v.
fn mat_vec_mul(m: &[[f64; 3]; 3], v: &[f64; 3]) -> [f64; 3] {
    [
        m[0][0] * v[0] + m[0][1] * v[1] + m[0][2] * v[2],
        m[1][0] * v[0] + m[1][1] * v[1] + m[1][2] * v[2],
        m[2][0] * v[0] + m[2][1] * v[1] + m[2][2] * v[2],
    ]
}

/// Matrix-matrix multiplication: A * B.
fn mat_mul(a: &[[f64; 3]; 3], b: &[[f64; 3]; 3]) -> [[f64; 3]; 3] {
    let mut c = [[0.0; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            c[i][j] = a[i][0] * b[0][j] + a[i][1] * b[1][j] + a[i][2] * b[2][j];
        }
    }
    c
}

// ---------------------------------------------------------------------------
// 9. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    const TOL: f64 = 1e-10;

    // --- Crystal Lattice Tests ---

    #[test]
    fn test_simple_cubic_volume() {
        let a = 3.5;
        let sc = simple_cubic(a);
        let vol = sc.unit_cell_volume();
        assert!((vol - a.powi(3)).abs() < TOL, "Simple cubic volume = a^3");
    }

    #[test]
    fn test_fcc_atoms_per_cell() {
        let fcc = face_centered_cubic(4.0);
        assert_eq!(
            fcc.atoms_per_cell, 4,
            "FCC has 4 atoms per conventional cell"
        );
    }

    #[test]
    fn test_bcc_atoms_per_cell() {
        let bcc = body_centered_cubic(3.0);
        assert_eq!(
            bcc.atoms_per_cell, 2,
            "BCC has 2 atoms per conventional cell"
        );
    }

    #[test]
    fn test_cubic_system_classification() {
        let sc = simple_cubic(2.0);
        assert_eq!(
            sc.system,
            CrystalSystem::Cubic,
            "Simple cubic is Cubic system"
        );

        let fcc = face_centered_cubic(4.0);
        assert_eq!(fcc.system, CrystalSystem::Cubic, "FCC is Cubic system");
    }

    #[test]
    fn test_reciprocal_lattice_cubic() {
        let a = 2.0;
        let sc = simple_cubic(a);
        let recip = sc.reciprocal_lattice();

        // For cubic, reciprocal basis is 2*pi/a * identity
        let expected = 2.0 * std::f64::consts::PI / a;
        assert!((recip[0][0] - expected).abs() < TOL);
        assert!((recip[1][1] - expected).abs() < TOL);
        assert!((recip[2][2] - expected).abs() < TOL);
        assert!(recip[0][1].abs() < TOL); // Off-diagonal should be zero
    }

    #[test]
    fn test_lattice_point() {
        let sc = simple_cubic(2.0);
        let pt = sc.lattice_point(1, 2, 3);
        assert!((pt[0] - 2.0).abs() < TOL);
        assert!((pt[1] - 4.0).abs() < TOL);
        assert!((pt[2] - 6.0).abs() < TOL);
    }

    // --- Symmetry Tests ---

    #[test]
    fn test_identity_is_symmetry() {
        let sc = simple_cubic(2.0);
        let id = SymmetryOp::identity();
        assert!(
            is_symmetry_of(&id, &sc, 1e-6),
            "Identity is always a symmetry"
        );
    }

    #[test]
    fn test_symmetry_composition() {
        let r90 = SymmetryOp::rotation_z(90.0);
        let r180 = compose(&r90, &r90);
        // Applying 90 twice should give ~180 rotation
        let v = [1.0, 0.0, 0.0];
        let result = r180.apply(&v);
        assert!(
            (result[0] - (-1.0)).abs() < 1e-10,
            "180 rotation of x gives -x"
        );
        assert!(result[1].abs() < 1e-10);
    }

    // --- Dislocation Tests ---

    #[test]
    fn test_edge_dislocation_classification() {
        // Burgers vector perpendicular to line direction
        let d = Dislocation::new(
            [0.0, 0.0, 0.0],
            [1.0, 0.0, 0.0], // b along x
            [0.0, 0.0, 1.0], // line along z
        );
        assert_eq!(
            d.dislocation_type,
            DislocationType::Edge,
            "b perp to line = edge"
        );
    }

    #[test]
    fn test_screw_dislocation_classification() {
        // Burgers vector parallel to line direction
        let d = Dislocation::new(
            [0.0, 0.0, 0.0],
            [0.0, 0.0, 2.5], // b along z
            [0.0, 0.0, 1.0], // line along z
        );
        assert_eq!(
            d.dislocation_type,
            DislocationType::Screw,
            "b parallel to line = screw"
        );
    }

    #[test]
    fn test_monodromy_balanced_pair() {
        // Two dislocations with opposite Burgers vectors
        let d1 = Dislocation::new([0.0, 0.0, 0.0], [1.0, 0.0, 0.0], [0.0, 0.0, 1.0]);
        let d2 = Dislocation::new([5.0, 0.0, 0.0], [-1.0, 0.0, 0.0], [0.0, 0.0, 1.0]);

        let net = monodromy_closure_failure(&[d1, d2]);
        assert!(vec_norm(&net) < TOL, "Balanced pair has zero net monodromy");
    }

    #[test]
    fn test_strain_energy_positive() {
        let d = Dislocation::new(
            [0.0, 0.0, 0.0],
            [2.5e-10, 0.0, 0.0], // Burgers vector ~ 2.5 Angstrom
            [0.0, 0.0, 1.0],
        );
        let mu = 80e9; // Shear modulus ~ 80 GPa
        let r0 = 1e-10; // Core radius
        let r = 1e-6; // Outer radius

        let e = strain_energy(&d, mu, r0, r);
        assert!(
            e > 0.0,
            "Strain energy must be positive for nonzero Burgers vector"
        );
    }

    // --- Stress Tests ---

    #[test]
    fn test_von_mises_uniaxial() {
        // Uniaxial tension: sigma_11 = 100 MPa, others = 0
        let stress = StressTensor::new([[100.0, 0.0, 0.0], [0.0, 0.0, 0.0], [0.0, 0.0, 0.0]]);
        let vm = von_mises_stress(&stress);
        // For uniaxial, von Mises = |sigma_11|
        assert!(
            (vm - 100.0).abs() < TOL,
            "Von Mises for uniaxial = sigma_11"
        );
    }

    #[test]
    fn test_hydrostatic_pressure() {
        // Hydrostatic: sigma_11 = sigma_22 = sigma_33 = p
        let p = 50.0;
        let stress = StressTensor::new([[p, 0.0, 0.0], [0.0, p, 0.0], [0.0, 0.0, p]]);
        let h = hydrostatic_pressure(&stress);
        assert!((h - p).abs() < TOL, "Hydrostatic pressure = trace/3");
    }

    #[test]
    fn test_yielding_above_threshold() {
        let stress = StressTensor::new([[300.0, 0.0, 0.0], [0.0, 0.0, 0.0], [0.0, 0.0, 0.0]]);
        assert!(
            is_yielding(&stress, 200.0),
            "Should yield when vm > yield strength"
        );
        assert!(
            !is_yielding(&stress, 400.0),
            "Should not yield when vm < yield strength"
        );
    }

    #[test]
    fn test_principal_stresses_diagonal() {
        // Already diagonal stress tensor
        let stress = StressTensor::new([[100.0, 0.0, 0.0], [0.0, 50.0, 0.0], [0.0, 0.0, 25.0]]);
        let principal = principal_stresses(&stress);
        // Should be sorted descending: [100, 50, 25]
        assert!((principal[0] - 100.0).abs() < 1.0);
        assert!((principal[1] - 50.0).abs() < 1.0);
        assert!((principal[2] - 25.0).abs() < 1.0);
    }

    // --- Band Structure Tests ---

    #[test]
    fn test_connected_graph_one_zero_eigenvalue() {
        // Simple connected graph: 3 nodes in a line (0-1-2)
        // Laplacian: L = D - A
        let laplacian = vec![
            vec![1.0, -1.0, 0.0],
            vec![-1.0, 2.0, -1.0],
            vec![0.0, -1.0, 1.0],
        ];

        let bands = compute_band_structure(&laplacian, 100, 1e-10);

        // Connected graph has exactly one zero eigenvalue
        let near_zero_count = bands
            .eigenvalues
            .iter()
            .filter(|&&e| e.abs() < 1e-6)
            .count();
        assert_eq!(
            near_zero_count, 1,
            "Connected graph has exactly one zero eigenvalue"
        );
    }

    #[test]
    fn test_spectral_gap_positive_connected() {
        // Same connected graph
        let laplacian = vec![
            vec![1.0, -1.0, 0.0],
            vec![-1.0, 2.0, -1.0],
            vec![0.0, -1.0, 1.0],
        ];

        let bands = compute_band_structure(&laplacian, 100, 1e-10);

        assert!(
            bands.spectral_gap > 0.0,
            "Spectral gap > 0 for connected graph"
        );
    }

    #[test]
    fn test_density_of_states() {
        let eigenvalues = vec![0.0, 1.0, 1.0, 2.0, 3.0];
        let dos = density_of_states(&eigenvalues, 3);

        assert_eq!(dos.len(), 3, "Should have 3 bins");
        let total_count: usize = dos.iter().map(|(_, c)| c).sum();
        assert_eq!(
            total_count, 5,
            "Total count should equal number of eigenvalues"
        );
    }

    #[test]
    fn test_has_bandgap() {
        let bands = BandStructure {
            eigenvalues: vec![0.0, 0.1, 0.2, 1.5, 1.6, 1.7],
            spectral_gap: 0.1,
            bandgap: 1.3, // Gap between 0.2 and 1.5
            bandgap_location: 3,
        };

        assert!(has_bandgap(&bands, 1.0), "Should have bandgap > 1.0");
        assert!(!has_bandgap(&bands, 2.0), "Should not have bandgap > 2.0");
    }

    #[test]
    fn test_hexagonal_system() {
        let hex = hexagonal(3.0, 5.0);
        assert_eq!(
            hex.system,
            CrystalSystem::Hexagonal,
            "Hexagonal lattice classification"
        );
        assert_eq!(hex.atoms_per_cell, 2, "HCP has 2 atoms per cell");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l038__materials_crystallography.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__materials_crystallography.rs bytes=30262 sha256=49b13612ec8862c29f643222581c6e0fcbd53300073741a83a26addab3844ab0


#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CrystalSystem {
    Triclinic,
    Monoclinic,
    Orthorhombic,
    Tetragonal,
    Trigonal,
    Hexagonal,
    Cubic,
}

#[derive(Debug, Clone)]
pub struct CrystalLattice {
    pub basis: [[f64; 3]; 3],
    pub system: CrystalSystem,
    pub atoms_per_cell: usize,
    pub positions: Vec<[f64; 3]>,
}

impl CrystalLattice {
    pub fn new(basis: [[f64; 3]; 3], positions: Vec<[f64; 3]>) -> Self {
        let system = Self::classify_system(&basis);
        let atoms_per_cell = positions.len();
        Self {
            basis,
            system,
            atoms_per_cell,
            positions,
        }
    }

    pub fn classify_system(basis: &[[f64; 3]; 3]) -> CrystalSystem {
        let a = vec_norm(&basis[0]);
        let b = vec_norm(&basis[1]);
        let c = vec_norm(&basis[2]);

        let alpha = angle_deg(&basis[1], &basis[2]); // between b and c
        let beta = angle_deg(&basis[0], &basis[2]); // between a and c
        let gamma = angle_deg(&basis[0], &basis[1]); // between a and b

        let tol = 1e-6;
        let angle_tol = 0.1; // degrees

        let a_eq_b = (a - b).abs() < tol;
        let b_eq_c = (b - c).abs() < tol;
        let a_eq_c = (a - c).abs() < tol;

        let alpha_90 = (alpha - 90.0).abs() < angle_tol;
        let beta_90 = (beta - 90.0).abs() < angle_tol;
        let gamma_90 = (gamma - 90.0).abs() < angle_tol;
        let gamma_120 = (gamma - 120.0).abs() < angle_tol;

        if a_eq_b && b_eq_c && alpha_90 && beta_90 && gamma_90 {
            return CrystalSystem::Cubic;
        }

        if a_eq_b && !b_eq_c && alpha_90 && beta_90 && gamma_120 {
            return CrystalSystem::Hexagonal;
        }

        let alpha_eq_beta = (alpha - beta).abs() < angle_tol;
        let beta_eq_gamma = (beta - gamma).abs() < angle_tol;
        if a_eq_b && b_eq_c && alpha_eq_beta && beta_eq_gamma && !alpha_90 {
            return CrystalSystem::Trigonal;
        }

        if a_eq_b && !b_eq_c && alpha_90 && beta_90 && gamma_90 {
            return CrystalSystem::Tetragonal;
        }

        if !a_eq_b && !b_eq_c && !a_eq_c && alpha_90 && beta_90 && gamma_90 {
            return CrystalSystem::Orthorhombic;
        }

        if !a_eq_b && !b_eq_c && alpha_90 && gamma_90 && !beta_90 {
            return CrystalSystem::Monoclinic;
        }

        CrystalSystem::Triclinic
    }

    pub fn unit_cell_volume(&self) -> f64 {
        let cross = cross_product(&self.basis[1], &self.basis[2]);
        dot(&self.basis[0], &cross).abs()
    }

    pub fn reciprocal_lattice(&self) -> [[f64; 3]; 3] {
        let v = self.unit_cell_volume();
        let two_pi_over_v = 2.0 * std::f64::consts::PI / v;

        let b0 = scale_vec(
            two_pi_over_v,
            &cross_product(&self.basis[1], &self.basis[2]),
        );
        let b1 = scale_vec(
            two_pi_over_v,
            &cross_product(&self.basis[2], &self.basis[0]),
        );
        let b2 = scale_vec(
            two_pi_over_v,
            &cross_product(&self.basis[0], &self.basis[1]),
        );

        [b0, b1, b2]
    }

    pub fn lattice_point(&self, n1: i32, n2: i32, n3: i32) -> [f64; 3] {
        let mut r = [0.0; 3];
        for i in 0..3 {
            r[i] = (n1 as f64) * self.basis[0][i]
                + (n2 as f64) * self.basis[1][i]
                + (n3 as f64) * self.basis[2][i];
        }
        r
    }

    pub fn nearest_neighbor_distance(&self) -> f64 {
        self.basis
            .iter()
            .map(|v| vec_norm(v))
            .fold(f64::INFINITY, f64::min)
    }

    pub fn coordination_number(&self) -> usize {
        match (self.system, self.atoms_per_cell) {
            (CrystalSystem::Cubic, 1) => 6,      // Simple cubic
            (CrystalSystem::Cubic, 2) => 8,      // BCC
            (CrystalSystem::Cubic, 4) => 12,     // FCC
            (CrystalSystem::Hexagonal, 2) => 12, // HCP
            _ => {
                self.count_neighbors_within_radius(1.1 * self.nearest_neighbor_distance())
            }
        }
    }

    fn count_neighbors_within_radius(&self, radius: f64) -> usize {
        let r2 = radius * radius;
        let mut count = 0;

        for n1 in -2..=2 {
            for n2 in -2..=2 {
                for n3 in -2..=2 {
                    let base = self.lattice_point(n1, n2, n3);
                    for pos in &self.positions {
                        let r = [
                            base[0]
                                + pos[0] * self.basis[0][0]
                                + pos[1] * self.basis[1][0]
                                + pos[2] * self.basis[2][0],
                            base[1]
                                + pos[0] * self.basis[0][1]
                                + pos[1] * self.basis[1][1]
                                + pos[2] * self.basis[2][1],
                            base[2]
                                + pos[0] * self.basis[0][2]
                                + pos[1] * self.basis[1][2]
                                + pos[2] * self.basis[2][2],
                        ];
                        let dist2 = r[0] * r[0] + r[1] * r[1] + r[2] * r[2];
                        if dist2 > 1e-10 && dist2 <= r2 {
                            count += 1;
                        }
                    }
                }
            }
        }
        count
    }
}

#[derive(Debug, Clone)]
pub struct SymmetryOp {
    pub matrix: [[f64; 3]; 3],
    pub name: &'static str,
}

impl SymmetryOp {
    pub fn identity() -> Self {
        Self {
            matrix: [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]],
            name: "E",
        }
    }

    pub fn inversion() -> Self {
        Self {
            matrix: [[-1.0, 0.0, 0.0], [0.0, -1.0, 0.0], [0.0, 0.0, -1.0]],
            name: "i",
        }
    }

    pub fn rotation_z(angle_deg: f64) -> Self {
        let theta = angle_deg.to_radians();
        let c = theta.cos();
        let s = theta.sin();
        Self {
            matrix: [[c, -s, 0.0], [s, c, 0.0], [0.0, 0.0, 1.0]],
            name: "C_z",
        }
    }

    pub fn apply(&self, v: &[f64; 3]) -> [f64; 3] {
        mat_vec_mul(&self.matrix, v)
    }
}

pub fn compose(a: &SymmetryOp, b: &SymmetryOp) -> SymmetryOp {
    let matrix = mat_mul(&a.matrix, &b.matrix);
    SymmetryOp {
        matrix,
        name: "composed",
    }
}

pub fn is_symmetry_of(op: &SymmetryOp, lattice: &CrystalLattice, tol: f64) -> bool {
    for basis_vec in &lattice.basis {
        let transformed = op.apply(basis_vec);

        if !is_lattice_vector(&transformed, lattice, tol) {
            return false;
        }
    }
    true
}

fn is_lattice_vector(v: &[f64; 3], lattice: &CrystalLattice, tol: f64) -> bool {
    let recip = lattice.reciprocal_lattice();
    let two_pi = 2.0 * std::f64::consts::PI;

    for b in &recip {
        let n = dot(v, b) / two_pi;
        if (n - n.round()).abs() > tol {
            return false;
        }
    }
    true
}

pub fn point_group_order(lattice: &CrystalLattice) -> usize {
    let tol = 1e-6;
    let mut count = 0;

    if is_symmetry_of(&SymmetryOp::identity(), lattice, tol) {
        count += 1;
    }

    if is_symmetry_of(&SymmetryOp::inversion(), lattice, tol) {
        count += 1;
    }

    for angle in &[60.0, 90.0, 120.0, 180.0, 240.0, 270.0, 300.0] {
        if is_symmetry_of(&SymmetryOp::rotation_z(*angle), lattice, tol) {
            count += 1;
        }
    }

    count
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DislocationType {
    Edge,
    Screw,
    Mixed,
}

#[derive(Debug, Clone)]
pub struct Dislocation {
    pub position: [f64; 3],
    pub burgers_vector: [f64; 3],
    pub line_direction: [f64; 3],
    pub dislocation_type: DislocationType,
}

impl Dislocation {
    pub fn new(position: [f64; 3], burgers_vector: [f64; 3], line_direction: [f64; 3]) -> Self {
        let b_norm = vec_norm(&burgers_vector);
        let l_norm = vec_norm(&line_direction);

        let dislocation_type = if b_norm < 1e-10 || l_norm < 1e-10 {
            DislocationType::Mixed
        } else {
            let cos_angle = dot(&burgers_vector, &line_direction).abs() / (b_norm * l_norm);
            if cos_angle > 0.99 {
                DislocationType::Screw
            } else if cos_angle < 0.01 {
                DislocationType::Edge
            } else {
                DislocationType::Mixed
            }
        };

        let line_direction = if l_norm > 1e-10 {
            scale_vec(1.0 / l_norm, &line_direction)
        } else {
            [0.0, 0.0, 1.0]
        };

        Self {
            position,
            burgers_vector,
            line_direction,
            dislocation_type,
        }
    }

    pub fn burgers_magnitude(&self) -> f64 {
        vec_norm(&self.burgers_vector)
    }
}

pub fn monodromy_closure_failure(dislocations: &[Dislocation]) -> [f64; 3] {
    let mut sum = [0.0; 3];
    for d in dislocations {
        for i in 0..3 {
            sum[i] += d.burgers_vector[i];
        }
    }
    sum
}

pub fn strain_energy(
    dislocation: &Dislocation,
    shear_modulus: f64,
    core_radius: f64,
    outer_radius: f64,
) -> f64 {
    let b2 = dislocation.burgers_magnitude().powi(2);
    let ln_ratio = (outer_radius / core_radius).ln();
    let four_pi = 4.0 * std::f64::consts::PI;

    match dislocation.dislocation_type {
        DislocationType::Screw => shear_modulus * b2 / four_pi * ln_ratio,
        DislocationType::Edge => {
            let nu = 0.3; // Poisson ratio
            shear_modulus * b2 / (four_pi * (1.0 - nu)) * ln_ratio
        }
        DislocationType::Mixed => {
            let e_screw = shear_modulus * b2 / four_pi * ln_ratio;
            let nu = 0.3;
            let e_edge = shear_modulus * b2 / (four_pi * (1.0 - nu)) * ln_ratio;
            (e_screw + e_edge) / 2.0
        }
    }
}

pub fn peach_koehler_force(dislocation: &Dislocation, stress_tensor: &[[f64; 3]; 3]) -> [f64; 3] {
    let sigma_b = mat_vec_mul(stress_tensor, &dislocation.burgers_vector);
    cross_product(&sigma_b, &dislocation.line_direction)
}

pub struct StressTensor {
    pub components: [[f64; 3]; 3],
}

impl StressTensor {
    pub fn new(components: [[f64; 3]; 3]) -> Self {
        let mut sym = [[0.0; 3]; 3];
        for i in 0..3 {
            for j in 0..3 {
                sym[i][j] = (components[i][j] + components[j][i]) / 2.0;
            }
        }
        Self { components: sym }
    }

    pub fn trace(&self) -> f64 {
        self.components[0][0] + self.components[1][1] + self.components[2][2]
    }
}

pub fn von_mises_stress(stress: &StressTensor) -> f64 {
    let s = &stress.components;
    let s11 = s[0][0];
    let s22 = s[1][1];
    let s33 = s[2][2];
    let s12 = s[0][1];
    let s23 = s[1][2];
    let s13 = s[0][2];

    let diff_sq = (s11 - s22).powi(2) + (s22 - s33).powi(2) + (s33 - s11).powi(2);
    let shear_sq = s12.powi(2) + s23.powi(2) + s13.powi(2);

    (0.5 * diff_sq + 3.0 * shear_sq).sqrt()
}

pub fn hydrostatic_pressure(stress: &StressTensor) -> f64 {
    stress.trace() / 3.0
}

pub fn is_yielding(stress: &StressTensor, yield_strength: f64) -> bool {
    von_mises_stress(stress) > yield_strength
}

pub fn principal_stresses(stress: &StressTensor) -> [f64; 3] {
    let s = &stress.components;

    let i1 = stress.trace();
    let i2 = s[0][0] * s[1][1] + s[1][1] * s[2][2] + s[2][2] * s[0][0]
        - s[0][1].powi(2)
        - s[1][2].powi(2)
        - s[0][2].powi(2);
    let i3 = s[0][0] * s[1][1] * s[2][2] + 2.0 * s[0][1] * s[1][2] * s[0][2]
        - s[0][0] * s[1][2].powi(2)
        - s[1][1] * s[0][2].powi(2)
        - s[2][2] * s[0][1].powi(2);

    let p = i2 - i1.powi(2) / 3.0;
    let q = 2.0 * i1.powi(3) / 27.0 - i1 * i2 / 3.0 + i3;

    let eigenvalues = if p.abs() < 1e-15 {
        let root = i1 / 3.0;
        [root, root, root]
    } else {
        let discriminant = (q / 2.0).powi(2) + (p / 3.0).powi(3);

        if discriminant < -1e-15 {
            let m = 2.0 * (-p / 3.0).sqrt();
            let theta = (3.0 * q / (p * m)).acos() / 3.0;
            let shift = i1 / 3.0;

            let l1 = m * theta.cos() + shift;
            let l2 = m * (theta - 2.0 * std::f64::consts::PI / 3.0).cos() + shift;
            let l3 = m * (theta + 2.0 * std::f64::consts::PI / 3.0).cos() + shift;
            [l1, l2, l3]
        } else {
            let sqrt_d = discriminant.sqrt();
            let u = (-q / 2.0 + sqrt_d).cbrt();
            let v = (-q / 2.0 - sqrt_d).cbrt();
            let l1 = u + v + i1 / 3.0;
            [l1, l1, l1]
        }
    };

    let mut result = eigenvalues;
    result.sort_by(|a, b| b.partial_cmp(a).unwrap_or(std::cmp::Ordering::Equal));
    result
}

pub struct BandStructure {
    pub eigenvalues: Vec<f64>,
    pub spectral_gap: f64,
    pub bandgap: f64,
    pub bandgap_location: usize,
}

pub fn crystal_graph_laplacian(lattice: &CrystalLattice, supercell_size: usize) -> Vec<Vec<f64>> {
    let n_cells = supercell_size.pow(3);
    let n_atoms = n_cells * lattice.atoms_per_cell.max(1);

    let atom_index = |cx: usize, cy: usize, cz: usize, a: usize| -> usize {
        ((cz * supercell_size + cy) * supercell_size + cx) * lattice.atoms_per_cell.max(1) + a
    };

    let mut adj = vec![vec![0.0; n_atoms]; n_atoms];

    let nn_dist = lattice.nearest_neighbor_distance() * 1.1;
    let nn_dist2 = nn_dist * nn_dist;

    for cz1 in 0..supercell_size {
        for cy1 in 0..supercell_size {
            for cx1 in 0..supercell_size {
                for a1 in 0..lattice.atoms_per_cell.max(1) {
                    let i = atom_index(cx1, cy1, cz1, a1);

                    let pos1 = if lattice.atoms_per_cell > 0 && a1 < lattice.positions.len() {
                        lattice.positions[a1]
                    } else {
                        [0.0, 0.0, 0.0]
                    };
                    let r1 = [
                        (cx1 as f64) * lattice.basis[0][0] + pos1[0],
                        (cy1 as f64) * lattice.basis[1][1] + pos1[1],
                        (cz1 as f64) * lattice.basis[2][2] + pos1[2],
                    ];

                    for dz in 0..=1 {
                        for dy in 0..=1 {
                            for dx in 0..=1 {
                                let cx2 = (cx1 + dx) % supercell_size;
                                let cy2 = (cy1 + dy) % supercell_size;
                                let cz2 = (cz1 + dz) % supercell_size;

                                for a2 in 0..lattice.atoms_per_cell.max(1) {
                                    let j = atom_index(cx2, cy2, cz2, a2);
                                    if i >= j {
                                        continue;
                                    }

                                    let pos2 = if lattice.atoms_per_cell > 0
                                        && a2 < lattice.positions.len()
                                    {
                                        lattice.positions[a2]
                                    } else {
                                        [0.0, 0.0, 0.0]
                                    };
                                    let r2 = [
                                        ((cx1 + dx) as f64) * lattice.basis[0][0] + pos2[0],
                                        ((cy1 + dy) as f64) * lattice.basis[1][1] + pos2[1],
                                        ((cz1 + dz) as f64) * lattice.basis[2][2] + pos2[2],
                                    ];

                                    let dist2 = (r1[0] - r2[0]).powi(2)
                                        + (r1[1] - r2[1]).powi(2)
                                        + (r1[2] - r2[2]).powi(2);

                                    if dist2 > 1e-10 && dist2 <= nn_dist2 {
                                        adj[i][j] = 1.0;
                                        adj[j][i] = 1.0;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    let mut laplacian = vec![vec![0.0; n_atoms]; n_atoms];
    for i in 0..n_atoms {
        let degree: f64 = adj[i].iter().sum();
        laplacian[i][i] = degree;
        for j in 0..n_atoms {
            laplacian[i][j] -= adj[i][j];
        }
    }

    laplacian
}

pub fn compute_band_structure(laplacian: &[Vec<f64>], max_iter: usize, tol: f64) -> BandStructure {
    let n = laplacian.len();
    if n == 0 {
        return BandStructure {
            eigenvalues: vec![],
            spectral_gap: 0.0,
            bandgap: 0.0,
            bandgap_location: 0,
        };
    }

    let mut a: Vec<Vec<f64>> = laplacian.to_vec();

    for _ in 0..max_iter {
        let mut max_off = 0.0;
        let mut p = 0;
        let mut q = 1;

        for i in 0..n {
            for j in (i + 1)..n {
                if a[i][j].abs() > max_off {
                    max_off = a[i][j].abs();
                    p = i;
                    q = j;
                }
            }
        }

        if max_off < tol {
            break;
        }

        let theta = if (a[q][q] - a[p][p]).abs() < 1e-15 {
            std::f64::consts::PI / 4.0
        } else {
            0.5 * (2.0 * a[p][q] / (a[q][q] - a[p][p])).atan()
        };

        let c = theta.cos();
        let s = theta.sin();

        let app = a[p][p];
        let aqq = a[q][q];
        let apq = a[p][q];

        a[p][p] = c * c * app - 2.0 * c * s * apq + s * s * aqq;
        a[q][q] = s * s * app + 2.0 * c * s * apq + c * c * aqq;
        a[p][q] = 0.0;
        a[q][p] = 0.0;

        for i in 0..n {
            if i != p && i != q {
                let aip = a[i][p];
                let aiq = a[i][q];
                a[i][p] = c * aip - s * aiq;
                a[p][i] = a[i][p];
                a[i][q] = s * aip + c * aiq;
                a[q][i] = a[i][q];
            }
        }
    }

    let mut eigenvalues: Vec<f64> = (0..n).map(|i| a[i][i]).collect();
    eigenvalues.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));

    let spectral_gap = eigenvalues
        .iter()
        .copied()
        .find(|&e| e > tol)
        .unwrap_or(0.0);

    let mut bandgap = 0.0;
    let mut bandgap_location = 0;

    for i in 1..eigenvalues.len() {
        let gap = eigenvalues[i] - eigenvalues[i - 1];
        if gap > bandgap {
            bandgap = gap;
            bandgap_location = i;
        }
    }

    BandStructure {
        eigenvalues,
        spectral_gap,
        bandgap,
        bandgap_location,
    }
}

pub fn has_bandgap(bands: &BandStructure, min_gap: f64) -> bool {
    bands.bandgap > min_gap
}

pub fn density_of_states(eigenvalues: &[f64], bins: usize) -> Vec<(f64, usize)> {
    if eigenvalues.is_empty() || bins == 0 {
        return vec![];
    }

    let min_e = eigenvalues.iter().copied().fold(f64::INFINITY, f64::min);
    let max_e = eigenvalues
        .iter()
        .copied()
        .fold(f64::NEG_INFINITY, f64::max);

    if (max_e - min_e).abs() < 1e-10 {
        return vec![(min_e, eigenvalues.len())];
    }

    let bin_width = (max_e - min_e) / (bins as f64);
    let mut counts = vec![0usize; bins];

    for &e in eigenvalues {
        let bin = ((e - min_e) / bin_width).floor() as usize;
        let bin = bin.min(bins - 1);
        counts[bin] += 1;
    }

    (0..bins)
        .map(|i| {
            let center = min_e + (i as f64 + 0.5) * bin_width;
            (center, counts[i])
        })
        .collect()
}

pub fn simple_cubic(a: f64) -> CrystalLattice {
    CrystalLattice::new(
        [[a, 0.0, 0.0], [0.0, a, 0.0], [0.0, 0.0, a]],
        vec![[0.0, 0.0, 0.0]],
    )
}

pub fn body_centered_cubic(a: f64) -> CrystalLattice {
    CrystalLattice::new(
        [[a, 0.0, 0.0], [0.0, a, 0.0], [0.0, 0.0, a]],
        vec![[0.0, 0.0, 0.0], [0.5, 0.5, 0.5]],
    )
}

pub fn face_centered_cubic(a: f64) -> CrystalLattice {
    CrystalLattice::new(
        [[a, 0.0, 0.0], [0.0, a, 0.0], [0.0, 0.0, a]],
        vec![
            [0.0, 0.0, 0.0],
            [0.5, 0.5, 0.0],
            [0.5, 0.0, 0.5],
            [0.0, 0.5, 0.5],
        ],
    )
}

pub fn hexagonal(a: f64, c: f64) -> CrystalLattice {
    let sqrt3_2 = 3.0_f64.sqrt() / 2.0;
    CrystalLattice::new(
        [[a, 0.0, 0.0], [-a / 2.0, a * sqrt3_2, 0.0], [0.0, 0.0, c]],
        vec![[0.0, 0.0, 0.0], [1.0 / 3.0, 1.0 / 3.0, 0.5]],
    )
}

fn dot(a: &[f64; 3], b: &[f64; 3]) -> f64 {
    a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
}

fn cross_product(a: &[f64; 3], b: &[f64; 3]) -> [f64; 3] {
    [
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    ]
}

fn vec_norm(v: &[f64; 3]) -> f64 {
    (v[0] * v[0] + v[1] * v[1] + v[2] * v[2]).sqrt()
}

fn scale_vec(s: f64, v: &[f64; 3]) -> [f64; 3] {
    [s * v[0], s * v[1], s * v[2]]
}

fn angle_deg(a: &[f64; 3], b: &[f64; 3]) -> f64 {
    let na = vec_norm(a);
    let nb = vec_norm(b);
    if na < 1e-10 || nb < 1e-10 {
        return 0.0;
    }
    let cos_theta = (dot(a, b) / (na * nb)).clamp(-1.0, 1.0);
    cos_theta.acos().to_degrees()
}

fn mat_vec_mul(m: &[[f64; 3]; 3], v: &[f64; 3]) -> [f64; 3] {
    [
        m[0][0] * v[0] + m[0][1] * v[1] + m[0][2] * v[2],
        m[1][0] * v[0] + m[1][1] * v[1] + m[1][2] * v[2],
        m[2][0] * v[0] + m[2][1] * v[1] + m[2][2] * v[2],
    ]
}

fn mat_mul(a: &[[f64; 3]; 3], b: &[[f64; 3]; 3]) -> [[f64; 3]; 3] {
    let mut c = [[0.0; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            c[i][j] = a[i][0] * b[0][j] + a[i][1] * b[1][j] + a[i][2] * b[2][j];
        }
    }
    c
}

#[cfg(test)]
mod tests {
    use super::*;

    const TOL: f64 = 1e-10;

    #[test]
    fn test_simple_cubic_volume() {
        let a = 3.5;
        let sc = simple_cubic(a);
        let vol = sc.unit_cell_volume();
        assert!((vol - a.powi(3)).abs() < TOL, "Simple cubic volume = a^3");
    }

    #[test]
    fn test_fcc_atoms_per_cell() {
        let fcc = face_centered_cubic(4.0);
        assert_eq!(
            fcc.atoms_per_cell, 4,
            "FCC has 4 atoms per conventional cell"
        );
    }

    #[test]
    fn test_bcc_atoms_per_cell() {
        let bcc = body_centered_cubic(3.0);
        assert_eq!(
            bcc.atoms_per_cell, 2,
            "BCC has 2 atoms per conventional cell"
        );
    }

    #[test]
    fn test_cubic_system_classification() {
        let sc = simple_cubic(2.0);
        assert_eq!(
            sc.system,
            CrystalSystem::Cubic,
            "Simple cubic is Cubic system"
        );

        let fcc = face_centered_cubic(4.0);
        assert_eq!(fcc.system, CrystalSystem::Cubic, "FCC is Cubic system");
    }

    #[test]
    fn test_reciprocal_lattice_cubic() {
        let a = 2.0;
        let sc = simple_cubic(a);
        let recip = sc.reciprocal_lattice();

        let expected = 2.0 * std::f64::consts::PI / a;
        assert!((recip[0][0] - expected).abs() < TOL);
        assert!((recip[1][1] - expected).abs() < TOL);
        assert!((recip[2][2] - expected).abs() < TOL);
        assert!(recip[0][1].abs() < TOL); // Off-diagonal should be zero
    }

    #[test]
    fn test_lattice_point() {
        let sc = simple_cubic(2.0);
        let pt = sc.lattice_point(1, 2, 3);
        assert!((pt[0] - 2.0).abs() < TOL);
        assert!((pt[1] - 4.0).abs() < TOL);
        assert!((pt[2] - 6.0).abs() < TOL);
    }

    #[test]
    fn test_identity_is_symmetry() {
        let sc = simple_cubic(2.0);
        let id = SymmetryOp::identity();
        assert!(
            is_symmetry_of(&id, &sc, 1e-6),
            "Identity is always a symmetry"
        );
    }

    #[test]
    fn test_symmetry_composition() {
        let r90 = SymmetryOp::rotation_z(90.0);
        let r180 = compose(&r90, &r90);
        let v = [1.0, 0.0, 0.0];
        let result = r180.apply(&v);
        assert!(
            (result[0] - (-1.0)).abs() < 1e-10,
            "180 rotation of x gives -x"
        );
        assert!(result[1].abs() < 1e-10);
    }

    #[test]
    fn test_edge_dislocation_classification() {
        let d = Dislocation::new(
            [0.0, 0.0, 0.0],
            [1.0, 0.0, 0.0], // b along x
            [0.0, 0.0, 1.0], // line along z
        );
        assert_eq!(
            d.dislocation_type,
            DislocationType::Edge,
            "b perp to line = edge"
        );
    }

    #[test]
    fn test_screw_dislocation_classification() {
        let d = Dislocation::new(
            [0.0, 0.0, 0.0],
            [0.0, 0.0, 2.5], // b along z
            [0.0, 0.0, 1.0], // line along z
        );
        assert_eq!(
            d.dislocation_type,
            DislocationType::Screw,
            "b parallel to line = screw"
        );
    }

    #[test]
    fn test_monodromy_balanced_pair() {
        let d1 = Dislocation::new([0.0, 0.0, 0.0], [1.0, 0.0, 0.0], [0.0, 0.0, 1.0]);
        let d2 = Dislocation::new([5.0, 0.0, 0.0], [-1.0, 0.0, 0.0], [0.0, 0.0, 1.0]);

        let net = monodromy_closure_failure(&[d1, d2]);
        assert!(vec_norm(&net) < TOL, "Balanced pair has zero net monodromy");
    }

    #[test]
    fn test_strain_energy_positive() {
        let d = Dislocation::new(
            [0.0, 0.0, 0.0],
            [2.5e-10, 0.0, 0.0], // Burgers vector ~ 2.5 Angstrom
            [0.0, 0.0, 1.0],
        );
        let mu = 80e9; // Shear modulus ~ 80 GPa
        let r0 = 1e-10; // Core radius
        let r = 1e-6; // Outer radius

        let e = strain_energy(&d, mu, r0, r);
        assert!(
            e > 0.0,
            "Strain energy must be positive for nonzero Burgers vector"
        );
    }

    #[test]
    fn test_von_mises_uniaxial() {
        let stress = StressTensor::new([[100.0, 0.0, 0.0], [0.0, 0.0, 0.0], [0.0, 0.0, 0.0]]);
        let vm = von_mises_stress(&stress);
        assert!(
            (vm - 100.0).abs() < TOL,
            "Von Mises for uniaxial = sigma_11"
        );
    }

    #[test]
    fn test_hydrostatic_pressure() {
        let p = 50.0;
        let stress = StressTensor::new([[p, 0.0, 0.0], [0.0, p, 0.0], [0.0, 0.0, p]]);
        let h = hydrostatic_pressure(&stress);
        assert!((h - p).abs() < TOL, "Hydrostatic pressure = trace/3");
    }

    #[test]
    fn test_yielding_above_threshold() {
        let stress = StressTensor::new([[300.0, 0.0, 0.0], [0.0, 0.0, 0.0], [0.0, 0.0, 0.0]]);
        assert!(
            is_yielding(&stress, 200.0),
            "Should yield when vm > yield strength"
        );
        assert!(
            !is_yielding(&stress, 400.0),
            "Should not yield when vm < yield strength"
        );
    }

    #[test]
    fn test_principal_stresses_diagonal() {
        let stress = StressTensor::new([[100.0, 0.0, 0.0], [0.0, 50.0, 0.0], [0.0, 0.0, 25.0]]);
        let principal = principal_stresses(&stress);
        assert!((principal[0] - 100.0).abs() < 1.0);
        assert!((principal[1] - 50.0).abs() < 1.0);
        assert!((principal[2] - 25.0).abs() < 1.0);
    }

    #[test]
    fn test_connected_graph_one_zero_eigenvalue() {
        let laplacian = vec![
            vec![1.0, -1.0, 0.0],
            vec![-1.0, 2.0, -1.0],
            vec![0.0, -1.0, 1.0],
        ];

        let bands = compute_band_structure(&laplacian, 100, 1e-10);

        let near_zero_count = bands
            .eigenvalues
            .iter()
            .filter(|&&e| e.abs() < 1e-6)
            .count();
        assert_eq!(
            near_zero_count, 1,
            "Connected graph has exactly one zero eigenvalue"
        );
    }

    #[test]
    fn test_spectral_gap_positive_connected() {
        let laplacian = vec![
            vec![1.0, -1.0, 0.0],
            vec![-1.0, 2.0, -1.0],
            vec![0.0, -1.0, 1.0],
        ];

        let bands = compute_band_structure(&laplacian, 100, 1e-10);

        assert!(
            bands.spectral_gap > 0.0,
            "Spectral gap > 0 for connected graph"
        );
    }

    #[test]
    fn test_density_of_states() {
        let eigenvalues = vec![0.0, 1.0, 1.0, 2.0, 3.0];
        let dos = density_of_states(&eigenvalues, 3);

        assert_eq!(dos.len(), 3, "Should have 3 bins");
        let total_count: usize = dos.iter().map(|(_, c)| c).sum();
        assert_eq!(
            total_count, 5,
            "Total count should equal number of eigenvalues"
        );
    }

    #[test]
    fn test_has_bandgap() {
        let bands = BandStructure {
            eigenvalues: vec![0.0, 0.1, 0.2, 1.5, 1.6, 1.7],
            spectral_gap: 0.1,
            bandgap: 1.3, // Gap between 0.2 and 1.5
            bandgap_location: 3,
        };

        assert!(has_bandgap(&bands, 1.0), "Should have bandgap > 1.0");
        assert!(!has_bandgap(&bands, 2.0), "Should not have bandgap > 2.0");
    }

    #[test]
    fn test_hexagonal_system() {
        let hex = hexagonal(3.0, 5.0);
        assert_eq!(
            hex.system,
            CrystalSystem::Hexagonal,
            "Hexagonal lattice classification"
        );
        assert_eq!(hex.atoms_per_cell, 2, "HCP has 2 atoms per cell");
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__materials_crystallography.rs
