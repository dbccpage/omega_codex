

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CobordismManifold {
    pub genus: usize,
    pub boundary_in: usize,
    pub boundary_out: usize,
    pub euler_characteristic: i32,
}

impl CobordismManifold {
    pub fn new(genus: usize, boundary_in: usize, boundary_out: usize) -> Self {
        let euler_characteristic =
            2 - 2 * (genus as i32) - (boundary_in as i32) - (boundary_out as i32);
        Self {
            genus,
            boundary_in,
            boundary_out,
            euler_characteristic,
        }
    }

    pub fn compose(self, other: Self) -> Option<Self> {
        if self.boundary_out != other.boundary_in {
            return None;
        }
        Some(Self::new(
            self.genus + other.genus,
            self.boundary_in,
            other.boundary_out,
        ))
    }

    pub fn is_closed(&self) -> bool {
        self.boundary_in == 0 && self.boundary_out == 0
    }

    pub fn topological_complexity(&self) -> usize {
        2 * self.genus + self.boundary_in + self.boundary_out
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SecondaryStructure {
    Coil,
    AlphaHelix,
    BetaSheet,
    BetaTurn,
    Disulfide,
}

impl SecondaryStructure {
    fn genus_contribution(&self) -> usize {
        match self {
            SecondaryStructure::Disulfide => 1,
            _ => 0,
        }
    }
}

#[derive(Debug, Clone)]
pub struct ProteinFoldState {
    pub residues: Vec<SecondaryStructure>,
    pub contact_map: Vec<(usize, usize)>,
    pub total_cobordism: CobordismManifold,
}

impl ProteinFoldState {
    pub fn from_sequence(residues: &[SecondaryStructure]) -> Self {
        let total_genus: usize = residues.iter().map(|r| r.genus_contribution()).sum();

        let total_cobordism = CobordismManifold::new(total_genus, 1, 1);

        Self {
            residues: residues.to_vec(),
            contact_map: Vec::new(),
            total_cobordism,
        }
    }

    pub fn add_contact(mut self, i: usize, j: usize) -> Self {
        if i >= self.residues.len() || j >= self.residues.len() {
            return self;
        }

        self.contact_map.push((i, j));

        let seq_dist = if i > j { i - j } else { j - i };
        if seq_dist > 4 {
            self.total_cobordism = CobordismManifold::new(
                self.total_cobordism.genus + 1,
                self.total_cobordism.boundary_in,
                self.total_cobordism.boundary_out,
            );
        }

        self
    }

    pub fn folding_energy(&self) -> f64 {
        let contact_energy = -(self.contact_map.len() as f64);
        let genus_penalty = 2.0 * (self.total_cobordism.genus as f64);
        contact_energy + genus_penalty
    }

    pub fn genus(&self) -> usize {
        self.total_cobordism.genus
    }

    pub fn is_native(&self, min_contacts: usize) -> bool {
        let genus_threshold = 5; // Reasonable biological limit
        self.contact_map.len() >= min_contacts && self.total_cobordism.genus <= genus_threshold
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignedCircuit {
    pub positive: Vec<usize>,
    pub negative: Vec<usize>,
}

impl SignedCircuit {
    pub fn new(positive: Vec<usize>, negative: Vec<usize>) -> Self {
        Self { positive, negative }
    }

    pub fn size(&self) -> usize {
        self.positive.len() + self.negative.len()
    }

    pub fn is_balanced(&self) -> bool {
        let diff = if self.positive.len() > self.negative.len() {
            self.positive.len() - self.negative.len()
        } else {
            self.negative.len() - self.positive.len()
        };
        diff <= 1
    }

    fn contains(&self, elem: usize) -> bool {
        self.positive.contains(&elem) || self.negative.contains(&elem)
    }

    fn sign_of(&self, elem: usize) -> i8 {
        if self.positive.contains(&elem) {
            1
        } else if self.negative.contains(&elem) {
            -1
        } else {
            0
        }
    }
}

#[derive(Debug, Clone)]
pub struct OrientedMatroid {
    pub elements: usize,
    pub circuits: Vec<SignedCircuit>,
}

impl OrientedMatroid {
    pub fn new(elements: usize, circuits: Vec<SignedCircuit>) -> Self {
        Self { elements, circuits }
    }

    pub fn rank(&self) -> usize {
        if self.circuits.is_empty() {
            return self.elements;
        }
        let reduction = self.circuits.len().min(self.elements);
        self.elements.saturating_sub(reduction)
    }

    pub fn is_balanced(&self) -> bool {
        self.circuits.iter().all(|c| c.is_balanced())
    }

    pub fn flux_feasibility(&self) -> f64 {
        if self.circuits.is_empty() {
            return 1.0;
        }
        let balanced_count = self.circuits.iter().filter(|c| c.is_balanced()).count();
        (balanced_count as f64) / (self.circuits.len() as f64)
    }

    pub fn circuit_elimination(
        c1: &SignedCircuit,
        c2: &SignedCircuit,
        eliminate: usize,
    ) -> Option<SignedCircuit> {
        let sign1 = c1.sign_of(eliminate);
        let sign2 = c2.sign_of(eliminate);

        if sign1 == 0 || sign2 == 0 || sign1 == sign2 {
            return None;
        }

        let mut new_positive = Vec::new();
        let mut new_negative = Vec::new();

        for &e in &c1.positive {
            if e != eliminate && !new_positive.contains(&e) && !new_negative.contains(&e) {
                new_positive.push(e);
            }
        }
        for &e in &c1.negative {
            if e != eliminate && !new_positive.contains(&e) && !new_negative.contains(&e) {
                new_negative.push(e);
            }
        }

        for &e in &c2.positive {
            if e != eliminate && !c1.contains(e) {
                if !new_positive.contains(&e) {
                    new_positive.push(e);
                }
            }
        }
        for &e in &c2.negative {
            if e != eliminate && !c1.contains(e) {
                if !new_negative.contains(&e) {
                    new_negative.push(e);
                }
            }
        }

        if new_positive.is_empty() && new_negative.is_empty() {
            return None;
        }

        Some(SignedCircuit::new(new_positive, new_negative))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CellPhase {
    G1Growth,
    SSynthesis,
    G2Preparation,
    MMitosis,
    G0Quiescent,
    Apoptosis,
}

#[derive(Debug, Clone)]
pub struct AutopoieticCell {
    pub phase: CellPhase,
    pub membrane_integrity: f64,
    pub metabolic_flux: f64,
    pub h1_obstruction: f64,
    pub energy_atp: f64,
    pub cycle_count: u32,
}

impl AutopoieticCell {
    const H1_DEATH_THRESHOLD: f64 = 0.5;

    const MIN_MEMBRANE: f64 = 0.1;

    pub fn new() -> Self {
        Self {
            phase: CellPhase::G1Growth,
            membrane_integrity: 1.0,
            metabolic_flux: 1.0,
            h1_obstruction: 0.0,
            energy_atp: 1.0,
            cycle_count: 0,
        }
    }

    pub fn step(&mut self) {
        if self.h1_death_check() {
            self.phase = CellPhase::Apoptosis;
            return;
        }

        if self.membrane_integrity < Self::MIN_MEMBRANE {
            self.phase = CellPhase::Apoptosis;
            return;
        }

        self.phase = match self.phase {
            CellPhase::G1Growth => CellPhase::SSynthesis,
            CellPhase::SSynthesis => CellPhase::G2Preparation,
            CellPhase::G2Preparation => CellPhase::MMitosis,
            CellPhase::MMitosis => {
                self.cycle_count += 1;
                CellPhase::G1Growth
            }
            CellPhase::G0Quiescent => CellPhase::G0Quiescent, // Stays quiescent
            CellPhase::Apoptosis => CellPhase::Apoptosis,     // Terminal
        };

        self.energy_atp = (self.energy_atp - 0.05).max(0.0);
    }

    pub fn is_alive(&self) -> bool {
        self.membrane_integrity > 0.0 && self.phase != CellPhase::Apoptosis
    }

    pub fn apply_stress(&mut self, stress: f64) {
        self.membrane_integrity = (self.membrane_integrity - stress * 0.3).max(0.0);

        if stress > 0.5 {
            self.h1_obstruction += stress * 0.2;
        }

        self.h1_obstruction = self.compute_h1();
    }

    pub fn h1_death_check(&self) -> bool {
        self.h1_obstruction > Self::H1_DEATH_THRESHOLD
    }

    pub fn compute_h1(&self) -> f64 {
        let flux_sign = if self.metabolic_flux >= 0.0 {
            1.0
        } else {
            -1.0
        };
        let h1 = 1.0 - self.membrane_integrity * flux_sign;
        h1.max(0.0) // H^1 is non-negative
    }
}

impl Default for AutopoieticCell {
    fn default() -> Self {
        Self::new()
    }
}

pub fn cobordism_category_composition_count(manifolds: &[CobordismManifold]) -> usize {
    if manifolds.len() < 2 {
        return 0;
    }

    manifolds
        .windows(2)
        .filter(|pair| pair[0].boundary_out == pair[1].boundary_in)
        .count()
}

pub fn protein_fold_trajectory(
    initial: &[SecondaryStructure],
    contacts: &[(usize, usize)],
) -> Vec<f64> {
    let mut energies = Vec::with_capacity(contacts.len() + 1);

    let mut state = ProteinFoldState::from_sequence(initial);
    energies.push(state.folding_energy());

    for &(i, j) in contacts {
        state = state.add_contact(i, j);
        energies.push(state.folding_energy());
    }

    energies
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_cobordism_euler_characteristic_sphere() {
        let sphere = CobordismManifold::new(0, 0, 0);
        assert_eq!(sphere.euler_characteristic, 2);
        assert!(sphere.is_closed());
    }

    #[test]
    fn test_cobordism_euler_characteristic_torus() {
        let torus = CobordismManifold::new(1, 0, 0);
        assert_eq!(torus.euler_characteristic, 0);
        assert!(torus.is_closed());
    }

    #[test]
    fn test_cobordism_euler_characteristic_with_boundary() {
        let cylinder = CobordismManifold::new(0, 1, 1);
        assert_eq!(cylinder.euler_characteristic, 0);
        assert!(!cylinder.is_closed());
    }

    #[test]
    fn test_cobordism_euler_characteristic_disk() {
        let disk = CobordismManifold::new(0, 1, 0);
        assert_eq!(disk.euler_characteristic, 1);
    }

    #[test]
    fn test_cobordism_composition_gluing() {
        let cyl1 = CobordismManifold::new(0, 1, 1);
        let cyl2 = CobordismManifold::new(0, 1, 1);

        let composed = cyl1.compose(cyl2);
        assert!(composed.is_some());

        let result = composed.unwrap();
        assert_eq!(result.genus, 0);
        assert_eq!(result.boundary_in, 1);
        assert_eq!(result.boundary_out, 1);
    }

    #[test]
    fn test_cobordism_composition_mismatch() {
        let m1 = CobordismManifold::new(0, 1, 2);
        let m2 = CobordismManifold::new(0, 3, 1);

        assert!(m1.compose(m2).is_none());
    }

    #[test]
    fn test_cobordism_composition_associativity() {
        let a = CobordismManifold::new(1, 1, 2);
        let b = CobordismManifold::new(0, 2, 2);
        let c = CobordismManifold::new(1, 2, 1);

        let ab = a.compose(b).unwrap();
        let ab_c = ab.compose(c).unwrap();

        let bc = b.compose(c).unwrap();
        let a_bc = a.compose(bc).unwrap();

        assert_eq!(ab_c.genus, a_bc.genus);
        assert_eq!(ab_c.boundary_in, a_bc.boundary_in);
        assert_eq!(ab_c.boundary_out, a_bc.boundary_out);
        assert_eq!(ab_c.euler_characteristic, a_bc.euler_characteristic);
    }

    #[test]
    fn test_cobordism_topological_complexity() {
        let m = CobordismManifold::new(2, 1, 3);
        assert_eq!(m.topological_complexity(), 8);
    }

    #[test]
    fn test_closed_manifold_detection() {
        assert!(CobordismManifold::new(0, 0, 0).is_closed()); // sphere
        assert!(CobordismManifold::new(1, 0, 0).is_closed()); // torus
        assert!(CobordismManifold::new(2, 0, 0).is_closed()); // double torus

        assert!(!CobordismManifold::new(0, 1, 0).is_closed()); // disk
        assert!(!CobordismManifold::new(0, 0, 1).is_closed()); // disk
        assert!(!CobordismManifold::new(0, 1, 1).is_closed()); // cylinder
    }

    #[test]
    fn test_protein_fold_energy_decreases_with_contacts() {
        let seq = vec![
            SecondaryStructure::Coil,
            SecondaryStructure::AlphaHelix,
            SecondaryStructure::Coil,
            SecondaryStructure::BetaSheet,
            SecondaryStructure::Coil,
        ];

        let state0 = ProteinFoldState::from_sequence(&seq);
        let e0 = state0.folding_energy();

        let state1 = state0.add_contact(0, 2);
        let e1 = state1.folding_energy();

        assert!(e1 < e0, "Energy should decrease with contacts");
    }

    #[test]
    fn test_protein_genus_increases_with_disulfide() {
        let seq_no_disulfide = vec![
            SecondaryStructure::Coil,
            SecondaryStructure::AlphaHelix,
            SecondaryStructure::Coil,
        ];

        let seq_with_disulfide = vec![
            SecondaryStructure::Coil,
            SecondaryStructure::Disulfide,
            SecondaryStructure::Coil,
        ];

        let state1 = ProteinFoldState::from_sequence(&seq_no_disulfide);
        let state2 = ProteinFoldState::from_sequence(&seq_with_disulfide);

        assert_eq!(state1.genus(), 0);
        assert_eq!(state2.genus(), 1);
    }

    #[test]
    fn test_protein_long_range_contact_adds_genus() {
        let seq = vec![SecondaryStructure::Coil; 10];

        let state = ProteinFoldState::from_sequence(&seq);
        assert_eq!(state.genus(), 0);

        let state = state.add_contact(0, 8);
        assert_eq!(state.genus(), 1);
    }

    #[test]
    fn test_protein_is_native() {
        let seq = vec![SecondaryStructure::Coil; 10];

        let state = ProteinFoldState::from_sequence(&seq)
            .add_contact(0, 2)
            .add_contact(1, 3)
            .add_contact(2, 4);

        assert!(state.is_native(3));
        assert!(!state.is_native(5));
    }

    #[test]
    fn test_protein_fold_trajectory() {
        let seq = vec![SecondaryStructure::Coil; 6];
        let contacts = vec![(0, 2), (1, 3), (2, 4)];

        let trajectory = protein_fold_trajectory(&seq, &contacts);

        assert_eq!(trajectory.len(), 4);

        for i in 1..trajectory.len() {
            assert!(
                trajectory[i] <= trajectory[i - 1],
                "Energy should not increase"
            );
        }
    }

    #[test]
    fn test_oriented_matroid_rank() {
        let c1 = SignedCircuit::new(vec![0, 1], vec![2]);
        let c2 = SignedCircuit::new(vec![2, 3], vec![4]);

        let matroid = OrientedMatroid::new(5, vec![c1, c2]);

        assert_eq!(matroid.rank(), 3);
    }

    #[test]
    fn test_oriented_matroid_rank_empty_circuits() {
        let matroid = OrientedMatroid::new(5, vec![]);
        assert_eq!(matroid.rank(), 5);
    }

    #[test]
    fn test_circuit_elimination_axiom() {
        let c1 = SignedCircuit::new(vec![0, 1], vec![2]);
        let c2 = SignedCircuit::new(vec![2, 3], vec![4]);

        let result = OrientedMatroid::circuit_elimination(&c1, &c2, 2);
        assert!(result.is_some());

        let new_circuit = result.unwrap();
        assert!(!new_circuit.positive.contains(&2));
        assert!(!new_circuit.negative.contains(&2));
        assert!(new_circuit.size() > 0);
    }

    #[test]
    fn test_circuit_elimination_same_sign() {
        let c1 = SignedCircuit::new(vec![0, 1, 2], vec![]);
        let c2 = SignedCircuit::new(vec![2, 3], vec![4]);

        let result = OrientedMatroid::circuit_elimination(&c1, &c2, 2);
        assert!(result.is_none());
    }

    #[test]
    fn test_circuit_elimination_not_in_circuit() {
        let c1 = SignedCircuit::new(vec![0, 1], vec![2]);
        let c2 = SignedCircuit::new(vec![3, 4], vec![5]);

        let result = OrientedMatroid::circuit_elimination(&c1, &c2, 0);
        assert!(result.is_none());
    }

    #[test]
    fn test_flux_feasibility_balanced() {
        let c1 = SignedCircuit::new(vec![0], vec![1]); // balanced
        let c2 = SignedCircuit::new(vec![2, 3], vec![4, 5]); // balanced

        let matroid = OrientedMatroid::new(6, vec![c1, c2]);
        assert!((matroid.flux_feasibility() - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_flux_feasibility_unbalanced() {
        let c1 = SignedCircuit::new(vec![0, 1, 2], vec![3]); // unbalanced (3 vs 1)
        let c2 = SignedCircuit::new(vec![4], vec![5]); // balanced

        let matroid = OrientedMatroid::new(6, vec![c1, c2]);
        assert!((matroid.flux_feasibility() - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_flux_feasibility_empty_circuits() {
        let matroid = OrientedMatroid::new(5, vec![]);
        assert!((matroid.flux_feasibility() - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_cell_cycle_progression() {
        let mut cell = AutopoieticCell::new();

        assert_eq!(cell.phase, CellPhase::G1Growth);
        assert_eq!(cell.cycle_count, 0);

        cell.step(); // G1 -> S
        assert_eq!(cell.phase, CellPhase::SSynthesis);

        cell.step(); // S -> G2
        assert_eq!(cell.phase, CellPhase::G2Preparation);

        cell.step(); // G2 -> M
        assert_eq!(cell.phase, CellPhase::MMitosis);

        cell.step(); // M -> G1 (cycle complete)
        assert_eq!(cell.phase, CellPhase::G1Growth);
        assert_eq!(cell.cycle_count, 1);
    }

    #[test]
    fn test_h1_death_check_triggers_apoptosis() {
        let mut cell = AutopoieticCell::new();

        cell.h1_obstruction = 0.6;

        cell.step();
        assert_eq!(cell.phase, CellPhase::Apoptosis);
        assert!(!cell.is_alive());
    }

    #[test]
    fn test_stress_accumulation_kills_cell() {
        let mut cell = AutopoieticCell::new();

        for _ in 0..10 {
            cell.apply_stress(0.8);
        }

        assert!(cell.membrane_integrity < 0.5);

        for _ in 0..10 {
            cell.step();
            if cell.phase == CellPhase::Apoptosis {
                break;
            }
        }

        assert!(
            cell.phase == CellPhase::Apoptosis || cell.membrane_integrity < 0.1,
            "Cell should be dead or near death"
        );
    }

    #[test]
    fn test_healthy_cell_is_alive() {
        let cell = AutopoieticCell::new();
        assert!(cell.is_alive());
        assert_eq!(cell.membrane_integrity, 1.0);
        assert_eq!(cell.h1_obstruction, 0.0);
    }

    #[test]
    fn test_compute_h1_healthy() {
        let cell = AutopoieticCell::new();
        let h1 = cell.compute_h1();
        assert!((h1 - 0.0).abs() < 1e-10);
    }

    #[test]
    fn test_compute_h1_damaged() {
        let mut cell = AutopoieticCell::new();
        cell.membrane_integrity = 0.5;

        let h1 = cell.compute_h1();
        assert!((h1 - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_compute_h1_negative_flux() {
        let mut cell = AutopoieticCell::new();
        cell.membrane_integrity = 0.8;
        cell.metabolic_flux = -1.0;

        let h1 = cell.compute_h1();
        assert!((h1 - 1.8).abs() < 1e-10);
    }

    #[test]
    fn test_cobordism_category_composition_count() {
        let manifolds = vec![
            CobordismManifold::new(0, 1, 2),
            CobordismManifold::new(0, 2, 3),
            CobordismManifold::new(0, 3, 1),
        ];

        assert_eq!(cobordism_category_composition_count(&manifolds), 2);
    }

    #[test]
    fn test_cobordism_category_composition_count_none_composable() {
        let manifolds = vec![
            CobordismManifold::new(0, 1, 2),
            CobordismManifold::new(0, 5, 3), // boundary_in != previous boundary_out
            CobordismManifold::new(0, 7, 1),
        ];

        assert_eq!(cobordism_category_composition_count(&manifolds), 0);
    }

    #[test]
    fn test_cobordism_category_composition_count_single() {
        let manifolds = vec![CobordismManifold::new(0, 1, 1)];
        assert_eq!(cobordism_category_composition_count(&manifolds), 0);
    }

    #[test]
    fn test_cobordism_category_composition_count_empty() {
        let manifolds: Vec<CobordismManifold> = vec![];
        assert_eq!(cobordism_category_composition_count(&manifolds), 0);
    }
}
