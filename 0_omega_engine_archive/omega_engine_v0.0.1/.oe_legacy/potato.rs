
#[derive(Debug, Clone)]
pub struct WaterMolecule;

impl WaterMolecule {
    pub fn betti_0(&self) -> usize {
        1
    }
    pub fn betti_1(&self) -> usize {
        0
    }
}

#[derive(Debug, Clone)]
pub struct StarchPolymer {
    pub degree_of_polymerization: usize,
}

impl StarchPolymer {
    pub fn new(dop: usize) -> Self {
        Self {
            degree_of_polymerization: dop,
        }
    }

    pub fn betti_1(&self) -> usize {
        self.degree_of_polymerization
    }
}

#[derive(Debug, Clone)]
pub struct PotatoTensor {
    pub starch_matrix: Vec<StarchPolymer>,
    pub water_bath: Vec<WaterMolecule>,
}

impl PotatoTensor {
    pub fn thermodynamic_potato(n_starch_monomers: usize, m_water_molecules: usize) -> Self {
        let starch_strand = StarchPolymer::new(n_starch_monomers);

        Self {
            starch_matrix: vec![starch_strand],
            water_bath: vec![WaterMolecule; m_water_molecules],
        }
    }

    pub fn betti_0(&self) -> usize {
        self.water_bath.len() + self.starch_matrix.len()
    }

    pub fn betti_1(&self) -> usize {
        self.starch_matrix.iter().map(|s| s.betti_1()).sum()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_potato_topology() {
        let n_glucose_rings = 100_000;
        let m_water_molecules = 800_000;

        let spud = PotatoTensor::thermodynamic_potato(n_glucose_rings, m_water_molecules);

        assert_eq!(
            spud.betti_0(),
            800_001,
            "The potato contains immense disconnected molecular components"
        );

        assert_eq!(
            spud.betti_1(),
            100_000,
            "The potato contains immense cyclic homological obstructions from the glucose matrix"
        );
    }
}
