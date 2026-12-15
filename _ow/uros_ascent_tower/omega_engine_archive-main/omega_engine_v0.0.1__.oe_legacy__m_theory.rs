

pub const M_THEORY_DIMENSION: u32 = 11;

pub const SUPERCHARGES: u32 = 32;

pub const BOSONIC_DOF: u32 = 128;

pub const FERMIONIC_DOF: u32 = 128;

pub fn susy_balanced() -> bool {
    BOSONIC_DOF == FERMIONIC_DOF
}

pub fn h1_susy_breaking(bosonic: u32, fermionic: u32) -> f64 {
    (bosonic as f64 - fermionic as f64).abs()
}

#[derive(Debug, Clone)]
pub struct SUGRASpectrum {
    pub graviton: u32,
    pub three_form: u32,
    pub gravitino: u32,
}

impl SUGRASpectrum {
    pub fn eleven_d() -> Self {
        Self {
            graviton: 44,
            three_form: 84,
            gravitino: FERMIONIC_DOF,
        }
    }

    pub fn total_bosonic(&self) -> u32 {
        self.graviton + self.three_form
    }

    pub fn total_fermionic(&self) -> u32 {
        self.gravitino
    }

    pub fn is_susy(&self) -> bool {
        self.total_bosonic() == self.total_fermionic()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MBrane {
    M2,
    M5,
}

impl MBrane {
    pub fn spatial_dimension(self) -> u32 {
        match self {
            MBrane::M2 => 2,
            MBrane::M5 => 5,
        }
    }

    pub fn worldvolume_dimension(self) -> u32 {
        self.spatial_dimension() + 1
    }

    pub fn coupling_form_degree(self) -> u32 {
        self.spatial_dimension() + 1
    }

    pub fn em_dual(self) -> Self {
        match self {
            MBrane::M2 => MBrane::M5,
            MBrane::M5 => MBrane::M2,
        }
    }
}

pub fn em_duality_check(brane: MBrane) -> bool {
    let f_degree = brane.coupling_form_degree() + 1; // field strength
    let dual_f_degree = brane.em_dual().coupling_form_degree() + 1;
    f_degree + dual_f_degree == M_THEORY_DIMENSION
}

pub fn brane_tension_power(brane: MBrane) -> u32 {
    brane.spatial_dimension() + 1
}

#[derive(Debug, Clone)]
pub struct TypeIIAFromM {
    pub string_coupling: f64,
    pub string_length: f64,
}

impl TypeIIAFromM {
    pub fn from_m_theory(r_over_lp: f64) -> Self {
        Self {
            string_coupling: r_over_lp.powf(1.5),
            string_length: r_over_lp.powf(-0.5),
        }
    }
}

pub struct HoravaWitten;

impl HoravaWitten {
    pub fn boundary_gauge_rank() -> u32 {
        8 // E8 has rank 8
    }

    pub fn e8_dimension() -> u32 {
        248
    }

    pub fn total_gauge_dimension() -> u32 {
        2 * Self::e8_dimension()
    }
}

#[derive(Debug, Clone)]
pub struct CalabiYau {
    pub h11: u32,
    pub h21: u32,
}

impl CalabiYau {
    pub fn euler_characteristic(&self) -> i32 {
        2 * (self.h11 as i32 - self.h21 as i32)
    }

    pub fn generations(&self) -> u32 {
        (self.h11 as i32 - self.h21 as i32).unsigned_abs()
    }

    pub fn moduli_count(&self) -> u32 {
        self.h11 + self.h21
    }

    pub fn euler_from_hodge(&self) -> i32 {
        2 * (self.h11 as i32 - self.h21 as i32)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum StringTheory {
    TypeIIA,
    TypeIIB,
    HeteroticE8E8,
    HeteroticSO32,
    TypeI,
    MTheory,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Duality {
    S,
    T,
    Compactification,
    Orbifold,
}

pub fn duality_web() -> Vec<(StringTheory, StringTheory, Duality)> {
    vec![
        (
            StringTheory::MTheory,
            StringTheory::TypeIIA,
            Duality::Compactification,
        ),
        (
            StringTheory::MTheory,
            StringTheory::HeteroticE8E8,
            Duality::Orbifold,
        ),
        (StringTheory::TypeIIA, StringTheory::TypeIIB, Duality::T),
        (
            StringTheory::HeteroticE8E8,
            StringTheory::HeteroticSO32,
            Duality::T,
        ),
        (StringTheory::TypeIIB, StringTheory::TypeIIB, Duality::S), // self-dual
        (StringTheory::TypeI, StringTheory::HeteroticSO32, Duality::S),
    ]
}

pub fn duality_web_complete() -> bool {
    let web = duality_web();
    let mut reachable = std::collections::HashSet::new();
    let mut frontier = vec![StringTheory::MTheory];
    reachable.insert(StringTheory::MTheory);

    while let Some(current) = frontier.pop() {
        for (a, b, _) in &web {
            if *a == current && !reachable.contains(b) {
                reachable.insert(*b);
                frontier.push(*b);
            }
            if *b == current && !reachable.contains(a) {
                reachable.insert(*a);
                frontier.push(*a);
            }
        }
    }

    reachable.len() == 6 // 5 string theories + M-theory
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_dimension_is_11() {
        assert_eq!(M_THEORY_DIMENSION, 11);
    }

    #[test]
    fn test_susy_balance_128_equals_128() {
        assert!(susy_balanced());
        assert_eq!(BOSONIC_DOF, 128);
        assert_eq!(FERMIONIC_DOF, 128);

        let spectrum = SUGRASpectrum::eleven_d();
        assert!(spectrum.is_susy());
        assert_eq!(spectrum.graviton + spectrum.three_form, 128);
        assert_eq!(spectrum.gravitino, 128);
    }

    #[test]
    fn test_h1_susy_zero_in_exact_susy() {
        let h1 = h1_susy_breaking(BOSONIC_DOF, FERMIONIC_DOF);
        assert!(h1 < 1e-10, "H1 should be 0 for exact SUSY, got {}", h1);
    }

    #[test]
    fn test_calabi_yau_3_generations() {
        let cy = CalabiYau { h11: 19, h21: 16 };
        assert_eq!(cy.generations(), 3);
        assert_eq!(cy.euler_characteristic(), 6);
    }

    #[test]
    fn test_euler_hodge_relation() {
        let cy = CalabiYau { h11: 10, h21: 7 };
        assert_eq!(cy.euler_characteristic(), cy.euler_from_hodge());
    }

    #[test]
    fn test_m2_m5_em_duality() {
        assert_eq!(MBrane::M2.em_dual(), MBrane::M5);
        assert_eq!(MBrane::M5.em_dual(), MBrane::M2);

        assert!(em_duality_check(MBrane::M2));
        assert!(em_duality_check(MBrane::M5));
    }

    #[test]
    fn test_duality_web_completeness() {
        assert!(
            duality_web_complete(),
            "Duality web should connect all 6 theories"
        );
    }

    #[test]
    fn test_type_iia_from_m_theory() {
        let iia = TypeIIAFromM::from_m_theory(2.0);
        assert!(iia.string_coupling > 1.0);

        let iia_weak = TypeIIAFromM::from_m_theory(0.1);
        assert!(iia_weak.string_coupling < 1.0);
    }

    #[test]
    fn test_horava_witten_e8() {
        assert_eq!(HoravaWitten::e8_dimension(), 248);
        assert_eq!(HoravaWitten::total_gauge_dimension(), 496);
    }
}
