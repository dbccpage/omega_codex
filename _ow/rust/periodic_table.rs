// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l058_1__periodic_table.rs bytes=12654 sha256=5b5884c56e412b5d7fe2ff609056807d2af3fd7f9a5a34caaf90a9a06aea3bd4
//! --- yaml
//! title: periodic_table
//! status: Base
//! invariance_level: Tier 5
//! logic_system: Quantum Chemical Topology
//! substrate: Rust
//! ---
//! # L058_1 — Complete Periodic Table (118 Elements)
//!
//! Models every known element as a topological node for chemical coboundary logic.
//! Each element carries its most common (ground-state) valency used as vertex
//! degree in skeletal molecular graphs and simplex embeddings.
//!
//! Tower bridges:
//!   up   → quantum_chemistry_chain (electronic structure composition)
//!   down → L058_1::chiral_amphetamine, lysine, potato (molecular topology)

/// Represents a fundamental element as a topological node.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Element {
    pub atomic_number: usize,
    pub symbol: &'static str,
    pub name: &'static str,
    /// The base/common topological valency for vertex connections (number of bonds)
    pub valency: usize,
}

impl Element {
    /// Returns the element initialized as an isolated topological node.
    pub const fn new(z: usize, symbol: &'static str, name: &'static str, valency: usize) -> Self {
        Self {
            atomic_number: z,
            symbol,
            name,
            valency,
        }
    }
}

/// Complete periodic table: all 118 elements with common topological valency.
///
/// Valency conventions:
///   - Noble gases: 0 (topologically disconnected)
///   - Transition metals: most common oxidation-state-derived valency
///   - Lanthanides/Actinides: typical 3 (some 4)
///   - Superheavy (104+): predicted most common valency
static ALL_ELEMENTS: [Element; 118] = [
    // ═══ Period 1 ═══
    Element::new(1, "H", "Hydrogen", 1),
    Element::new(2, "He", "Helium", 0),
    // ═══ Period 2 ═══
    Element::new(3, "Li", "Lithium", 1),
    Element::new(4, "Be", "Beryllium", 2),
    Element::new(5, "B", "Boron", 3),
    Element::new(6, "C", "Carbon", 4),
    Element::new(7, "N", "Nitrogen", 3),
    Element::new(8, "O", "Oxygen", 2),
    Element::new(9, "F", "Fluorine", 1),
    Element::new(10, "Ne", "Neon", 0),
    // ═══ Period 3 ═══
    Element::new(11, "Na", "Sodium", 1),
    Element::new(12, "Mg", "Magnesium", 2),
    Element::new(13, "Al", "Aluminum", 3),
    Element::new(14, "Si", "Silicon", 4),
    Element::new(15, "P", "Phosphorus", 5),
    Element::new(16, "S", "Sulfur", 6),
    Element::new(17, "Cl", "Chlorine", 1),
    Element::new(18, "Ar", "Argon", 0),
    // ═══ Period 4 ═══
    Element::new(19, "K", "Potassium", 1),
    Element::new(20, "Ca", "Calcium", 2),
    Element::new(21, "Sc", "Scandium", 3),
    Element::new(22, "Ti", "Titanium", 4),
    Element::new(23, "V", "Vanadium", 5),
    Element::new(24, "Cr", "Chromium", 3),
    Element::new(25, "Mn", "Manganese", 4),
    Element::new(26, "Fe", "Iron", 3),
    Element::new(27, "Co", "Cobalt", 3),
    Element::new(28, "Ni", "Nickel", 2),
    Element::new(29, "Cu", "Copper", 2),
    Element::new(30, "Zn", "Zinc", 2),
    Element::new(31, "Ga", "Gallium", 3),
    Element::new(32, "Ge", "Germanium", 4),
    Element::new(33, "As", "Arsenic", 3),
    Element::new(34, "Se", "Selenium", 2),
    Element::new(35, "Br", "Bromine", 1),
    Element::new(36, "Kr", "Krypton", 0),
    // ═══ Period 5 ═══
    Element::new(37, "Rb", "Rubidium", 1),
    Element::new(38, "Sr", "Strontium", 2),
    Element::new(39, "Y", "Yttrium", 3),
    Element::new(40, "Zr", "Zirconium", 4),
    Element::new(41, "Nb", "Niobium", 5),
    Element::new(42, "Mo", "Molybdenum", 6),
    Element::new(43, "Tc", "Technetium", 4),
    Element::new(44, "Ru", "Ruthenium", 4),
    Element::new(45, "Rh", "Rhodium", 3),
    Element::new(46, "Pd", "Palladium", 2),
    Element::new(47, "Ag", "Silver", 1),
    Element::new(48, "Cd", "Cadmium", 2),
    Element::new(49, "In", "Indium", 3),
    Element::new(50, "Sn", "Tin", 4),
    Element::new(51, "Sb", "Antimony", 3),
    Element::new(52, "Te", "Tellurium", 2),
    Element::new(53, "I", "Iodine", 1),
    Element::new(54, "Xe", "Xenon", 0),
    // ═══ Period 6 ═══
    Element::new(55, "Cs", "Cesium", 1),
    Element::new(56, "Ba", "Barium", 2),
    // --- Lanthanides ---
    Element::new(57, "La", "Lanthanum", 3),
    Element::new(58, "Ce", "Cerium", 4),
    Element::new(59, "Pr", "Praseodymium", 3),
    Element::new(60, "Nd", "Neodymium", 3),
    Element::new(61, "Pm", "Promethium", 3),
    Element::new(62, "Sm", "Samarium", 3),
    Element::new(63, "Eu", "Europium", 3),
    Element::new(64, "Gd", "Gadolinium", 3),
    Element::new(65, "Tb", "Terbium", 3),
    Element::new(66, "Dy", "Dysprosium", 3),
    Element::new(67, "Ho", "Holmium", 3),
    Element::new(68, "Er", "Erbium", 3),
    Element::new(69, "Tm", "Thulium", 3),
    Element::new(70, "Yb", "Ytterbium", 3),
    Element::new(71, "Lu", "Lutetium", 3),
    // --- d-block continues ---
    Element::new(72, "Hf", "Hafnium", 4),
    Element::new(73, "Ta", "Tantalum", 5),
    Element::new(74, "W", "Tungsten", 6),
    Element::new(75, "Re", "Rhenium", 4),
    Element::new(76, "Os", "Osmium", 4),
    Element::new(77, "Ir", "Iridium", 4),
    Element::new(78, "Pt", "Platinum", 4),
    Element::new(79, "Au", "Gold", 3),
    Element::new(80, "Hg", "Mercury", 2),
    Element::new(81, "Tl", "Thallium", 3),
    Element::new(82, "Pb", "Lead", 4),
    Element::new(83, "Bi", "Bismuth", 3),
    Element::new(84, "Po", "Polonium", 2),
    Element::new(85, "At", "Astatine", 1),
    Element::new(86, "Rn", "Radon", 0),
    // ═══ Period 7 ═══
    Element::new(87, "Fr", "Francium", 1),
    Element::new(88, "Ra", "Radium", 2),
    // --- Actinides ---
    Element::new(89, "Ac", "Actinium", 3),
    Element::new(90, "Th", "Thorium", 4),
    Element::new(91, "Pa", "Protactinium", 5),
    Element::new(92, "U", "Uranium", 6),
    Element::new(93, "Np", "Neptunium", 5),
    Element::new(94, "Pu", "Plutonium", 4),
    Element::new(95, "Am", "Americium", 3),
    Element::new(96, "Cm", "Curium", 3),
    Element::new(97, "Bk", "Berkelium", 3),
    Element::new(98, "Cf", "Californium", 3),
    Element::new(99, "Es", "Einsteinium", 3),
    Element::new(100, "Fm", "Fermium", 3),
    Element::new(101, "Md", "Mendelevium", 3),
    Element::new(102, "No", "Nobelium", 2),
    Element::new(103, "Lr", "Lawrencium", 3),
    // --- d-block continues ---
    Element::new(104, "Rf", "Rutherfordium", 4),
    Element::new(105, "Db", "Dubnium", 5),
    Element::new(106, "Sg", "Seaborgium", 6),
    Element::new(107, "Bh", "Bohrium", 4),
    Element::new(108, "Hs", "Hassium", 4),
    Element::new(109, "Mt", "Meitnerium", 3),
    Element::new(110, "Ds", "Darmstadtium", 2),
    Element::new(111, "Rg", "Roentgenium", 1),
    Element::new(112, "Cn", "Copernicium", 2),
    Element::new(113, "Nh", "Nihonium", 1),
    Element::new(114, "Fl", "Flerovium", 2),
    Element::new(115, "Mc", "Moscovium", 1),
    Element::new(116, "Lv", "Livermorium", 2),
    Element::new(117, "Ts", "Tennessine", 1),
    Element::new(118, "Og", "Oganesson", 0),
];

/// Returns a slice of all 118 elements.
pub fn all_elements() -> &'static [Element] {
    &ALL_ELEMENTS
}

/// Backwards-compatible: returns the first 15 elements.
pub fn get_first_15_elements() -> Vec<Element> {
    ALL_ELEMENTS[..15].to_vec()
}

/// Lookup an element by atomic number (Z = 1..=118).
pub fn element_by_atomic_number(z: usize) -> Option<&'static Element> {
    if z >= 1 && z <= 118 {
        Some(&ALL_ELEMENTS[z - 1])
    } else {
        None
    }
}

/// Lookup an element by symbol (case-sensitive).
pub fn element_by_symbol(sym: &str) -> Option<&'static Element> {
    ALL_ELEMENTS.iter().find(|e| e.symbol == sym)
}

/// Returns all noble gases (valency 0).
pub fn noble_gases() -> Vec<&'static Element> {
    ALL_ELEMENTS.iter().filter(|e| e.valency == 0).collect()
}

/// Returns the maximum topological valency across all elements.
pub fn max_valency() -> usize {
    ALL_ELEMENTS.iter().map(|e| e.valency).max().unwrap_or(0)
}

/// Returns elements grouped by period (1-indexed).
pub fn period_of(z: usize) -> Option<u8> {
    match z {
        1..=2 => Some(1),
        3..=10 => Some(2),
        11..=18 => Some(3),
        19..=36 => Some(4),
        37..=54 => Some(5),
        55..=86 => Some(6),
        87..=118 => Some(7),
        _ => None,
    }
}

/// Returns elements by period number.
pub fn elements_in_period(period: u8) -> Vec<&'static Element> {
    ALL_ELEMENTS
        .iter()
        .filter(|e| period_of(e.atomic_number) == Some(period))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_element_valency() {
        let carbon = element_by_atomic_number(6).expect("Carbon (Z=6) must be present");
        assert_eq!(carbon.symbol, "C");
        assert_eq!(carbon.valency, 4, "Carbon is topologically tetravalent");

        let neon = element_by_atomic_number(10).expect("Neon (Z=10) must be present");
        assert_eq!(
            neon.valency, 0,
            "Noble gases are topologically disconnected"
        );

        let phosphorus = element_by_atomic_number(15).expect("Phosphorus (Z=15) must be present");
        assert_eq!(phosphorus.valency, 5, "Phosphorus valency check");
    }

    #[test]
    fn test_count_is_118() {
        assert_eq!(
            all_elements().len(),
            118,
            "All 118 elements must be present"
        );
    }

    #[test]
    fn test_backwards_compatible_first_15() {
        let first_15 = get_first_15_elements();
        assert_eq!(first_15.len(), 15);
        assert_eq!(first_15[0].symbol, "H");
        assert_eq!(first_15[14].symbol, "P");
    }

    #[test]
    fn test_atomic_numbers_sequential() {
        for (i, e) in all_elements().iter().enumerate() {
            assert_eq!(
                e.atomic_number,
                i + 1,
                "Element at index {} has Z={}, expected {}",
                i,
                e.atomic_number,
                i + 1
            );
        }
    }

    #[test]
    fn test_lookup_by_symbol() {
        let gold = element_by_symbol("Au").expect("Gold must exist");
        assert_eq!(gold.atomic_number, 79);
        assert_eq!(gold.name, "Gold");

        let oganesson = element_by_symbol("Og").expect("Oganesson must exist");
        assert_eq!(oganesson.atomic_number, 118);
        assert_eq!(oganesson.valency, 0, "Oganesson predicted noble gas");
    }

    #[test]
    fn test_noble_gases() {
        let nobles = noble_gases();
        let expected_z: Vec<usize> = vec![2, 10, 18, 36, 54, 86, 118];
        let actual_z: Vec<usize> = nobles.iter().map(|e| e.atomic_number).collect();
        assert_eq!(
            actual_z, expected_z,
            "Noble gases are He, Ne, Ar, Kr, Xe, Rn, Og"
        );
    }

    #[test]
    fn test_max_valency_is_six() {
        assert_eq!(
            max_valency(),
            6,
            "Max topological valency is 6 (S, Mo, W, U, Sg)"
        );
    }

    #[test]
    fn test_periods() {
        assert_eq!(period_of(1), Some(1));
        assert_eq!(period_of(6), Some(2));
        assert_eq!(period_of(26), Some(4));
        assert_eq!(period_of(92), Some(7));
        assert_eq!(period_of(0), None);
        assert_eq!(period_of(119), None);
    }

    #[test]
    fn test_period_sizes() {
        assert_eq!(elements_in_period(1).len(), 2);
        assert_eq!(elements_in_period(2).len(), 8);
        assert_eq!(elements_in_period(3).len(), 8);
        assert_eq!(elements_in_period(4).len(), 18);
        assert_eq!(elements_in_period(5).len(), 18);
        assert_eq!(elements_in_period(6).len(), 32);
        assert_eq!(elements_in_period(7).len(), 32);
    }

    #[test]
    fn test_out_of_range_returns_none() {
        assert!(element_by_atomic_number(0).is_none());
        assert!(element_by_atomic_number(119).is_none());
    }

    #[test]
    fn test_lanthanides_are_trivalent() {
        // La(57) through Lu(71), except Ce(58) which is 4
        for z in 57..=71 {
            let e = element_by_atomic_number(z).unwrap();
            if z == 58 {
                assert_eq!(e.valency, 4, "Cerium is tetravalent");
            } else {
                assert_eq!(e.valency, 3, "{} (Z={}) should be trivalent", e.name, z);
            }
        }
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l058_1__periodic_table.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__periodic_table.rs bytes=10604 sha256=3e70e0eb7ecbac6a5c3479388adefd68c562b1e97ead1703ef445ab1ba015134

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Element {
    pub atomic_number: usize,
    pub symbol: &'static str,
    pub name: &'static str,
    pub valency: usize,
}

impl Element {
    pub const fn new(z: usize, symbol: &'static str, name: &'static str, valency: usize) -> Self {
        Self {
            atomic_number: z,
            symbol,
            name,
            valency,
        }
    }
}

static ALL_ELEMENTS: [Element; 118] = [
    Element::new(1, "H", "Hydrogen", 1),
    Element::new(2, "He", "Helium", 0),
    Element::new(3, "Li", "Lithium", 1),
    Element::new(4, "Be", "Beryllium", 2),
    Element::new(5, "B", "Boron", 3),
    Element::new(6, "C", "Carbon", 4),
    Element::new(7, "N", "Nitrogen", 3),
    Element::new(8, "O", "Oxygen", 2),
    Element::new(9, "F", "Fluorine", 1),
    Element::new(10, "Ne", "Neon", 0),
    Element::new(11, "Na", "Sodium", 1),
    Element::new(12, "Mg", "Magnesium", 2),
    Element::new(13, "Al", "Aluminum", 3),
    Element::new(14, "Si", "Silicon", 4),
    Element::new(15, "P", "Phosphorus", 5),
    Element::new(16, "S", "Sulfur", 6),
    Element::new(17, "Cl", "Chlorine", 1),
    Element::new(18, "Ar", "Argon", 0),
    Element::new(19, "K", "Potassium", 1),
    Element::new(20, "Ca", "Calcium", 2),
    Element::new(21, "Sc", "Scandium", 3),
    Element::new(22, "Ti", "Titanium", 4),
    Element::new(23, "V", "Vanadium", 5),
    Element::new(24, "Cr", "Chromium", 3),
    Element::new(25, "Mn", "Manganese", 4),
    Element::new(26, "Fe", "Iron", 3),
    Element::new(27, "Co", "Cobalt", 3),
    Element::new(28, "Ni", "Nickel", 2),
    Element::new(29, "Cu", "Copper", 2),
    Element::new(30, "Zn", "Zinc", 2),
    Element::new(31, "Ga", "Gallium", 3),
    Element::new(32, "Ge", "Germanium", 4),
    Element::new(33, "As", "Arsenic", 3),
    Element::new(34, "Se", "Selenium", 2),
    Element::new(35, "Br", "Bromine", 1),
    Element::new(36, "Kr", "Krypton", 0),
    Element::new(37, "Rb", "Rubidium", 1),
    Element::new(38, "Sr", "Strontium", 2),
    Element::new(39, "Y", "Yttrium", 3),
    Element::new(40, "Zr", "Zirconium", 4),
    Element::new(41, "Nb", "Niobium", 5),
    Element::new(42, "Mo", "Molybdenum", 6),
    Element::new(43, "Tc", "Technetium", 4),
    Element::new(44, "Ru", "Ruthenium", 4),
    Element::new(45, "Rh", "Rhodium", 3),
    Element::new(46, "Pd", "Palladium", 2),
    Element::new(47, "Ag", "Silver", 1),
    Element::new(48, "Cd", "Cadmium", 2),
    Element::new(49, "In", "Indium", 3),
    Element::new(50, "Sn", "Tin", 4),
    Element::new(51, "Sb", "Antimony", 3),
    Element::new(52, "Te", "Tellurium", 2),
    Element::new(53, "I", "Iodine", 1),
    Element::new(54, "Xe", "Xenon", 0),
    Element::new(55, "Cs", "Cesium", 1),
    Element::new(56, "Ba", "Barium", 2),
    Element::new(57, "La", "Lanthanum", 3),
    Element::new(58, "Ce", "Cerium", 4),
    Element::new(59, "Pr", "Praseodymium", 3),
    Element::new(60, "Nd", "Neodymium", 3),
    Element::new(61, "Pm", "Promethium", 3),
    Element::new(62, "Sm", "Samarium", 3),
    Element::new(63, "Eu", "Europium", 3),
    Element::new(64, "Gd", "Gadolinium", 3),
    Element::new(65, "Tb", "Terbium", 3),
    Element::new(66, "Dy", "Dysprosium", 3),
    Element::new(67, "Ho", "Holmium", 3),
    Element::new(68, "Er", "Erbium", 3),
    Element::new(69, "Tm", "Thulium", 3),
    Element::new(70, "Yb", "Ytterbium", 3),
    Element::new(71, "Lu", "Lutetium", 3),
    Element::new(72, "Hf", "Hafnium", 4),
    Element::new(73, "Ta", "Tantalum", 5),
    Element::new(74, "W", "Tungsten", 6),
    Element::new(75, "Re", "Rhenium", 4),
    Element::new(76, "Os", "Osmium", 4),
    Element::new(77, "Ir", "Iridium", 4),
    Element::new(78, "Pt", "Platinum", 4),
    Element::new(79, "Au", "Gold", 3),
    Element::new(80, "Hg", "Mercury", 2),
    Element::new(81, "Tl", "Thallium", 3),
    Element::new(82, "Pb", "Lead", 4),
    Element::new(83, "Bi", "Bismuth", 3),
    Element::new(84, "Po", "Polonium", 2),
    Element::new(85, "At", "Astatine", 1),
    Element::new(86, "Rn", "Radon", 0),
    Element::new(87, "Fr", "Francium", 1),
    Element::new(88, "Ra", "Radium", 2),
    Element::new(89, "Ac", "Actinium", 3),
    Element::new(90, "Th", "Thorium", 4),
    Element::new(91, "Pa", "Protactinium", 5),
    Element::new(92, "U", "Uranium", 6),
    Element::new(93, "Np", "Neptunium", 5),
    Element::new(94, "Pu", "Plutonium", 4),
    Element::new(95, "Am", "Americium", 3),
    Element::new(96, "Cm", "Curium", 3),
    Element::new(97, "Bk", "Berkelium", 3),
    Element::new(98, "Cf", "Californium", 3),
    Element::new(99, "Es", "Einsteinium", 3),
    Element::new(100, "Fm", "Fermium", 3),
    Element::new(101, "Md", "Mendelevium", 3),
    Element::new(102, "No", "Nobelium", 2),
    Element::new(103, "Lr", "Lawrencium", 3),
    Element::new(104, "Rf", "Rutherfordium", 4),
    Element::new(105, "Db", "Dubnium", 5),
    Element::new(106, "Sg", "Seaborgium", 6),
    Element::new(107, "Bh", "Bohrium", 4),
    Element::new(108, "Hs", "Hassium", 4),
    Element::new(109, "Mt", "Meitnerium", 3),
    Element::new(110, "Ds", "Darmstadtium", 2),
    Element::new(111, "Rg", "Roentgenium", 1),
    Element::new(112, "Cn", "Copernicium", 2),
    Element::new(113, "Nh", "Nihonium", 1),
    Element::new(114, "Fl", "Flerovium", 2),
    Element::new(115, "Mc", "Moscovium", 1),
    Element::new(116, "Lv", "Livermorium", 2),
    Element::new(117, "Ts", "Tennessine", 1),
    Element::new(118, "Og", "Oganesson", 0),
];

pub fn all_elements() -> &'static [Element] {
    &ALL_ELEMENTS
}

pub fn get_first_15_elements() -> Vec<Element> {
    ALL_ELEMENTS[..15].to_vec()
}

pub fn element_by_atomic_number(z: usize) -> Option<&'static Element> {
    if z >= 1 && z <= 118 {
        Some(&ALL_ELEMENTS[z - 1])
    } else {
        None
    }
}

pub fn element_by_symbol(sym: &str) -> Option<&'static Element> {
    ALL_ELEMENTS.iter().find(|e| e.symbol == sym)
}

pub fn noble_gases() -> Vec<&'static Element> {
    ALL_ELEMENTS.iter().filter(|e| e.valency == 0).collect()
}

pub fn max_valency() -> usize {
    ALL_ELEMENTS.iter().map(|e| e.valency).max().unwrap_or(0)
}

pub fn period_of(z: usize) -> Option<u8> {
    match z {
        1..=2 => Some(1),
        3..=10 => Some(2),
        11..=18 => Some(3),
        19..=36 => Some(4),
        37..=54 => Some(5),
        55..=86 => Some(6),
        87..=118 => Some(7),
        _ => None,
    }
}

pub fn elements_in_period(period: u8) -> Vec<&'static Element> {
    ALL_ELEMENTS
        .iter()
        .filter(|e| period_of(e.atomic_number) == Some(period))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_element_valency() {
        let carbon = element_by_atomic_number(6).expect("Carbon (Z=6) must be present");
        assert_eq!(carbon.symbol, "C");
        assert_eq!(carbon.valency, 4, "Carbon is topologically tetravalent");

        let neon = element_by_atomic_number(10).expect("Neon (Z=10) must be present");
        assert_eq!(
            neon.valency, 0,
            "Noble gases are topologically disconnected"
        );

        let phosphorus = element_by_atomic_number(15).expect("Phosphorus (Z=15) must be present");
        assert_eq!(phosphorus.valency, 5, "Phosphorus valency check");
    }

    #[test]
    fn test_count_is_118() {
        assert_eq!(
            all_elements().len(),
            118,
            "All 118 elements must be present"
        );
    }

    #[test]
    fn test_backwards_compatible_first_15() {
        let first_15 = get_first_15_elements();
        assert_eq!(first_15.len(), 15);
        assert_eq!(first_15[0].symbol, "H");
        assert_eq!(first_15[14].symbol, "P");
    }

    #[test]
    fn test_atomic_numbers_sequential() {
        for (i, e) in all_elements().iter().enumerate() {
            assert_eq!(
                e.atomic_number,
                i + 1,
                "Element at index {} has Z={}, expected {}",
                i,
                e.atomic_number,
                i + 1
            );
        }
    }

    #[test]
    fn test_lookup_by_symbol() {
        let gold = element_by_symbol("Au").expect("Gold must exist");
        assert_eq!(gold.atomic_number, 79);
        assert_eq!(gold.name, "Gold");

        let oganesson = element_by_symbol("Og").expect("Oganesson must exist");
        assert_eq!(oganesson.atomic_number, 118);
        assert_eq!(oganesson.valency, 0, "Oganesson predicted noble gas");
    }

    #[test]
    fn test_noble_gases() {
        let nobles = noble_gases();
        let expected_z: Vec<usize> = vec![2, 10, 18, 36, 54, 86, 118];
        let actual_z: Vec<usize> = nobles.iter().map(|e| e.atomic_number).collect();
        assert_eq!(
            actual_z, expected_z,
            "Noble gases are He, Ne, Ar, Kr, Xe, Rn, Og"
        );
    }

    #[test]
    fn test_max_valency_is_six() {
        assert_eq!(
            max_valency(),
            6,
            "Max topological valency is 6 (S, Mo, W, U, Sg)"
        );
    }

    #[test]
    fn test_periods() {
        assert_eq!(period_of(1), Some(1));
        assert_eq!(period_of(6), Some(2));
        assert_eq!(period_of(26), Some(4));
        assert_eq!(period_of(92), Some(7));
        assert_eq!(period_of(0), None);
        assert_eq!(period_of(119), None);
    }

    #[test]
    fn test_period_sizes() {
        assert_eq!(elements_in_period(1).len(), 2);
        assert_eq!(elements_in_period(2).len(), 8);
        assert_eq!(elements_in_period(3).len(), 8);
        assert_eq!(elements_in_period(4).len(), 18);
        assert_eq!(elements_in_period(5).len(), 18);
        assert_eq!(elements_in_period(6).len(), 32);
        assert_eq!(elements_in_period(7).len(), 32);
    }

    #[test]
    fn test_out_of_range_returns_none() {
        assert!(element_by_atomic_number(0).is_none());
        assert!(element_by_atomic_number(119).is_none());
    }

    #[test]
    fn test_lanthanides_are_trivalent() {
        for z in 57..=71 {
            let e = element_by_atomic_number(z).unwrap();
            if z == 58 {
                assert_eq!(e.valency, 4, "Cerium is tetravalent");
            } else {
                assert_eq!(e.valency, 3, "{} (Z={}) should be trivalent", e.name, z);
            }
        }
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__periodic_table.rs
