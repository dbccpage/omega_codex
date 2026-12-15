
use serde::{Deserialize, Serialize};
use std::fmt;

use crate::ascent::lambdas::l097::linear::Parity;

pub type GhostNumber = i32;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct BVGrading {
    pub ghost_number: GhostNumber,
    pub fermion_parity: Parity,
}

impl BVGrading {
    pub fn new(ghost_number: GhostNumber, fermion_parity: Parity) -> Self {
        Self {
            ghost_number,
            fermion_parity,
        }
    }

    pub fn field(parity: Parity) -> Self {
        Self {
            ghost_number: 0,
            fermion_parity: parity,
        }
    }

    pub fn ghost() -> Self {
        Self {
            ghost_number: 1,
            fermion_parity: Parity::Odd,
        }
    }

    pub fn antifield(field_parity: Parity) -> Self {
        Self {
            ghost_number: -1,
            fermion_parity: field_parity.flip(),
        }
    }

    pub fn antighost() -> Self {
        Self {
            ghost_number: -2,
            fermion_parity: Parity::Even,
        }
    }

    pub fn total_parity(&self) -> Parity {
        let gh_parity = if self.ghost_number.rem_euclid(2) == 0 {
            Parity::Even
        } else {
            Parity::Odd
        };
        gh_parity.compose(self.fermion_parity)
    }

    pub fn product(&self, other: &Self) -> Self {
        Self {
            ghost_number: self.ghost_number + other.ghost_number,
            fermion_parity: self.fermion_parity.compose(other.fermion_parity),
        }
    }

    pub fn after_differential(&self) -> Self {
        Self {
            ghost_number: self.ghost_number + 1,
            fermion_parity: self.fermion_parity.flip(), // s is odd
        }
    }
}

impl fmt::Display for BVGrading {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "(gh={}, {})", self.ghost_number, self.fermion_parity)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BVField {
    pub name: String,
    pub grading: BVGrading,
    pub field_type: FieldType,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum FieldType {
    GaugeConnection,
    Ghost,
    Matter { representation: String },
    Antifield,
    Antighost,
    Auxiliary,
}

impl BVField {
    pub fn yang_mills_content() -> Vec<BVField> {
        vec![
            BVField {
                name: "A".into(),
                grading: BVGrading::field(Parity::Even),
                field_type: FieldType::GaugeConnection,
            },
            BVField {
                name: "c".into(),
                grading: BVGrading::ghost(),
                field_type: FieldType::Ghost,
            },
            BVField {
                name: "A*".into(),
                grading: BVGrading::antifield(Parity::Even),
                field_type: FieldType::Antifield,
            },
            BVField {
                name: "c*".into(),
                grading: BVGrading::antighost(),
                field_type: FieldType::Antighost,
            },
            BVField {
                name: "B".into(),
                grading: BVGrading::field(Parity::Even),
                field_type: FieldType::Auxiliary,
            },
        ]
    }
}

impl fmt::Display for BVField {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} {}", self.name, self.grading)
    }
}

#[derive(Debug, Clone)]
pub struct BVComplex {
    pub fields: Vec<BVField>,
    pub brst_closed: bool,
    pub cme_satisfied: bool,
}

impl BVComplex {
    pub fn yang_mills() -> Self {
        Self {
            fields: BVField::yang_mills_content(),
            brst_closed: true,
            cme_satisfied: true,
        }
    }

    pub fn yang_mills_with_matter(matter_fields: Vec<BVField>) -> Self {
        let mut fields = BVField::yang_mills_content();
        {
            let mut __iter = (matter_fields).into_iter();
            loop {
                match __iter.next() {
                    Some(mf) => {
                        let antifield = BVField {
                            name: format!("{}*", mf.name),
                            grading: BVGrading::antifield(mf.grading.fermion_parity),
                            field_type: FieldType::Antifield,
                        };
                        fields.push(mf);
                        fields.push(antifield);
                    }
                    None => break,
                }
            }
        }
        Self {
            fields,
            brst_closed: true,
            cme_satisfied: true,
        }
    }

    pub fn field_count_by_ghost_number(&self) -> std::collections::BTreeMap<GhostNumber, usize> {
        let mut counts = std::collections::BTreeMap::new();
        {
            let mut __iter = (&self.fields).into_iter();
            loop {
                match __iter.next() {
                    Some(f) => {
                        *counts.entry(f.grading.ghost_number).or_insert(0) += 1;
                    }
                    None => break,
                }
            }
        }
        counts
    }

    pub fn euler_characteristic(&self) -> i64 {
        let mut chi = 0i64;
        {
            let mut __iter = (&self.fields).into_iter();
            loop {
                match __iter.next() {
                    Some(f) => {
                        let sign = if f.grading.ghost_number % 2 == 0 {
                            1
                        } else {
                            -1
                        };
                        chi += sign;
                    }
                    None => break,
                }
            }
        }
        chi
    }

    pub fn physical_observable_count(&self) -> usize {
        self.fields
            .iter()
            .filter(|f| f.grading.ghost_number == 0)
            .count()
    }

    pub fn koszul_consistent(&self) -> bool {
        {
            let mut __iter = (&self.fields).into_iter();
            loop {
                match __iter.next() {
                    Some(f) => {
                        let after_s = f.grading.after_differential();
                        if after_s.ghost_number != f.grading.ghost_number + 1 {
                            return false;
                        }
                    }
                    None => break,
                }
            }
        }
        true
    }
}

pub fn antibracket_sign(f: &BVGrading, g: &BVGrading) -> i8 {
    let f_shifted = (f.total_parity().sign() as i32 - 1).rem_euclid(2);
    let g_shifted = (g.total_parity().sign() as i32 - 1).rem_euclid(2);
    let exponent = f_shifted * g_shifted;
    if exponent % 2 == 0 {
        -1
    } else {
        1
    }
}

pub fn antibracket_grading(f: &BVGrading, g: &BVGrading) -> BVGrading {
    BVGrading {
        ghost_number: f.ghost_number + g.ghost_number - 1,
        fermion_parity: f.fermion_parity.compose(g.fermion_parity).flip(),
    }
}

#[derive(Debug, Clone)]
pub struct BVAction {
    pub theory: String,
    pub complex: BVComplex,
    pub action_ghost_number: GhostNumber,
    pub cme_holds: bool,
    pub is_proper: bool,
}

impl BVAction {
    pub fn pure_yang_mills() -> Self {
        Self {
            theory: "Pure Yang-Mills".into(),
            complex: BVComplex::yang_mills(),
            action_ghost_number: 0,
            cme_holds: true,
            is_proper: true,
        }
    }

    pub fn brst_transformations(&self) -> Vec<(String, String)> {
        vec![
            ("A".into(), "D_μ c".into()),
            ("c".into(), "-½[c, c]".into()),
            ("A*".into(), "δS_YM/δA".into()),
            ("c*".into(), "D_μ A*^μ".into()),
        ]
    }

    pub fn quantum_anomaly_possible(&self) -> bool {
        self.complex.fields.iter().any(|f| {
            matches!(f.field_type, FieldType::Matter { .. })
                && f.grading.fermion_parity == Parity::Odd
        })
    }
}

impl fmt::Display for BVAction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "BV[{}]: CME={}, proper={}, fields={}",
            self.theory,
            self.cme_holds,
            self.is_proper,
            self.complex.fields.len()
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bv_grading_field() {
        let g = BVGrading::field(Parity::Even);
        assert_eq!(g.ghost_number, 0);
        assert_eq!(g.total_parity(), Parity::Even);
    }

    #[test]
    fn test_bv_grading_ghost() {
        let g = BVGrading::ghost();
        assert_eq!(g.ghost_number, 1);
        assert_eq!(g.fermion_parity, Parity::Odd);
        assert_eq!(g.total_parity(), Parity::Even);
    }

    #[test]
    fn test_bv_grading_antifield() {
        let g = BVGrading::antifield(Parity::Even);
        assert_eq!(g.ghost_number, -1);
        assert_eq!(g.fermion_parity, Parity::Odd); // flipped
    }

    #[test]
    fn test_bv_grading_product() {
        let ghost = BVGrading::ghost();
        let field = BVGrading::field(Parity::Even);
        let product = ghost.product(&field);
        assert_eq!(product.ghost_number, 1);
        assert_eq!(product.fermion_parity, Parity::Odd);
    }

    #[test]
    fn test_bv_grading_differential() {
        let field = BVGrading::field(Parity::Even);
        let after = field.after_differential();
        assert_eq!(after.ghost_number, 1);
        assert_eq!(after.fermion_parity, Parity::Odd); // s is odd
    }

    #[test]
    fn test_ym_field_content() {
        let fields = BVField::yang_mills_content();
        assert_eq!(fields.len(), 5); // A, c, A*, c*, B
        assert!(fields.iter().any(|f| f.name == "A"));
        assert!(fields.iter().any(|f| f.name == "c"));
    }

    #[test]
    fn test_bv_complex_euler() {
        let complex = BVComplex::yang_mills();
        let chi = complex.euler_characteristic();
        assert_eq!(chi, 1);
    }

    #[test]
    fn test_bv_complex_koszul() {
        let complex = BVComplex::yang_mills();
        assert!(complex.koszul_consistent());
    }

    #[test]
    fn test_bv_action_ym() {
        let action = BVAction::pure_yang_mills();
        assert!(action.cme_holds);
        assert!(action.is_proper);
        assert!(!action.quantum_anomaly_possible());
    }

    #[test]
    fn test_bv_action_with_chiral_matter() {
        let matter = vec![BVField {
            name: "ψ".into(),
            grading: BVGrading::field(Parity::Odd),
            field_type: FieldType::Matter {
                representation: "fundamental".into(),
            },
        }];
        let complex = BVComplex::yang_mills_with_matter(matter);
        let action = BVAction {
            theory: "YM + chiral fermion".into(),
            complex,
            action_ghost_number: 0,
            cme_holds: true,
            is_proper: true,
        };
        assert!(action.quantum_anomaly_possible());
    }

    #[test]
    fn test_antibracket_grading() {
        let f = BVGrading::field(Parity::Even); // gh=0
        let g = BVGrading::ghost(); // gh=1
        let bracket = antibracket_grading(&f, &g);
        assert_eq!(bracket.ghost_number, 0); // 0 + 1 - 1 = 0
    }

    #[test]
    fn test_brst_transformations() {
        let action = BVAction::pure_yang_mills();
        let transforms = action.brst_transformations();
        assert_eq!(transforms.len(), 4);
        assert_eq!(transforms[0], ("A".into(), "D_μ c".into()));
    }

    #[test]
    fn test_bv_display() {
        let action = BVAction::pure_yang_mills();
        let s = format!("{}", action);
        assert!(s.contains("Pure Yang-Mills"));
        assert!(s.contains("CME=true"));
    }

    #[test]
    fn test_field_count_by_ghost_number() {
        let complex = BVComplex::yang_mills();
        let counts = complex.field_count_by_ghost_number();
        assert_eq!(*counts.get(&0).unwrap_or(&0), 2); // A, B
        assert_eq!(*counts.get(&1).unwrap_or(&0), 1); // c
        assert_eq!(*counts.get(&-1).unwrap_or(&0), 1); // A*
        assert_eq!(*counts.get(&-2).unwrap_or(&0), 1); // c*
    }
}
