
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use std::fmt;

use crate::ascent::lambdas::l097::linear::Parity;

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum GaugeGroup {
    U1,
    SU(usize),
    SO(usize),
    Sp(usize),
    G2,
    F4,
    E6,
    E7,
    E8,
    Product(Box<GaugeGroup>, Box<GaugeGroup>),
}

impl GaugeGroup {
    pub fn dim(&self) -> usize {
        match self {
            GaugeGroup::U1 => 1,
            GaugeGroup::SU(n) => n * n - 1,
            GaugeGroup::SO(n) => n * (n - 1) / 2,
            GaugeGroup::Sp(n) => n * (2 * n + 1),
            GaugeGroup::G2 => 14,
            GaugeGroup::F4 => 52,
            GaugeGroup::E6 => 78,
            GaugeGroup::E7 => 133,
            GaugeGroup::E8 => 248,
            GaugeGroup::Product(a, b) => a.dim() + b.dim(),
        }
    }

    pub fn rank(&self) -> usize {
        match self {
            GaugeGroup::U1 => 1,
            GaugeGroup::SU(n) => n - 1,
            GaugeGroup::SO(n) => n / 2,
            GaugeGroup::Sp(n) => *n,
            GaugeGroup::G2 => 2,
            GaugeGroup::F4 => 4,
            GaugeGroup::E6 => 6,
            GaugeGroup::E7 => 7,
            GaugeGroup::E8 => 8,
            GaugeGroup::Product(a, b) => a.rank() + b.rank(),
        }
    }

    pub fn is_abelian(&self) -> bool {
        matches!(self, GaugeGroup::U1)
    }

    pub fn pi1_order(&self) -> usize {
        match self {
            GaugeGroup::U1 => 0,               // π₁(U(1)) = Z (infinite)
            GaugeGroup::SU(_) => 1,            // simply connected
            GaugeGroup::SO(n) if *n >= 3 => 2, // π₁(SO(n)) = Z₂
            GaugeGroup::SO(2) => 0,            // π₁(SO(2)) = Z
            GaugeGroup::SO(_) => 1,
            GaugeGroup::Sp(_) => 1, // simply connected
            GaugeGroup::G2 | GaugeGroup::F4 | GaugeGroup::E6 | GaugeGroup::E7 | GaugeGroup::E8 => 1,
            GaugeGroup::Product(a, b) => {
                let (o1, o2) = (a.pi1_order(), b.pi1_order());
                if o1 == 0 || o2 == 0 {
                    0
                } else {
                    lcm(o1, o2)
                }
            }
        }
    }

    pub fn pi2_trivial(&self) -> bool {
        true // Always true for compact Lie groups
    }

    pub fn pi3_order(&self) -> usize {
        match self {
            GaugeGroup::U1 => 1, // π₃(U(1)) = 0
            _ => 0,              // π₃ = Z (infinite) for all simple non-abelian groups
        }
    }
}

impl fmt::Display for GaugeGroup {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            GaugeGroup::U1 => write!(f, "U(1)"),
            GaugeGroup::SU(n) => write!(f, "SU({})", n),
            GaugeGroup::SO(n) => write!(f, "SO({})", n),
            GaugeGroup::Sp(n) => write!(f, "Sp({})", n),
            GaugeGroup::G2 => write!(f, "G₂"),
            GaugeGroup::F4 => write!(f, "F₄"),
            GaugeGroup::E6 => write!(f, "E₆"),
            GaugeGroup::E7 => write!(f, "E₇"),
            GaugeGroup::E8 => write!(f, "E₈"),
            GaugeGroup::Product(a, b) => write!(f, "{} × {}", a, b),
        }
    }
}

fn gcd(a: usize, b: usize) -> usize {
    if b == 0 {
        a
    } else {
        gcd(b, a % b)
    }
}

fn lcm(a: usize, b: usize) -> usize {
    if a == 0 || b == 0 {
        0
    } else {
        a / gcd(a, b) * b
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct PrincipalBundle {
    pub group: GaugeGroup,
    pub instanton_number: i64,
    pub characteristic_class: CharacteristicClass,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum CharacteristicClass {
    Trivial,
    Chern1(i64),
    Chern2(i64),
    StiefelWhitney2(u8),
    Pontryagin1(i64),
}

impl PrincipalBundle {
    pub fn trivial(group: GaugeGroup) -> Self {
        Self {
            group,
            instanton_number: 0,
            characteristic_class: CharacteristicClass::Trivial,
        }
    }

    pub fn instanton(group: GaugeGroup, k: i64) -> Self {
        Self {
            group,
            instanton_number: k,
            characteristic_class: CharacteristicClass::Chern2(k),
        }
    }

    pub fn is_trivial(&self) -> bool {
        self.instanton_number == 0 && self.characteristic_class == CharacteristicClass::Trivial
    }

    pub fn admits_global_gauge_fixing(&self) -> bool {
        self.group.is_abelian()
    }
}

impl fmt::Display for PrincipalBundle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_trivial() {
            write!(f, "P({}, trivial)", self.group)
        } else {
            write!(f, "P({}, k={})", self.group, self.instanton_number)
        }
    }
}

pub type Region = BTreeSet<usize>;

#[derive(Debug, Clone)]
pub struct GaugeColor {
    pub region: Region,
    pub bundle: PrincipalBundle,
}

impl GaugeColor {
    pub fn new(region: Region, bundle: PrincipalBundle) -> Self {
        Self { region, bundle }
    }

    pub fn trivial(region: Region, group: GaugeGroup) -> Self {
        Self {
            region,
            bundle: PrincipalBundle::trivial(group),
        }
    }
}

pub struct GaugeLocalObs<T> {
    pub color: GaugeColor,
    pub value: T,
    pub gauge_parity: Parity,
}

#[derive(Debug, Clone)]
pub struct GaugeTransition {
    pub overlap: Region,
    pub patches: (usize, usize),
    pub winding: i64,
    pub is_trivial: bool,
}

pub struct GaugeComposition<T> {
    pub outer: GaugeColor,
    pub inners: Vec<GaugeLocalObs<T>>,
    pub transitions: Vec<GaugeTransition>,
}

pub fn gauge_is_valid<T>(comp: &GaugeComposition<T>) -> bool {
    for inner in &comp.inners {
        if !inner.color.region.is_subset(&comp.outer.region) {
            return false;
        }
    }

    for i in 0..comp.inners.len() {
        for j in (i + 1)..comp.inners.len() {
            if !comp.inners[i]
                .color
                .region
                .is_disjoint(&comp.inners[j].color.region)
            {
                return false;
            }
        }
    }

    let n = comp.inners.len();
    for t in &comp.transitions {
        if t.patches.0 >= n || t.patches.1 >= n {
            return false;
        }
    }

    let transition_map: std::collections::HashMap<(usize, usize), i64> = comp
        .transitions
        .iter()
        .map(|t| (t.patches, t.winding))
        .collect();

    for a in 0..n {
        for b in (a + 1)..n {
            for c in (b + 1)..n {
                let w_ab = transition_map.get(&(a, b)).copied().unwrap_or(0);
                let w_bc = transition_map.get(&(b, c)).copied().unwrap_or(0);
                let w_ac = transition_map.get(&(a, c)).copied().unwrap_or(0);
                if w_ab + w_bc != w_ac {
                    return false;
                }
            }
        }
    }

    true
}

pub fn gauge_compose<T: Clone>(
    comp: &GaugeComposition<T>,
    glue: impl Fn(&[T], &[GaugeTransition]) -> T,
) -> Option<GaugeLocalObs<T>> {
    if !gauge_is_valid(comp) {
        return None;
    }

    let inner_vals: Vec<T> = comp.inners.iter().map(|s| s.value.clone()).collect();
    let combined_parity = comp
        .inners
        .iter()
        .fold(Parity::Even, |acc, obs| acc.compose(obs.gauge_parity));

    Some(GaugeLocalObs {
        color: comp.outer.clone(),
        value: glue(&inner_vals, &comp.transitions),
        gauge_parity: combined_parity,
    })
}

#[derive(Debug, Clone)]
pub struct DescentDatum {
    pub n_patches: usize,
    pub transition_windings: Vec<((usize, usize), i64)>,
    pub group: GaugeGroup,
}

#[derive(Debug, Clone)]
pub struct DescentObstruction {
    pub obstruction_dim: usize,

    pub descent_possible: bool,

    pub n_sectors: u64,

    pub group: GaugeGroup,
}

impl DescentDatum {
    pub fn compute_obstruction(&self) -> DescentObstruction {
        let pi1 = self.group.pi1_order();

        if pi1 == 1 {
            return DescentObstruction {
                obstruction_dim: 0,
                descent_possible: true,
                n_sectors: 1,
                group: self.group.clone(),
            };
        }

        if pi1 == 0 {
            let total_winding: i64 = self.transition_windings.iter().map(|(_, w)| w).sum();
            return DescentObstruction {
                obstruction_dim: if total_winding != 0 { 1 } else { 0 },
                descent_possible: total_winding == 0,
                n_sectors: (total_winding.unsigned_abs() + 1),
                group: self.group.clone(),
            };
        }

        let mut obstruction = 0usize;
        for a in 0..self.n_patches {
            for b in (a + 1)..self.n_patches {
                for c in (b + 1)..self.n_patches {
                    let w_ab = self.get_winding(a, b) % (pi1 as i64);
                    let w_bc = self.get_winding(b, c) % (pi1 as i64);
                    let w_ac = self.get_winding(a, c) % (pi1 as i64);
                    let cocycle_val = (w_ab + w_bc - w_ac).rem_euclid(pi1 as i64);
                    if cocycle_val != 0 {
                        obstruction += 1;
                    }
                }
            }
        }

        let n_sectors = (pi1 as u64).pow(self.betti_1() as u32);

        DescentObstruction {
            obstruction_dim: obstruction,
            descent_possible: obstruction == 0,
            n_sectors,
            group: self.group.clone(),
        }
    }

    fn get_winding(&self, a: usize, b: usize) -> i64 {
        let key = if a < b { (a, b) } else { (b, a) };
        self.transition_windings
            .iter()
            .find(|((x, y), _)| (*x, *y) == key)
            .map(|(_, w)| *w)
            .unwrap_or(0)
    }

    fn betti_1(&self) -> usize {
        let n = self.n_patches;
        let edges: Vec<(usize, usize)> = self
            .transition_windings
            .iter()
            .map(|((a, b), _)| (*a, *b))
            .collect();
        let n_edges = edges.len();

        let mut parent: Vec<usize> = (0..n).collect();
        let mut rank: Vec<u8> = vec![0; n];
        let mut components = n;

        for &(u, v) in &edges {
            let ru = find(&mut parent, u);
            let rv = find(&mut parent, v);
            if ru != rv {
                if rank[ru] < rank[rv] {
                    parent[ru] = rv;
                } else if rank[ru] > rank[rv] {
                    parent[rv] = ru;
                } else {
                    parent[rv] = ru;
                    rank[ru] += 1;
                }
                components -= 1;
            }
        }

        (n_edges + components).saturating_sub(n)
    }
}

fn find(parent: &mut [usize], i: usize) -> usize {
    if parent[i] != i {
        parent[i] = find(parent, parent[i]);
    }
    parent[i]
}

impl fmt::Display for DescentObstruction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.descent_possible {
            write!(
                f,
                "Descent({}, possible, {} sectors)",
                self.group, self.n_sectors
            )
        } else {
            write!(
                f,
                "Descent({}, OBSTRUCTED dim={}, {} sectors)",
                self.group, self.obstruction_dim, self.n_sectors
            )
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_gauge_group_dim() {
        assert_eq!(GaugeGroup::U1.dim(), 1);
        assert_eq!(GaugeGroup::SU(2).dim(), 3);
        assert_eq!(GaugeGroup::SU(3).dim(), 8);
        assert_eq!(GaugeGroup::E8.dim(), 248);
    }

    #[test]
    fn test_gauge_group_rank() {
        assert_eq!(GaugeGroup::SU(3).rank(), 2);
        assert_eq!(GaugeGroup::E8.rank(), 8);
    }

    #[test]
    fn test_abelian() {
        assert!(GaugeGroup::U1.is_abelian());
        assert!(!GaugeGroup::SU(2).is_abelian());
        assert!(!GaugeGroup::SU(3).is_abelian());
    }

    #[test]
    fn test_pi1() {
        assert_eq!(GaugeGroup::SU(2).pi1_order(), 1); // simply connected
        assert_eq!(GaugeGroup::SO(3).pi1_order(), 2); // Z₂
        assert_eq!(GaugeGroup::U1.pi1_order(), 0); // Z (infinite)
    }

    #[test]
    fn test_trivial_bundle() {
        let p = PrincipalBundle::trivial(GaugeGroup::SU(3));
        assert!(p.is_trivial());
        assert!(!p.admits_global_gauge_fixing());
    }

    #[test]
    fn test_instanton_bundle() {
        let p = PrincipalBundle::instanton(GaugeGroup::SU(2), 1);
        assert!(!p.is_trivial());
        assert_eq!(p.instanton_number, 1);
    }

    #[test]
    fn test_u1_admits_gauge_fixing() {
        let p = PrincipalBundle::trivial(GaugeGroup::U1);
        assert!(p.admits_global_gauge_fixing());
    }

    #[test]
    fn test_gauge_composition_valid() {
        let group = GaugeGroup::SU(2);
        let comp = GaugeComposition {
            outer: GaugeColor::trivial((0..6).collect(), group.clone()),
            inners: vec![
                GaugeLocalObs {
                    color: GaugeColor::trivial([0, 1, 2].into_iter().collect(), group.clone()),
                    value: 1.0_f64,
                    gauge_parity: Parity::Even,
                },
                GaugeLocalObs {
                    color: GaugeColor::trivial([3, 4, 5].into_iter().collect(), group.clone()),
                    value: 2.0,
                    gauge_parity: Parity::Even,
                },
            ],
            transitions: vec![],
        };
        assert!(gauge_is_valid(&comp));
    }

    #[test]
    fn test_gauge_composition_invalid_overlap() {
        let group = GaugeGroup::SU(2);
        let comp = GaugeComposition {
            outer: GaugeColor::trivial((0..6).collect(), group.clone()),
            inners: vec![
                GaugeLocalObs {
                    color: GaugeColor::trivial([0, 1, 2].into_iter().collect(), group.clone()),
                    value: 1.0_f64,
                    gauge_parity: Parity::Even,
                },
                GaugeLocalObs {
                    color: GaugeColor::trivial([2, 3, 4].into_iter().collect(), group.clone()),
                    value: 2.0,
                    gauge_parity: Parity::Even,
                },
            ],
            transitions: vec![],
        };
        assert!(!gauge_is_valid(&comp));
    }

    #[test]
    fn test_gauge_compose() {
        let group = GaugeGroup::SU(3);
        let comp = GaugeComposition {
            outer: GaugeColor::trivial((0..4).collect(), group.clone()),
            inners: vec![
                GaugeLocalObs {
                    color: GaugeColor::trivial([0, 1].into_iter().collect(), group.clone()),
                    value: 3.0_f64,
                    gauge_parity: Parity::Even,
                },
                GaugeLocalObs {
                    color: GaugeColor::trivial([2, 3].into_iter().collect(), group.clone()),
                    value: 5.0,
                    gauge_parity: Parity::Even,
                },
            ],
            transitions: vec![],
        };
        let result = gauge_compose(&comp, |vals, _| vals.iter().sum::<f64>());
        assert!(result.is_some());
        assert!((result.unwrap().value - 8.0).abs() < 1e-10);
    }

    #[test]
    fn test_descent_su2_trivial() {
        let datum = DescentDatum {
            n_patches: 3,
            transition_windings: vec![((0, 1), 0), ((1, 2), 0), ((0, 2), 0)],
            group: GaugeGroup::SU(2),
        };
        let obs = datum.compute_obstruction();
        assert!(obs.descent_possible);
        assert_eq!(obs.obstruction_dim, 0);
    }

    #[test]
    fn test_descent_so3_obstructed() {
        let datum = DescentDatum {
            n_patches: 3,
            transition_windings: vec![((0, 1), 1), ((1, 2), 1), ((0, 2), 0)],
            group: GaugeGroup::SO(3),
        };
        let obs = datum.compute_obstruction();
        assert!(obs.descent_possible);
    }

    #[test]
    fn test_descent_so3_with_obstruction() {
        let datum = DescentDatum {
            n_patches: 3,
            transition_windings: vec![((0, 1), 1), ((1, 2), 0), ((0, 2), 0)],
            group: GaugeGroup::SO(3),
        };
        let obs = datum.compute_obstruction();
        assert!(!obs.descent_possible);
        assert!(obs.obstruction_dim > 0);
    }

    #[test]
    fn test_descent_u1_winding() {
        let datum = DescentDatum {
            n_patches: 2,
            transition_windings: vec![((0, 1), 3)],
            group: GaugeGroup::U1,
        };
        let obs = datum.compute_obstruction();
        assert!(!obs.descent_possible);
        assert!(obs.n_sectors > 1);
    }

    #[test]
    fn test_gauge_group_display() {
        assert_eq!(format!("{}", GaugeGroup::SU(3)), "SU(3)");
        assert_eq!(format!("{}", GaugeGroup::E8), "E₈");
        let prod = GaugeGroup::Product(Box::new(GaugeGroup::SU(3)), Box::new(GaugeGroup::SU(2)));
        assert_eq!(format!("{}", prod), "SU(3) × SU(2)");
    }

    #[test]
    fn test_betti_1_triangle_cover() {
        let datum = DescentDatum {
            n_patches: 3,
            transition_windings: vec![((0, 1), 0), ((1, 2), 0), ((0, 2), 0)],
            group: GaugeGroup::SU(2),
        };
        assert_eq!(datum.betti_1(), 1);
    }

    #[test]
    fn test_betti_1_tree_cover() {
        let datum = DescentDatum {
            n_patches: 3,
            transition_windings: vec![((0, 1), 0), ((1, 2), 0)],
            group: GaugeGroup::SU(2),
        };
        assert_eq!(datum.betti_1(), 0);
    }
}
