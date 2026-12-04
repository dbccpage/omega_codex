//! Floor dependency ledger and ten-rule former-closure grammar (`DER-12101`, `DER-12102`).
//!
//! Mirrors `fm/lean/WitnessedDifference/FloorDependencyLedger.lean` and checks the
//! elaborated-expression dependency census over `DER-401` and `DER-800..804`.
//! All arithmetic is exact integer counting; zero floating point is used.

use std::collections::BTreeSet;

/// Finite model of the ten-rule former grammar `ClosedFormer` (`DER-12102`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ClosedFormer {
    /// Atom slot `i` interpreted as a finite carrier of size `atoms[i]`.
    Atom(usize),
    /// One-point carrier `Unit`.
    Unit,
    /// Zero-point carrier `Empty`.
    Empty,
    /// Cartesian product `A × B`.
    Prod(Box<ClosedFormer>, Box<ClosedFormer>),
    /// Function space `A → B` (`|B|^|A|`).
    Arrow(Box<ClosedFormer>, Box<ClosedFormer>),
    /// Subtype `{ x : A // P x }` keeping `kept <= |A|` elements.
    Subtype(Box<ClosedFormer>, usize),
    /// Quotient of `A` into `classes` equivalence classes (`0` iff `|A| == 0`, else `1 <= classes <= |A|`).
    Quot(Box<ClosedFormer>, usize),
    /// Dependent sum over `A` with fibre cardinalities `fibres` (`fibres.len() == |A|`).
    Sigma(Box<ClosedFormer>, Vec<usize>),
    /// Dependent function space over `A` with fibre cardinalities `fibres` (`∏ fibres`).
    Pi(Box<ClosedFormer>, Vec<usize>),
    /// Proof-lift `PLift P` of a truth value (`true` has 1 inhabitant, `false` has 0).
    ProofLift(bool),
}

impl ClosedFormer {
    /// Exact cardinality of a finite `ClosedFormer` under atom sizes `atoms`.
    pub fn cardinality(&self, atoms: &[usize]) -> usize {
        match self {
            ClosedFormer::Atom(i) => atoms[*i],
            ClosedFormer::Unit => 1,
            ClosedFormer::Empty => 0,
            ClosedFormer::Prod(a, b) => a
                .cardinality(atoms)
                .checked_mul(b.cardinality(atoms))
                .expect("ClosedFormer::Prod cardinality overflow"),
            ClosedFormer::Arrow(a, b) => {
                let ca = u32::try_from(a.cardinality(atoms))
                    .expect("ClosedFormer::Arrow exponent exceeds u32");
                let cb = b.cardinality(atoms);
                cb.checked_pow(ca)
                    .expect("ClosedFormer::Arrow cardinality overflow")
            }
            ClosedFormer::Subtype(a, kept) => {
                let ca = a.cardinality(atoms);
                (*kept).min(ca)
            }
            ClosedFormer::Quot(a, classes) => {
                let ca = a.cardinality(atoms);
                if ca == 0 {
                    0
                } else {
                    (*classes).clamp(1, ca)
                }
            }
            ClosedFormer::Sigma(a, fibres) => {
                let ca = a.cardinality(atoms);
                assert_eq!(
                    fibres.len(),
                    ca,
                    "ClosedFormer::Sigma fibre length must match base cardinality"
                );
                fibres
                    .iter()
                    .try_fold(0usize, |acc, &f| acc.checked_add(f))
                    .expect("ClosedFormer::Sigma cardinality overflow")
            }
            ClosedFormer::Pi(a, fibres) => {
                let ca = a.cardinality(atoms);
                assert_eq!(
                    fibres.len(),
                    ca,
                    "ClosedFormer::Pi fibre length must match base cardinality"
                );
                fibres
                    .iter()
                    .try_fold(1usize, |acc, &f| acc.checked_mul(f))
                    .expect("ClosedFormer::Pi cardinality overflow")
            }
            ClosedFormer::ProofLift(holds) => usize::from(*holds),
        }
    }
}

/// Checks that when every atom has cardinality `<= 1`, every small `ClosedFormer`
/// depth-`<= 2` tree has cardinality `<= 1` (`closedFormer_atMostOne`).
pub fn check_at_most_one_closure(atoms: &[usize]) -> bool {
    if atoms.iter().any(|&c| c > 1) {
        return false;
    }
    let mut leaves = vec![
        ClosedFormer::Unit,
        ClosedFormer::Empty,
        ClosedFormer::ProofLift(false),
        ClosedFormer::ProofLift(true),
    ];
    for i in 0..atoms.len() {
        leaves.push(ClosedFormer::Atom(i));
    }
    for x in &leaves {
        if x.cardinality(atoms) > 1 {
            return false;
        }
        for k in 0..=1 {
            if ClosedFormer::Subtype(Box::new(x.clone()), k).cardinality(atoms) > 1 {
                return false;
            }
            if ClosedFormer::Quot(Box::new(x.clone()), k.max(1)).cardinality(atoms) > 1 {
                return false;
            }
        }
        let cx = x.cardinality(atoms);
        for f in [vec![0; cx], vec![1; cx]] {
            if ClosedFormer::Sigma(Box::new(x.clone()), f.clone()).cardinality(atoms) > 1 {
                return false;
            }
            if ClosedFormer::Pi(Box::new(x.clone()), f).cardinality(atoms) > 1 {
                return false;
            }
        }
        for y in &leaves {
            if ClosedFormer::Prod(Box::new(x.clone()), Box::new(y.clone())).cardinality(atoms) > 1 {
                return false;
            }
            if ClosedFormer::Arrow(Box::new(x.clone()), Box::new(y.clone())).cardinality(atoms) > 1
            {
                return false;
            }
        }
    }
    true
}

/// All `3^3 = 27` endomaps `f : {0, 1, 2} -> {0, 1, 2}`.
pub fn all_fin3_maps() -> Vec<[usize; 3]> {
    let mut out = Vec::with_capacity(27);
    for a in 0..3 {
        for b in 0..3 {
            for c in 0..3 {
                out.push([a, b, c]);
            }
        }
    }
    out
}

/// Checks whether `f : {0, 1, 2} -> {0, 1, 2}` is a fixed-point-free involution
/// (`f(f(x)) == x` and `f(x) != x` for all `x`).
pub fn is_free_involution_fin3(f: &[usize; 3]) -> bool {
    (0..3).all(|x| f[x] < 3 && f[f[x]] == x && f[x] != x)
}

/// All `3! = 6` permutations of `{0, 1, 2}`.
pub const FIN3_AUTS: [[usize; 3]; 6] = [
    [0, 1, 2],
    [0, 2, 1],
    [1, 0, 2],
    [1, 2, 0],
    [2, 0, 1],
    [2, 1, 0],
];

/// Checks whether `sel : {0, 1, 2} -> {0, 1, 2}` satisfies `sel(x) != x` and
/// `sigma(sel(x)) == sel(sigma(x))` for every bijection `sigma` of `{0, 1, 2}`.
pub fn is_equivariant_partner_selector_fin3(sel: &[usize; 3]) -> bool {
    let partner_ok = (0..3).all(|x| sel[x] < 3 && sel[x] != x);
    partner_ok
        && FIN3_AUTS
            .iter()
            .all(|sig| (0..3).all(|x| sig[sel[x]] == sel[sig[x]]))
}

/// Summary row for one Lean module in the `DER-12101` elaborated-expression dependency census.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModuleDependencyRow {
    pub node_id: String,
    pub lean_module: String,
    pub constants_scanned: usize,
    pub theorems_scanned: usize,
    pub uses_prop_sort: bool,
    pub uses_eq: bool,
    pub uses_forall_arrow: bool,
    pub uses_quot: bool,
    pub axioms_collected: BTreeSet<String>,
    pub inductive_families: BTreeSet<String>,
    pub external_modules_referenced: BTreeSet<String>,
}

/// Checks that a module dependency row stays within Lean 4.33 constructive host ceiling
/// (`propext`, `Quot.sound`) and records non-empty elaborated constants.
pub fn row_within_constructive_ceiling(row: &ModuleDependencyRow) -> bool {
    if row.constants_scanned == 0 || row.theorems_scanned == 0 {
        return false;
    }
    row.axioms_collected
        .iter()
        .all(|ax| ax == "propext" || ax == "Quot.sound")
}
