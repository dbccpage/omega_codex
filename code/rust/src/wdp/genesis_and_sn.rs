//! Demand accounting, index-versus-profile separation, 2x2 realification, and
//! sample checks of the primitive-difference laws.
//!
//! Port of `code/python/src/wdp/genesis_and_sn.py` (reconstructed from the Python).
//! The law checks (`verify_primitive_difference_laws`, `verify_torsor_and_operations`,
//! `verify_mirror_non_identification`, `verify_zero_equivalence_quotient`) evaluate
//! integer identities on the given samples only; they hold in any abelian group and
//! these functions do not prove them.
//!
//! Dropped, because they returned declared literals and computed nothing:
//! `verify_sn_postnikov_refusal` (pi_0 values and "postnikov_preserves_pi0 = True"),
//! `first_separation_cost_floor` (2, 2, 6, True), `closed_baseline_tree_census`
//! (four "TERMINATED" strings), and `carrier_cut_genesis_witness` (costs 0 and 2).
//! AuthorityEffect: None.

use std::collections::{BTreeMap, BTreeSet};

use num_traits::Zero;

use super::core_types::{invalid, GaussianRational, Matrix, Outcome};

/// One demand step: nxt = (prev - discharged) ∪ born.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DemandAccount {
    pub previous: BTreeSet<String>,
    pub discharged: BTreeSet<String>,
    pub born: BTreeSet<String>,
    pub remaining: BTreeSet<String>,
    pub nxt: BTreeSet<String>,
    pub s: usize,
    pub d: usize,
    pub b: usize,
    pub s_next: usize,
}

/// n(n-1)/2; refuses negative n.
pub fn all_pairs_count(n: i64) -> Outcome<i128> {
    if n < 0 {
        return Err(invalid(format!("Presentation count cannot be negative: {n}")));
    }
    let n = n as i128;
    Ok(n * (n - 1) / 2)
}

/// Discharges only demands present in `prev`, then adds `born`.
pub fn demand_step(
    prev: &BTreeSet<String>,
    discharged: &BTreeSet<String>,
    born: &BTreeSet<String>,
) -> DemandAccount {
    let actual: BTreeSet<String> = prev.intersection(discharged).cloned().collect();
    let remaining: BTreeSet<String> = prev.difference(&actual).cloned().collect();
    let nxt: BTreeSet<String> = remaining.union(born).cloned().collect();
    DemandAccount {
        s: prev.len(),
        d: actual.len(),
        b: born.len(),
        s_next: nxt.len(),
        previous: prev.clone(),
        discharged: actual,
        born: born.clone(),
        remaining,
        nxt,
    }
}

/// Result of [`verify_identity_is_index_not_profile`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IndexProfileWitness {
    pub index_1: i64,
    pub index_2: i64,
    pub profile_1: (i64, &'static str),
    pub profile_2: (i64, &'static str),
    pub distinct_indices: bool,
    pub profiles_coincide: bool,
    pub identity_separated_from_profile: bool,
}

/// Indices 42 and 44 under the profile x -> (x mod 2, "active"): distinct indices,
/// equal profiles.
pub fn verify_identity_is_index_not_profile() -> IndexProfileWitness {
    let (i1, i2) = (42i64, 44i64);
    let profile = |x: i64| (x.rem_euclid(2), "active");
    let (p1, p2) = (profile(i1), profile(i2));
    IndexProfileWitness {
        index_1: i1,
        index_2: i2,
        distinct_indices: i1 != i2,
        profiles_coincide: p1 == p2,
        identity_separated_from_profile: i1 != i2 && p1 == p2,
        profile_1: p1,
        profile_2: p2,
    }
}

/// Realifies A = P + iQ (2x2) into the 4x4 real block matrix [[P, -Q], [Q, P]].
pub fn realify_2x2(a: &[[GaussianRational; 2]; 2]) -> Matrix {
    let p = |i: usize, j: usize| a[i][j].re.clone();
    let q = |i: usize, j: usize| a[i][j].im.clone();
    vec![
        vec![p(0, 0), p(0, 1), -q(0, 0), -q(0, 1)],
        vec![p(1, 0), p(1, 1), -q(1, 0), -q(1, 1)],
        vec![q(0, 0), q(0, 1), p(0, 0), p(0, 1)],
        vec![q(1, 0), q(1, 1), p(1, 0), p(1, 1)],
    ]
}

/// Result of [`verify_primitive_difference_laws`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrimitiveDifferenceLaws {
    pub self_zero_ok: bool,
    pub swap_inv_ok: bool,
    pub chasles_ok: bool,
    pub all_laws_hold: bool,
}

/// On the sample: x - x = 0, x - y = -(y - x), (x - y) + (y - z) = x - z.
pub fn verify_primitive_difference_laws(elements: &[i64]) -> PrimitiveDifferenceLaws {
    let v: Vec<i128> = elements.iter().map(|&x| x as i128).collect();
    let self_zero_ok = v.iter().all(|x| x - x == 0);
    let swap_inv_ok = v.iter().all(|x| v.iter().all(|y| x - y == -(y - x)));
    let chasles_ok = v
        .iter()
        .all(|x| v.iter().all(|y| v.iter().all(|z| (x - y) + (y - z) == x - z)));
    PrimitiveDifferenceLaws {
        self_zero_ok,
        swap_inv_ok,
        chasles_ok,
        all_laws_hold: self_zero_ok && swap_inv_ok && chasles_ok,
    }
}

/// Default sample of the Python: (0, 1, 2, 3).
pub const PRIMITIVE_DIFFERENCE_SAMPLE: [i64; 4] = [0, 1, 2, 3];

/// Result of [`verify_torsor_and_operations`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TorsorCheck {
    pub gauge_invariant: bool,
    pub unique_translation: bool,
    pub torsor_verified: bool,
}

/// On the sample with shifts (-3, 0, 5) and translations (-2, 0, 3):
/// (x + g) - (y + g) = x - y, (y - x) + x = y, (x + d) - x = d.
pub fn verify_torsor_and_operations(elements: &[i64]) -> TorsorCheck {
    let v: Vec<i128> = elements.iter().map(|&x| x as i128).collect();
    let gauge_invariant = [-3i128, 0, 5]
        .iter()
        .all(|g| v.iter().all(|x| v.iter().all(|y| (x + g) - (y + g) == x - y)));
    let unique_translation = v.iter().all(|x| {
        v.iter().all(|y| {
            [-2i128, 0, 3]
                .iter()
                .all(|d| (y - x) + x == *y && (x + d) - x == *d)
        })
    });
    TorsorCheck {
        gauge_invariant,
        unique_translation,
        torsor_verified: gauge_invariant && unique_translation,
    }
}

/// Default sample of the Python: (-2, -1, 0, 1, 2).
pub const TORSOR_SAMPLE: [i64; 5] = [-2, -1, 0, 1, 2];

/// Result of [`verify_mirror_non_identification`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MirrorCheck {
    pub witness_d: i64,
    pub mirror_d: i64,
    pub non_identified: bool,
    pub two_torsion_obstruction: bool,
}

/// For d = 1 in Z: d != -d and d + d != 0.
pub fn verify_mirror_non_identification() -> MirrorCheck {
    let d = 1i64;
    MirrorCheck {
        witness_d: d,
        mirror_d: -d,
        non_identified: d != -d,
        two_torsion_obstruction: d + d != 0,
    }
}

/// Result of [`verify_zero_equivalence_quotient`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZeroEquivalenceCheck {
    pub differences: Vec<i128>,
    pub distinct_quotient_classes: usize,
    pub reflexive_ok: bool,
    pub symmetric_ok: bool,
}

/// Groups pairs (a, b) by b - a and checks the relation "same difference" is
/// reflexive and symmetric on the sample.
pub fn verify_zero_equivalence_quotient(pairs: &[(i64, i64)]) -> ZeroEquivalenceCheck {
    let diffs: Vec<i128> = pairs.iter().map(|&(a, b)| b as i128 - a as i128).collect();
    let n = diffs.len();
    let related: BTreeSet<(usize, usize)> = (0..n)
        .flat_map(|i| (0..n).map(move |j| (i, j)))
        .filter(|&(i, j)| (diffs[i] - diffs[j]).is_zero())
        .collect();
    let classes: BTreeMap<i128, ()> = diffs.iter().map(|d| (*d, ())).collect();
    ZeroEquivalenceCheck {
        distinct_quotient_classes: classes.len(),
        reflexive_ok: (0..n).all(|i| related.contains(&(i, i))),
        symmetric_ok: related.iter().all(|&(i, j)| related.contains(&(j, i))),
        differences: diffs,
    }
}

/// Default sample of the Python: ((1, 1), (2, 5), (4, 7), (3, 3)).
pub const ZERO_EQUIVALENCE_SAMPLE: [(i64, i64); 4] = [(1, 1), (2, 5), (4, 7), (3, 3)];
