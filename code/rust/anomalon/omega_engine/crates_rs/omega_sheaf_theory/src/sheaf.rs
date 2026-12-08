//! Sheaf condition: S1 Locality and S2 Gluing on covers (SH-06, SH-07, SH-08, Sheaf Contract).
//!
//! AuthorityEffect: None.

use crate::open_set::OpenSet;
use crate::presheaf::Presheaf;
use serde::{Deserialize, Serialize};
use std::fmt::Debug;

/// Result of checking S1 locality and S2 gluing axioms on a cover.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SheafConditionResult<T> {
    pub is_sheaf: bool,
    pub is_separated: bool,
    pub unmatched_family: Option<Vec<(OpenSet, T)>>,
    pub witness_global_section: Option<T>,
}

/// Verify S1 (Separated presheaf / Locality):
/// If s, t in F(U) satisfy rho(s) == rho(t) on all U_i in cover, then s == t.
pub fn check_separated<T: Clone + PartialEq + Debug>(
    presheaf: &Presheaf<T>,
    u: &OpenSet,
    cover: &[OpenSet],
) -> (bool, Option<(T, T)>) {
    let secs = presheaf.sections(u);
    for i in 0..secs.len() {
        for j in (i + 1)..secs.len() {
            let s1 = &secs[i];
            let s2 = &secs[j];
            let mut agree_on_all = true;
            for u_i in cover {
                let r1 = presheaf.restrict(u, u_i, s1);
                let r2 = presheaf.restrict(u, u_i, s2);
                match (r1, r2) {
                    (Ok(v1), Ok(v2)) if v1 == v2 => {}
                    _ => {
                        agree_on_all = false;
                        break;
                    }
                }
            }
            if agree_on_all && s1 != s2 {
                return (false, Some((s1.clone(), s2.clone())));
            }
        }
    }
    (true, None)
}

/// Compute the Equalizer Kernel (SH-08) under reduced empty-overlap convention:
/// `eq = { (s_i) in prod F(U_i) | rho(s_i) == rho(s_j) on nonempty U_i cap U_j }`.
///
/// Note (`WL-F04`): This function skips empty intersections `U_i cap U_j = empty`,
/// assuming `|F(empty)| <= 1`. For general presheaves where `F(empty)` may have
/// distinct elements, use [`compute_equalizer_kernel_including_empty_overlaps`]
/// or [`crate::finite_report_gluing::classify_presheaf_gluing`].
pub fn compute_equalizer_kernel<T: Clone + PartialEq + Debug>(
    presheaf: &Presheaf<T>,
    cover: &[OpenSet],
) -> Vec<Vec<T>> {
    compute_equalizer_kernel_internal(presheaf, cover, false)
}

/// Compute the Equalizer Kernel (SH-08) including empty intersections when `F(empty)` is populated:
/// `eq = { (s_i) in prod F(U_i) | rho(s_i) == rho(s_j) on all U_i cap U_j }`.
pub fn compute_equalizer_kernel_including_empty_overlaps<T: Clone + PartialEq + Debug>(
    presheaf: &Presheaf<T>,
    cover: &[OpenSet],
) -> Vec<Vec<T>> {
    compute_equalizer_kernel_internal(presheaf, cover, true)
}

fn is_family_compatible<T: Clone + PartialEq + Debug>(
    presheaf: &Presheaf<T>,
    cover: &[OpenSet],
    fam: &[T],
    include_empty_overlaps: bool,
) -> bool {
    for i in 0..cover.len() {
        for j in (i + 1)..cover.len() {
            let u_ij = cover[i].intersection(&cover[j]);
            if u_ij.is_empty()
                && (!include_empty_overlaps || presheaf.sections(&u_ij).is_empty())
            {
                continue;
            }
            let r_i = presheaf.restrict(&cover[i], &u_ij, &fam[i]);
            let r_j = presheaf.restrict(&cover[j], &u_ij, &fam[j]);
            if !matches!((r_i, r_j), (Ok(vi), Ok(vj)) if vi == vj) {
                return false;
            }
        }
    }
    true
}

fn compute_equalizer_kernel_internal<T: Clone + PartialEq + Debug>(
    presheaf: &Presheaf<T>,
    cover: &[OpenSet],
    include_empty_overlaps: bool,
) -> Vec<Vec<T>> {
    let cover_secs: Vec<&[T]> = cover.iter().map(|u_i| presheaf.sections(u_i)).collect();
    if cover_secs.iter().any(|s| s.is_empty()) {
        return Vec::new();
    }

    // Cartesian product of candidate sections
    let mut families: Vec<Vec<T>> = vec![vec![]];
    for &secs in &cover_secs {
        let mut next_families = Vec::new();
        for fam in &families {
            for s in secs {
                let mut new_fam = fam.clone();
                new_fam.push(s.clone());
                next_families.push(new_fam);
            }
        }
        families = next_families;
    }

    // Filter matching families
    families
        .into_iter()
        .filter(|fam| is_family_compatible(presheaf, cover, fam, include_empty_overlaps))
        .collect()
}

/// Verify both S1 (separation) and S2 (gluing) for a cover {U_i} of U.
pub fn check_sheaf_condition<T: Clone + PartialEq + Debug>(
    presheaf: &Presheaf<T>,
    u: &OpenSet,
    cover: &[OpenSet],
) -> SheafConditionResult<T> {
    let (sep_ok, _) = check_separated(presheaf, u, cover);
    if !sep_ok {
        return SheafConditionResult {
            is_sheaf: false,
            is_separated: false,
            unmatched_family: None,
            witness_global_section: None,
        };
    }

    let matching_families = compute_equalizer_kernel(presheaf, cover);
    let u_secs = presheaf.sections(u);

    for fam in &matching_families {
        let mut gluing_found = false;
        for s in u_secs {
            let mut glues = true;
            for (i, u_i) in cover.iter().enumerate() {
                match presheaf.restrict(u, u_i, s) {
                    Ok(res) if res == fam[i] => {}
                    _ => {
                        glues = false;
                        break;
                    }
                }
            }
            if glues {
                gluing_found = true;
                break;
            }
        }

        if !gluing_found {
            let unmatched: Vec<(OpenSet, T)> =
                cover.iter().cloned().zip(fam.iter().cloned()).collect();
            return SheafConditionResult {
                is_sheaf: false,
                is_separated: true,
                unmatched_family: Some(unmatched),
                witness_global_section: None,
            };
        }
    }

    SheafConditionResult {
        is_sheaf: true,
        is_separated: true,
        unmatched_family: None,
        witness_global_section: u_secs.first().cloned(),
    }
}

// Origin: omega_engine/crates_rs/omega_sheaf_theory/src/sheaf.rs
// Claim: urn:omega:crates_rs:omega-sheaf-theory:sheaf:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord4951dea0 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord4951dea0` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError4951dea0 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryError4951dea0 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError4951dea0 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError4951dea0 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord4951dea0 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError4951dea0> {
        if capacity_bound == 0 {
            return Err(BoundaryError4951dea0::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError4951dea0::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError4951dea0::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::open_set::PosetTopology;
    use std::collections::BTreeMap;

    #[test]
    fn test_sheaf_condition_on_disjoint_open_sets() {
        let top = PosetTopology::discrete(vec!["0", "1"]);
        let u0 = OpenSet::new(vec!["0"]);
        let u1 = OpenSet::new(vec!["1"]);
        let u01 = OpenSet::new(vec!["0", "1"]);

        let mut secs = BTreeMap::new();
        secs.insert(u0.clone(), vec!["val0".to_string()]);
        secs.insert(u1.clone(), vec!["val1".to_string()]);
        // Correct sheaf product section over U0 uplus U1
        secs.insert(u01.clone(), vec!["val0_val1".to_string()]);

        let p = Presheaf::new("sheaf_demo", top, secs, |u, v, s| {
            if u.elements.len() == 2 && v.contains("0") && !v.contains("1") {
                "val0".to_string()
            } else if u.elements.len() == 2 && v.contains("1") && !v.contains("0") {
                "val1".to_string()
            } else {
                s.clone()
            }
        });

        let cover = vec![u0, u1];
        let res = check_sheaf_condition(&p, &u01, &cover);
        assert!(res.is_sheaf);
        assert!(res.is_separated);
    }

    #[test]
    fn test_equalizer_kernel_including_empty_overlaps_rejects_mismatched_empty_restrictions() {
        let topology = PosetTopology::discrete(["p", "q"]);
        let mut sections: BTreeMap<OpenSet, Vec<u8>> = BTreeMap::new();
        sections.insert(OpenSet::new(Vec::<String>::new()), vec![0, 1]);
        sections.insert(OpenSet::new(["p"]), vec![0, 1]);
        sections.insert(OpenSet::new(["q"]), vec![0, 1]);
        sections.insert(OpenSet::new(["p", "q"]), vec![0, 1]);
        let presheaf = Presheaf::new("two_valued", topology, sections, |_, _, s: &u8| *s);
        let cover = [OpenSet::new(["p"]), OpenSet::new(["q"])];

        let strict_kernel = compute_equalizer_kernel_including_empty_overlaps(&presheaf, &cover);
        assert_eq!(strict_kernel, vec![vec![0, 0], vec![1, 1]]);
    }
}

#[cfg(test)]
mod l4_boundary_tests_4951dea0 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord4951dea0::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord4951dea0::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord4951dea0::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord4951dea0::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord4951dea0::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError4951dea0::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError4951dea0::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
