// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l108__mmo_consist.rs bytes=4399 sha256=5d9ddc92aa81877fa0bb30255881188293a6d5bd27dafbdda29bcba927f43850
//! --- yaml
//! title: mmo_consist
//! file_name: mmo_consist.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l108/mmo_consist.rs
//! status: Coal
//! invariance_level: Tier 9
//! logic_system: L1 Coboundary Norm
//! lambda: L108
//! substrate: Rust
//! version: 1
//! ---

use crate::ascent::lambdas::l151::uros::topos::Presheaf as UrosPresheaf;

pub struct MmoPresheaf {
    pub covering_relations: Vec<(usize, usize)>,
}

pub fn compute_l1_coboundary_norm(presheaf: &MmoPresheaf, section_values: &[f64]) -> f64 {
    // Evaluate across all poset covering edges: delta_e(s) = r_{b,a}(s(b)) - s(a)
    // L1 coboundary norm = sum of |delta_e(s)| over all edges e = (a, b)
    presheaf
        .covering_relations
        .iter()
        .fold(0.0_f64, |acc, (a, b)| {
            let sa = section_values.get(*a).copied().unwrap_or(0.0);
            let sb = section_values.get(*b).copied().unwrap_or(0.0);

            // TODO: Replace identity restriction with proper presheaf restriction map r_{b,a}
            // Currently using identity: r_{b,a}(s_b) = s_b
            // Full implementation requires UrosPresheaf trait integration
            let restricted_sb = sb;

            acc + (sa - restricted_sb).abs()
        })
}

/// L108_mmo_consist: Verification Morphism.
///
/// This Lambda executes the SOT checks across inter-domain projections.
/// If `|| \delta \sigma ||_1 > 0`, it means the projection from the complex state
/// to the simpler manifold encountered non-linear obstruction.
#[derive(Debug)]
pub struct LambdaCoboundaryMetric;

impl LambdaCoboundaryMetric {
    /// Executes the Verification Morphism
    ///
    /// The `_presheaf` parameter carries the UrosPresheaf topology from which
    /// covering relations should be extracted. Currently deferred: a mock
    /// MmoPresheaf with a single edge (0,1) is used instead. Once the
    /// UrosPresheaf -> MmoPresheaf functor is implemented (extracting the
    /// covering relation poset from the enum variants), this parameter will
    /// drive the actual coboundary computation.
    pub fn verify_projection_consistency(
        _presheaf: &UrosPresheaf,
        pre_projection: &[f64],
        post_projection: &[f64],
    ) -> Result<(), String> {
        // TODO: Derive covering_relations from _presheaf topology.
        // The UrosPresheaf enum (Base, Compress, Expand, MetaTrans, RepSwitch)
        // encodes structural layers whose edges should map to MmoPresheaf relations.
        let mock_p = MmoPresheaf {
            covering_relations: vec![(0, 1)],
        };
        let pre_obstruction = compute_l1_coboundary_norm(&mock_p, pre_projection);
        let post_obstruction = compute_l1_coboundary_norm(&mock_p, post_projection);

        // Single Obstruction Theory:
        // A projection creating logical inconsistency will inflate the coboundary norm.
        if (post_obstruction - pre_obstruction).abs() > 1e-7 {
            return Err(format!(
                "SOT L1-Rigidity Violation: Projection hallucinated structural components. {} != {}",
                post_obstruction, pre_obstruction
            ));
        }

        Ok(())
    }
}

// -----------------------------------------------------------------
// Unit Tests
// -----------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_perfect_section_glue() {
        // A line graph A -> B -> C
        let p = MmoPresheaf {
            covering_relations: vec![(0, 1), (1, 2)],
        };
        // A perfectly constant section
        let s = vec![5.0, 5.0, 5.0];
        let obstruction = compute_l1_coboundary_norm(&p, &s);

        // Perfect local agreement -> 0.0 obstruction
        assert!((obstruction - 0.0).abs() < 1e-10);
    }

    #[test]
    fn test_projection_obstruction() {
        // A line graph A -> B -> C
        let p = MmoPresheaf {
            covering_relations: vec![(0, 1), (1, 2)],
        };
        // A discontinuous section (obstructed projection)
        let s = vec![5.0, 10.0, 5.0];
        let obstruction = compute_l1_coboundary_norm(&p, &s);

        // Discontinuous jumps: |10-5| + |5-10| = 10.0
        assert!((obstruction - 10.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l108__mmo_consist.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__mmo_consist.rs bytes=2115 sha256=b1330742675d8ba2cb17eec3b2591c92488d42bb597941c91e513c5d46f839c3

use crate::ascent::lambdas::l151::uros::topos::Presheaf as UrosPresheaf;

pub struct MmoPresheaf {
    pub covering_relations: Vec<(usize, usize)>,
}

pub fn compute_l1_coboundary_norm(presheaf: &MmoPresheaf, section_values: &[f64]) -> f64 {
    presheaf
        .covering_relations
        .iter()
        .fold(0.0_f64, |acc, (a, b)| {
            let sa = section_values.get(*a).copied().unwrap_or(0.0);
            let sb = section_values.get(*b).copied().unwrap_or(0.0);

            let restricted_sb = sb;

            acc + (sa - restricted_sb).abs()
        })
}

#[derive(Debug)]
pub struct LambdaCoboundaryMetric;

impl LambdaCoboundaryMetric {
    pub fn verify_projection_consistency(
        _presheaf: &UrosPresheaf,
        pre_projection: &[f64],
        post_projection: &[f64],
    ) -> Result<(), String> {
        let mock_p = MmoPresheaf {
            covering_relations: vec![(0, 1)],
        };
        let pre_obstruction = compute_l1_coboundary_norm(&mock_p, pre_projection);
        let post_obstruction = compute_l1_coboundary_norm(&mock_p, post_projection);

        if (post_obstruction - pre_obstruction).abs() > 1e-7 {
            return Err(format!(
                "SOT L1-Rigidity Violation: Projection hallucinated structural components. {} != {}",
                post_obstruction, pre_obstruction
            ));
        }

        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_perfect_section_glue() {
        let p = MmoPresheaf {
            covering_relations: vec![(0, 1), (1, 2)],
        };
        let s = vec![5.0, 5.0, 5.0];
        let obstruction = compute_l1_coboundary_norm(&p, &s);

        assert!((obstruction - 0.0).abs() < 1e-10);
    }

    #[test]
    fn test_projection_obstruction() {
        let p = MmoPresheaf {
            covering_relations: vec![(0, 1), (1, 2)],
        };
        let s = vec![5.0, 10.0, 5.0];
        let obstruction = compute_l1_coboundary_norm(&p, &s);

        assert!((obstruction - 10.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__mmo_consist.rs
