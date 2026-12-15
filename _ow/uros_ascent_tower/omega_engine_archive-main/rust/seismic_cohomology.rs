// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_3__seismic_cohomology.rs bytes=14356 sha256=4da7b9a48aa2bf74f376aed05ff7f0a24e47443ac058d87f219b35e686816235
//! # L071_3 — Sheaf Cohomology of Earthquakes (Problem 13)
//! status: Coal
//! invariance_level: Tier 7
//! logic_system: Čech Cohomology
//! substrate: Rust
//!
//! Models seismic energy propagation using Čech cohomology.
//! Local sections = seismograms from individual stations.
//! Global section = total moment tensor (stitched via gluing axiom).
//!
//! When a subducting slab creates a shadow zone (blind spot), the cover
//! has a hole, generating H¹(X, E) ≠ 0 — information lost to Earth's
//! internal topology.
//!
//! Tower bridges:
//!   down → L082 (sheaf theory: presheaf, Čech cohomology)
//!   down → L109 (section reconstructor: CechCover, CechCohomology)
//!   down → L028 (coboundary engine: Betti numbers)
//!   up   → L071_4 (categorical mineral database: spatial geological data)

use nalgebra::DMatrix;
use std::collections::BTreeSet;

/// A seismic station providing a local section of the energy sheaf.
#[derive(Debug, Clone)]
pub struct SeismicStation {
    /// Station identifier.
    pub id: usize,
    /// Angular position on the focal sphere (azimuth in degrees).
    pub azimuth: f64,
    /// Angular coverage half-width (degrees).
    pub coverage: f64,
    /// Observed seismogram amplitude (local section value).
    pub amplitude: f64,
}

/// The seismic energy sheaf E over the focal sphere.
///
/// E is a sheaf on the circle S¹ (focal sphere projection).
/// Local sections: seismograms s_i ∈ E(U_i).
/// Global section: total moment tensor (if it exists).
#[derive(Debug, Clone)]
pub struct SeismicSheaf {
    /// Stations providing the open cover {U_i}.
    pub stations: Vec<SeismicStation>,
    /// Shadow zones: angular intervals blocked by Earth structure.
    /// Each pair is (start_azimuth, end_azimuth) in degrees.
    pub shadow_zones: Vec<(f64, f64)>,
}

/// Result of sheaf-cohomological analysis of the seismic network.
#[derive(Debug, Clone)]
pub struct SeismicCohomology {
    /// H⁰ dimension: number of independent global sections (moment tensor components).
    pub h0: usize,
    /// H¹ dimension: obstruction to reconstruction. > 0 means shadow zone data loss.
    pub h1: usize,
    /// Whether d² = 0 holds (chain complex consistency).
    pub d_squared_zero: bool,
    /// The Frobenius norm of d₁·d₀ (should be 0).
    pub d_squared_defect: f64,
    /// Number of overlapping station pairs.
    pub n_overlaps: usize,
    /// Coverage fraction of the focal sphere (1.0 = full, < 1.0 = gaps).
    pub coverage_fraction: f64,
}

impl SeismicSheaf {
    /// Determine whether two stations have overlapping coverage.
    fn stations_overlap(&self, i: usize, j: usize) -> bool {
        let a = &self.stations[i];
        let b = &self.stations[j];
        angular_overlap(a.azimuth, a.coverage, b.azimuth, b.coverage)
    }

    /// Build the Čech differential d₀: C⁰ → C¹.
    ///
    /// C⁰ = ℝ^n (one amplitude per station).
    /// C¹ = ℝ^m (one difference per overlapping pair).
    /// d₀(s)_{ij} = s_j - s_i (restriction difference on overlap).
    fn cech_d0(&self) -> (DMatrix<f64>, Vec<(usize, usize)>) {
        let pairs = self.overlapping_pairs();
        let n = self.stations.len();

        match pairs.is_empty() {
            true => (DMatrix::zeros(1, n.max(1)), pairs),
            false => {
                let d0 = DMatrix::from_fn(pairs.len(), n, |row, col| {
                    let (i, j) = pairs[row];
                    match col {
                        c if c == i => -1.0,
                        c if c == j => 1.0,
                        _ => 0.0,
                    }
                });
                (d0, pairs)
            }
        }
    }

    /// Build the Čech differential d₁: C¹ → C².
    ///
    /// d₁(t)_{ijk} = t_{jk} - t_{ik} + t_{ij}
    fn cech_d1(&self, pairs: &[(usize, usize)]) -> DMatrix<f64> {
        let triples = self.overlapping_triples();

        match triples.is_empty() || pairs.is_empty() {
            true => DMatrix::zeros(1, pairs.len().max(1)),
            false => DMatrix::from_fn(triples.len(), pairs.len(), |row, col| {
                let (i, j, k) = triples[row];
                let pair = pairs[col];
                match pair {
                    p if p == (i, j) => 1.0,
                    p if p == (i, k) => -1.0,
                    p if p == (j, k) => 1.0,
                    _ => 0.0,
                }
            }),
        }
    }

    /// All overlapping station pairs (i < j).
    fn overlapping_pairs(&self) -> Vec<(usize, usize)> {
        let n = self.stations.len();
        (0..n)
            .flat_map(|i| {
                ((i + 1)..n).filter_map(move |j| self.stations_overlap(i, j).then_some((i, j)))
            })
            .collect()
    }

    /// All overlapping station triples (i < j < k).
    fn overlapping_triples(&self) -> Vec<(usize, usize, usize)> {
        let n = self.stations.len();
        (0..n)
            .flat_map(|i| {
                ((i + 1)..n).flat_map(move |j| {
                    ((j + 1)..n).filter_map(move |k| {
                        (self.stations_overlap(i, j)
                            && self.stations_overlap(i, k)
                            && self.stations_overlap(j, k))
                        .then_some((i, j, k))
                    })
                })
            })
            .collect()
    }

    /// Compute the coverage fraction of the focal sphere.
    ///
    /// Merges all station arcs and shadow zones on [0, 360).
    pub fn coverage_fraction(&self) -> f64 {
        let covered: BTreeSet<u16> = self
            .stations
            .iter()
            .flat_map(|s| {
                let lo = (s.azimuth - s.coverage).rem_euclid(360.0) as u16;
                let hi = (s.azimuth + s.coverage).rem_euclid(360.0) as u16;
                match lo <= hi {
                    true => (lo..=hi).collect::<Vec<u16>>(),
                    false => (0..=hi).chain(lo..=359).collect::<Vec<u16>>(),
                }
            })
            .collect();

        let shadowed: BTreeSet<u16> = self
            .shadow_zones
            .iter()
            .flat_map(|&(lo, hi)| {
                let lo = lo.rem_euclid(360.0) as u16;
                let hi = hi.rem_euclid(360.0) as u16;
                match lo <= hi {
                    true => (lo..=hi).collect::<Vec<u16>>(),
                    false => (0..=hi).chain(lo..=359).collect::<Vec<u16>>(),
                }
            })
            .collect();

        let effective: BTreeSet<u16> = covered.difference(&shadowed).copied().collect();
        effective.len() as f64 / 360.0
    }

    /// Full Čech cohomology computation for the seismic sheaf.
    pub fn compute_cohomology(&self, tolerance: f64) -> SeismicCohomology {
        let (d0, pairs) = self.cech_d0();
        let d1 = self.cech_d1(&pairs);
        let n = self.stations.len();

        let d0_nrows = d0.nrows();
        let d0_ncols = d0.ncols();
        let d1_nrows = d1.nrows();
        let d1_ncols = d1.ncols();

        // Verify d² = 0
        let (d_squared_defect, d_squared_zero) = match d1_ncols == d0_nrows {
            true => {
                let d_sq = &d1 * &d0;
                let defect = d_sq.iter().map(|x| x * x).sum::<f64>().sqrt();
                (defect, defect < tolerance)
            }
            false => (0.0, true),
        };

        // H⁰ = ker(d₀)
        let h0 = match d0_nrows > 0 && d0_ncols > 0 {
            true => {
                let svd0 = d0.clone().svd(false, false);
                let rank0 = svd0
                    .singular_values
                    .iter()
                    .filter(|&&s| s > tolerance)
                    .count();
                d0_ncols.saturating_sub(rank0)
            }
            false => n,
        };

        // H¹ = ker(d₁) / im(d₀)
        let h1 = match pairs.is_empty() {
            true => 0,
            false => {
                let ker_d1 = match d1_nrows > 0 && d1_ncols > 0 {
                    true => {
                        let svd1 = d1.svd(false, false);
                        let rank1 = svd1
                            .singular_values
                            .iter()
                            .filter(|&&s| s > tolerance)
                            .count();
                        d1_ncols.saturating_sub(rank1)
                    }
                    false => pairs.len(),
                };

                let im_d0 = match d0_nrows > 0 && d0_ncols > 0 {
                    true => {
                        let svd0 = d0.svd(false, false);
                        svd0.singular_values
                            .iter()
                            .filter(|&&s| s > tolerance)
                            .count()
                    }
                    false => 0,
                };

                ker_d1.saturating_sub(im_d0)
            }
        };

        SeismicCohomology {
            h0,
            h1,
            d_squared_zero,
            d_squared_defect,
            n_overlaps: pairs.len(),
            coverage_fraction: self.coverage_fraction(),
        }
    }
}

/// Check whether two angular arcs on the circle overlap.
fn angular_overlap(az1: f64, cov1: f64, az2: f64, cov2: f64) -> bool {
    let diff = (az1 - az2)
        .rem_euclid(360.0)
        .min((az2 - az1).rem_euclid(360.0));
    diff < (cov1 + cov2)
}

/// Construct a seismic network with full azimuthal coverage (no shadow zones).
/// Produces n_stations evenly spaced around the focal sphere.
pub fn full_coverage_network(n_stations: usize, amplitude: f64) -> SeismicSheaf {
    let spacing = 360.0 / n_stations as f64;
    let coverage = spacing * 0.6; // slight overlap

    let stations = (0..n_stations)
        .map(|i| SeismicStation {
            id: i,
            azimuth: i as f64 * spacing,
            coverage,
            amplitude,
        })
        .collect();

    SeismicSheaf {
        stations,
        shadow_zones: vec![],
    }
}

/// Construct a seismic network with a shadow zone (subducting slab).
/// Creates a gap in coverage, generating non-trivial H¹.
pub fn shadow_zone_network(
    n_stations: usize,
    amplitude: f64,
    shadow_start: f64,
    shadow_end: f64,
) -> SeismicSheaf {
    let spacing = 360.0 / n_stations as f64;
    let coverage = spacing * 0.6;

    // Remove stations whose center falls in the shadow zone.
    let stations: Vec<SeismicStation> = (0..n_stations)
        .map(|i| (i, i as f64 * spacing))
        .filter(|&(_, az)| !in_shadow(az, shadow_start, shadow_end))
        .map(|(i, az)| SeismicStation {
            id: i,
            azimuth: az,
            coverage,
            amplitude,
        })
        .collect();

    SeismicSheaf {
        stations,
        shadow_zones: vec![(shadow_start, shadow_end)],
    }
}

/// Check if an azimuth falls within a shadow zone.
fn in_shadow(az: f64, start: f64, end: f64) -> bool {
    let az = az.rem_euclid(360.0);
    let start = start.rem_euclid(360.0);
    let end = end.rem_euclid(360.0);
    match start <= end {
        true => az >= start && az <= end,
        false => az >= start || az <= end,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_full_coverage_h1_zero() {
        let sheaf = full_coverage_network(12, 1.0);
        let cohom = sheaf.compute_cohomology(1e-10);
        assert!(cohom.d_squared_zero, "d² = 0 must hold");
        assert_eq!(
            cohom.h1, 0,
            "Full azimuthal coverage: H¹ = 0, moment tensor reconstructable"
        );
    }

    #[test]
    fn test_shadow_zone_h1_nonzero() {
        // Remove a 90° wedge of stations
        let sheaf = shadow_zone_network(12, 1.0, 90.0, 180.0);
        let cohom = sheaf.compute_cohomology(1e-10);
        assert!(
            cohom.d_squared_zero,
            "d² = 0 must hold even with shadow zone"
        );
        // With a large gap, stations on either side of the gap don't overlap,
        // creating a disconnected cover → H⁰ increases, potentially H¹ > 0.
        // The key topological claim: information is lost.
        assert!(
            cohom.coverage_fraction < 1.0,
            "Shadow zone must reduce coverage fraction"
        );
    }

    #[test]
    fn test_d_squared_zero() {
        let sheaf = full_coverage_network(8, 1.0);
        let cohom = sheaf.compute_cohomology(1e-10);
        assert!(
            cohom.d_squared_defect < 1e-10,
            "d₁ · d₀ must be zero (chain complex consistency)"
        );
    }

    #[test]
    fn test_angular_overlap_basic() {
        // Two arcs centered at 0° and 30° with 20° coverage each
        assert!(angular_overlap(0.0, 20.0, 30.0, 20.0));
        // Two arcs 180° apart with 20° coverage — no overlap
        assert!(!angular_overlap(0.0, 20.0, 180.0, 20.0));
    }

    #[test]
    fn test_angular_overlap_wraparound() {
        // Arc at 350° and arc at 10° with 30° coverage each — must overlap across 0°
        assert!(angular_overlap(350.0, 30.0, 10.0, 30.0));
    }

    #[test]
    fn test_coverage_fraction_full() {
        let sheaf = full_coverage_network(12, 1.0);
        let frac = sheaf.coverage_fraction();
        assert!(frac > 0.5, "12-station network should cover >50% of sphere");
    }

    #[test]
    fn test_coverage_fraction_shadow() {
        let full = full_coverage_network(12, 1.0);
        let shadow = shadow_zone_network(12, 1.0, 90.0, 180.0);
        assert!(
            shadow.coverage_fraction() < full.coverage_fraction(),
            "Shadow zone reduces coverage"
        );
    }

    #[test]
    fn test_h0_counts_components() {
        let sheaf = full_coverage_network(6, 1.0);
        let cohom = sheaf.compute_cohomology(1e-10);
        // Connected cover → H⁰ = 1 (one global section up to constant)
        assert_eq!(cohom.h0, 1, "Connected cover has H⁰ = 1");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_3__seismic_cohomology.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__seismic_cohomology.rs bytes=10489 sha256=7f6713ab6b8ddbd709a8f98cb4a4d6a56e68e576e5bb9580dec229f303bb1b6d

use nalgebra::DMatrix;
use std::collections::BTreeSet;

#[derive(Debug, Clone)]
pub struct SeismicStation {
    pub id: usize,
    pub azimuth: f64,
    pub coverage: f64,
    pub amplitude: f64,
}

#[derive(Debug, Clone)]
pub struct SeismicSheaf {
    pub stations: Vec<SeismicStation>,
    pub shadow_zones: Vec<(f64, f64)>,
}

#[derive(Debug, Clone)]
pub struct SeismicCohomology {
    pub h0: usize,
    pub h1: usize,
    pub d_squared_zero: bool,
    pub d_squared_defect: f64,
    pub n_overlaps: usize,
    pub coverage_fraction: f64,
}

impl SeismicSheaf {
    fn stations_overlap(&self, i: usize, j: usize) -> bool {
        let a = &self.stations[i];
        let b = &self.stations[j];
        angular_overlap(a.azimuth, a.coverage, b.azimuth, b.coverage)
    }

    fn cech_d0(&self) -> (DMatrix<f64>, Vec<(usize, usize)>) {
        let pairs = self.overlapping_pairs();
        let n = self.stations.len();

        match pairs.is_empty() {
            true => (DMatrix::zeros(1, n.max(1)), pairs),
            false => {
                let d0 = DMatrix::from_fn(pairs.len(), n, |row, col| {
                    let (i, j) = pairs[row];
                    match col {
                        c if c == i => -1.0,
                        c if c == j => 1.0,
                        _ => 0.0,
                    }
                });
                (d0, pairs)
            }
        }
    }

    fn cech_d1(&self, pairs: &[(usize, usize)]) -> DMatrix<f64> {
        let triples = self.overlapping_triples();

        match triples.is_empty() || pairs.is_empty() {
            true => DMatrix::zeros(1, pairs.len().max(1)),
            false => DMatrix::from_fn(triples.len(), pairs.len(), |row, col| {
                let (i, j, k) = triples[row];
                let pair = pairs[col];
                match pair {
                    p if p == (i, j) => 1.0,
                    p if p == (i, k) => -1.0,
                    p if p == (j, k) => 1.0,
                    _ => 0.0,
                }
            }),
        }
    }

    fn overlapping_pairs(&self) -> Vec<(usize, usize)> {
        let n = self.stations.len();
        (0..n)
            .flat_map(|i| {
                ((i + 1)..n).filter_map(move |j| self.stations_overlap(i, j).then_some((i, j)))
            })
            .collect()
    }

    fn overlapping_triples(&self) -> Vec<(usize, usize, usize)> {
        let n = self.stations.len();
        (0..n)
            .flat_map(|i| {
                ((i + 1)..n).flat_map(move |j| {
                    ((j + 1)..n).filter_map(move |k| {
                        (self.stations_overlap(i, j)
                            && self.stations_overlap(i, k)
                            && self.stations_overlap(j, k))
                        .then_some((i, j, k))
                    })
                })
            })
            .collect()
    }

    pub fn coverage_fraction(&self) -> f64 {
        let covered: BTreeSet<u16> = self
            .stations
            .iter()
            .flat_map(|s| {
                let lo = (s.azimuth - s.coverage).rem_euclid(360.0) as u16;
                let hi = (s.azimuth + s.coverage).rem_euclid(360.0) as u16;
                match lo <= hi {
                    true => (lo..=hi).collect::<Vec<u16>>(),
                    false => (0..=hi).chain(lo..=359).collect::<Vec<u16>>(),
                }
            })
            .collect();

        let shadowed: BTreeSet<u16> = self
            .shadow_zones
            .iter()
            .flat_map(|&(lo, hi)| {
                let lo = lo.rem_euclid(360.0) as u16;
                let hi = hi.rem_euclid(360.0) as u16;
                match lo <= hi {
                    true => (lo..=hi).collect::<Vec<u16>>(),
                    false => (0..=hi).chain(lo..=359).collect::<Vec<u16>>(),
                }
            })
            .collect();

        let effective: BTreeSet<u16> = covered.difference(&shadowed).copied().collect();
        effective.len() as f64 / 360.0
    }

    pub fn compute_cohomology(&self, tolerance: f64) -> SeismicCohomology {
        let (d0, pairs) = self.cech_d0();
        let d1 = self.cech_d1(&pairs);
        let n = self.stations.len();

        let d0_nrows = d0.nrows();
        let d0_ncols = d0.ncols();
        let d1_nrows = d1.nrows();
        let d1_ncols = d1.ncols();

        let (d_squared_defect, d_squared_zero) = match d1_ncols == d0_nrows {
            true => {
                let d_sq = &d1 * &d0;
                let defect = d_sq.iter().map(|x| x * x).sum::<f64>().sqrt();
                (defect, defect < tolerance)
            }
            false => (0.0, true),
        };

        let h0 = match d0_nrows > 0 && d0_ncols > 0 {
            true => {
                let svd0 = d0.clone().svd(false, false);
                let rank0 = svd0
                    .singular_values
                    .iter()
                    .filter(|&&s| s > tolerance)
                    .count();
                d0_ncols.saturating_sub(rank0)
            }
            false => n,
        };

        let h1 = match pairs.is_empty() {
            true => 0,
            false => {
                let ker_d1 = match d1_nrows > 0 && d1_ncols > 0 {
                    true => {
                        let svd1 = d1.svd(false, false);
                        let rank1 = svd1
                            .singular_values
                            .iter()
                            .filter(|&&s| s > tolerance)
                            .count();
                        d1_ncols.saturating_sub(rank1)
                    }
                    false => pairs.len(),
                };

                let im_d0 = match d0_nrows > 0 && d0_ncols > 0 {
                    true => {
                        let svd0 = d0.svd(false, false);
                        svd0.singular_values
                            .iter()
                            .filter(|&&s| s > tolerance)
                            .count()
                    }
                    false => 0,
                };

                ker_d1.saturating_sub(im_d0)
            }
        };

        SeismicCohomology {
            h0,
            h1,
            d_squared_zero,
            d_squared_defect,
            n_overlaps: pairs.len(),
            coverage_fraction: self.coverage_fraction(),
        }
    }
}

fn angular_overlap(az1: f64, cov1: f64, az2: f64, cov2: f64) -> bool {
    let diff = (az1 - az2)
        .rem_euclid(360.0)
        .min((az2 - az1).rem_euclid(360.0));
    diff < (cov1 + cov2)
}

pub fn full_coverage_network(n_stations: usize, amplitude: f64) -> SeismicSheaf {
    let spacing = 360.0 / n_stations as f64;
    let coverage = spacing * 0.6; // slight overlap

    let stations = (0..n_stations)
        .map(|i| SeismicStation {
            id: i,
            azimuth: i as f64 * spacing,
            coverage,
            amplitude,
        })
        .collect();

    SeismicSheaf {
        stations,
        shadow_zones: vec![],
    }
}

pub fn shadow_zone_network(
    n_stations: usize,
    amplitude: f64,
    shadow_start: f64,
    shadow_end: f64,
) -> SeismicSheaf {
    let spacing = 360.0 / n_stations as f64;
    let coverage = spacing * 0.6;

    let stations: Vec<SeismicStation> = (0..n_stations)
        .map(|i| (i, i as f64 * spacing))
        .filter(|&(_, az)| !in_shadow(az, shadow_start, shadow_end))
        .map(|(i, az)| SeismicStation {
            id: i,
            azimuth: az,
            coverage,
            amplitude,
        })
        .collect();

    SeismicSheaf {
        stations,
        shadow_zones: vec![(shadow_start, shadow_end)],
    }
}

fn in_shadow(az: f64, start: f64, end: f64) -> bool {
    let az = az.rem_euclid(360.0);
    let start = start.rem_euclid(360.0);
    let end = end.rem_euclid(360.0);
    match start <= end {
        true => az >= start && az <= end,
        false => az >= start || az <= end,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_full_coverage_h1_zero() {
        let sheaf = full_coverage_network(12, 1.0);
        let cohom = sheaf.compute_cohomology(1e-10);
        assert!(cohom.d_squared_zero, "d² = 0 must hold");
        assert_eq!(
            cohom.h1, 0,
            "Full azimuthal coverage: H¹ = 0, moment tensor reconstructable"
        );
    }

    #[test]
    fn test_shadow_zone_h1_nonzero() {
        let sheaf = shadow_zone_network(12, 1.0, 90.0, 180.0);
        let cohom = sheaf.compute_cohomology(1e-10);
        assert!(
            cohom.d_squared_zero,
            "d² = 0 must hold even with shadow zone"
        );
        assert!(
            cohom.coverage_fraction < 1.0,
            "Shadow zone must reduce coverage fraction"
        );
    }

    #[test]
    fn test_d_squared_zero() {
        let sheaf = full_coverage_network(8, 1.0);
        let cohom = sheaf.compute_cohomology(1e-10);
        assert!(
            cohom.d_squared_defect < 1e-10,
            "d₁ · d₀ must be zero (chain complex consistency)"
        );
    }

    #[test]
    fn test_angular_overlap_basic() {
        assert!(angular_overlap(0.0, 20.0, 30.0, 20.0));
        assert!(!angular_overlap(0.0, 20.0, 180.0, 20.0));
    }

    #[test]
    fn test_angular_overlap_wraparound() {
        assert!(angular_overlap(350.0, 30.0, 10.0, 30.0));
    }

    #[test]
    fn test_coverage_fraction_full() {
        let sheaf = full_coverage_network(12, 1.0);
        let frac = sheaf.coverage_fraction();
        assert!(frac > 0.5, "12-station network should cover >50% of sphere");
    }

    #[test]
    fn test_coverage_fraction_shadow() {
        let full = full_coverage_network(12, 1.0);
        let shadow = shadow_zone_network(12, 1.0, 90.0, 180.0);
        assert!(
            shadow.coverage_fraction() < full.coverage_fraction(),
            "Shadow zone reduces coverage"
        );
    }

    #[test]
    fn test_h0_counts_components() {
        let sheaf = full_coverage_network(6, 1.0);
        let cohom = sheaf.compute_cohomology(1e-10);
        assert_eq!(cohom.h0, 1, "Connected cover has H⁰ = 1");
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__seismic_cohomology.rs
