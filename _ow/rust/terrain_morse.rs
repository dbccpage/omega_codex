// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l437_geographic_surface_morphisms__terrain_morse.rs bytes=12097 sha256=38247599ae376e87c668cf5add678e6f34ab8ebebec3e8215845719b907b5e3f
//! --- yaml
//! title: terrain_morse
//! file_name: terrain_morse.rs
//! status: Coal
//! invariance_level: Tier 4
//! logic_system: Morse Theory on Topographic Surfaces
//! substrate: Rust
//! version: 1
//! ---
//!
//! # L437 — Geographic Surface Morphisms: Terrain Morse Theory
//!
//! **Operator:** `ElevationField → MorseSmaleComplex → DrainageBasins`
//!
//! Migrated from L040 Problem 18 (topographic Morse theory). Extends the
//! original discrete Morse complex with drainage basin delineation via
//! critical-point classification on DEM cross-sections.
//!
//! ```text
//! &[f64] →[topographic_morse_complex]→ MorseSmaleComplex
//! &[f64] →[classify_critical_points]→ Vec<CriticalPoint>
//! &[f64] →[drainage_basins]→ Vec<DrainageBasin>
//! ```
//!
//! ## H¹ Obstruction
//! Euler deviation: |V − E + F − χ| ≠ 0 indicates the discrete surface
//! triangulation is topologically inconsistent (missing or extra critical
//! points tear the Morse section).
//!
//! ## Tower bridges
//! ```text
//! down → L021 (Point-Set Topology — Morse lemma)
//!        L040 (Topological Geology — subsurface, migrated Problem 18 here)
//! up   → L444 (Coordinate Manifold — elevation defined over geodetic coords)
//!        L446 (Hydrology Network — drainage flows from pits)
//!        L438 (Geomorphology — erosion at surface)
//! ```

// ============================================================================
// Types (migrated from L040 + new)
// ============================================================================

/// Critical point classification on a discrete elevation transect.
#[derive(Debug, Clone, PartialEq)]
pub enum CriticalPoint {
    Peak(usize),
    Saddle(usize),
    Pit(usize),
    Slope,
}

/// Morse-Smale complex summary: counts of each critical-point type.
#[derive(Debug, Clone)]
pub struct MorseSmaleComplex {
    pub peaks: usize,
    pub saddles: usize,
    pub pits: usize,
}

/// A drainage basin bounded by ridgelines (peaks/saddles).
#[derive(Debug, Clone)]
pub struct DrainageBasin {
    /// Index of the pit (local minimum) that defines this basin.
    pub pit_index: usize,
    /// Indices of elevation samples that drain to this pit.
    pub members: Vec<usize>,
    /// Minimum elevation in the basin.
    pub min_elevation: f64,
}

/// Euler deviation (H¹ obstruction) for a discrete Morse complex.
#[derive(Debug, Clone)]
pub struct EulerDeviation {
    /// Computed Euler characteristic: peaks - saddles + pits.
    pub euler_computed: i64,
    /// Expected Euler characteristic for the surface topology.
    pub euler_expected: i64,
    /// |computed - expected|.
    pub deviation: u64,
    /// Whether the deviation is zero (no obstruction).
    pub is_consistent: bool,
}

// ============================================================================
// Morphisms
// ============================================================================

/// Classify each interior point of a 1D elevation transect as a critical point.
///
/// ```text
/// classify_critical_points: &[f64] → Vec<CriticalPoint>
/// ```
///
/// Uses a 3-point sliding window (discrete Morse theory):
/// - Peak: center > both neighbors
/// - Pit: center < both neighbors
/// - Slope: monotone transition
/// - Saddle: center equals a neighbor (degenerate)
pub fn classify_critical_points(elevations: &[f64]) -> Vec<CriticalPoint> {
    elevations
        .windows(3)
        .enumerate()
        .map(|(i, w)| match (w[0], w[1], w[2]) {
            (_a, b, _c) if b > w[0] && b > w[2] => CriticalPoint::Peak(i + 1),
            (_a, b, _c) if b < w[0] && b < w[2] => CriticalPoint::Pit(i + 1),
            (_a, b, _c) if (b > w[0] && b < w[2]) || (b < w[0] && b > w[2]) => CriticalPoint::Slope,
            _ => CriticalPoint::Saddle(i + 1),
        })
        .collect()
}

/// Maps the scalar elevation field to its Morse-Smale critical points.
///
/// ```text
/// topographic_morse_complex: &[f64] → MorseSmaleComplex
/// ```
///
/// Migrated from L040 Problem 18. Counts peaks, pits, and saddles
/// from the discrete critical-point classification.
pub fn topographic_morse_complex(elevations: &[f64]) -> MorseSmaleComplex {
    let critical_points = classify_critical_points(elevations);

    let peaks = critical_points
        .iter()
        .filter(|c| matches!(c, CriticalPoint::Peak(_)))
        .count();
    let pits = critical_points
        .iter()
        .filter(|c| matches!(c, CriticalPoint::Pit(_)))
        .count();
    let saddles = critical_points
        .iter()
        .filter(|c| matches!(c, CriticalPoint::Saddle(_)))
        .count();

    MorseSmaleComplex {
        peaks,
        saddles,
        pits,
    }
}

/// Delineate drainage basins by assigning each sample to its nearest downhill pit.
///
/// ```text
/// drainage_basins: &[f64] → Vec<DrainageBasin>
/// ```
///
/// Simple 1D steepest-descent assignment: each cell flows to whichever
/// neighbor has lower elevation, until a pit (local min) is reached.
pub fn drainage_basins(elevations: &[f64]) -> Vec<DrainageBasin> {
    // Find all pit indices
    let pits: Vec<usize> = classify_critical_points(elevations)
        .iter()
        .filter_map(|c| match c {
            CriticalPoint::Pit(i) => Some(*i),
            _ => None,
        })
        .collect();

    // Assign each cell to a pit via steepest descent
    let assignments: Vec<Option<usize>> = (0..elevations.len())
        .map(|start| {
            let mut current = start;
            // Walk downhill (bounded by array length to prevent infinite loops)
            (0..elevations.len()).fold(None, |found, _| match found {
                Some(pit) => Some(pit),
                None => {
                    match pits.contains(&current) {
                        true => Some(current),
                        false => {
                            let left = match current > 0 {
                                true => Some((current - 1, elevations[current - 1])),
                                false => None,
                            };
                            let right = match current + 1 < elevations.len() {
                                true => Some((current + 1, elevations[current + 1])),
                                false => None,
                            };
                            let next = match (left, right) {
                                (Some((li, le)), Some((ri, re))) => match le < re {
                                    true => match le < elevations[current] {
                                        true => Some(li),
                                        false => None,
                                    },
                                    false => match re < elevations[current] {
                                        true => Some(ri),
                                        false => None,
                                    },
                                },
                                (Some((li, le)), None) => match le < elevations[current] {
                                    true => Some(li),
                                    false => None,
                                },
                                (None, Some((ri, re))) => match re < elevations[current] {
                                    true => Some(ri),
                                    false => None,
                                },
                                (None, None) => None,
                            };
                            match next {
                                Some(n) => {
                                    current = n;
                                    None
                                }
                                None => Some(current), // stuck at a local feature
                            }
                        }
                    }
                }
            })
        })
        .collect();

    // Group by pit
    pits.iter()
        .map(|&pit| {
            let members: Vec<usize> = assignments
                .iter()
                .enumerate()
                .filter_map(|(i, a)| match a {
                    Some(p) if *p == pit => Some(i),
                    _ => None,
                })
                .collect();
            let min_elevation = members
                .iter()
                .map(|&i| elevations[i])
                .fold(f64::INFINITY, f64::min);
            DrainageBasin {
                pit_index: pit,
                members,
                min_elevation,
            }
        })
        .collect()
}

/// Compute the Euler deviation (H¹ obstruction) for a 1D Morse complex.
///
/// ```text
/// euler_deviation: (&MorseSmaleComplex, i64) → EulerDeviation
/// ```
///
/// For a closed 1D transect, the expected Euler characteristic is 0.
/// Deviation |peaks - saddles + pits - χ_expected| measures topological inconsistency.
pub fn euler_deviation(complex: &MorseSmaleComplex, expected_chi: i64) -> EulerDeviation {
    let computed = complex.peaks as i64 - complex.saddles as i64 + complex.pits as i64;
    let dev = (computed - expected_chi).unsigned_abs();
    EulerDeviation {
        euler_computed: computed,
        euler_expected: expected_chi,
        deviation: dev,
        is_consistent: dev == 0,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_classify_peak_pit() {
        let elevations = [1.0, 3.0, 1.0];
        let cps = classify_critical_points(&elevations);
        assert_eq!(cps.len(), 1);
        assert_eq!(cps[0], CriticalPoint::Peak(1));
    }

    #[test]
    fn test_classify_pit() {
        let elevations = [3.0, 1.0, 3.0];
        let cps = classify_critical_points(&elevations);
        assert_eq!(cps.len(), 1);
        assert_eq!(cps[0], CriticalPoint::Pit(1));
    }

    #[test]
    fn test_morse_complex_mountain_valley() {
        // Mountain - valley - mountain pattern
        let elevations = [0.0, 5.0, 2.0, 7.0, 1.0];
        let complex = topographic_morse_complex(&elevations);
        assert!(complex.peaks >= 1);
        assert!(complex.pits >= 1);
    }

    #[test]
    fn test_drainage_basins_simple() {
        // Two pits: at index 1 and 3
        let elevations = [5.0, 1.0, 5.0, 1.0, 5.0];
        let basins = drainage_basins(&elevations);
        assert_eq!(basins.len(), 2);
        assert!(basins.iter().all(|b| b.min_elevation <= 2.0));
    }

    #[test]
    fn test_euler_deviation_balanced() {
        let complex = MorseSmaleComplex {
            peaks: 2,
            saddles: 3,
            pits: 1,
        };
        // 2 - 3 + 1 = 0
        let dev = euler_deviation(&complex, 0);
        assert!(dev.is_consistent);
        assert_eq!(dev.deviation, 0);
    }

    #[test]
    fn test_euler_deviation_obstructed() {
        let complex = MorseSmaleComplex {
            peaks: 3,
            saddles: 1,
            pits: 1,
        };
        // 3 - 1 + 1 = 3 ≠ 0
        let dev = euler_deviation(&complex, 0);
        assert!(!dev.is_consistent);
        assert_eq!(dev.deviation, 3);
    }

    #[test]
    fn test_classify_slope() {
        let elevations = [1.0, 2.0, 3.0];
        let cps = classify_critical_points(&elevations);
        assert_eq!(cps[0], CriticalPoint::Slope);
    }

    #[test]
    fn test_morse_complex_flat() {
        let elevations = [5.0, 5.0, 5.0, 5.0];
        let complex = topographic_morse_complex(&elevations);
        // All saddles (equal neighbors)
        assert_eq!(complex.peaks, 0);
        assert_eq!(complex.pits, 0);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l437_geographic_surface_morphisms__terrain_morse.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__terrain_morse.rs bytes=7772 sha256=ff204a377d03df88208c3f045e08e72a8c30bd10ac1f53adb490160becff6745


#[derive(Debug, Clone, PartialEq)]
pub enum CriticalPoint {
    Peak(usize),
    Saddle(usize),
    Pit(usize),
    Slope,
}

#[derive(Debug, Clone)]
pub struct MorseSmaleComplex {
    pub peaks: usize,
    pub saddles: usize,
    pub pits: usize,
}

#[derive(Debug, Clone)]
pub struct DrainageBasin {
    pub pit_index: usize,
    pub members: Vec<usize>,
    pub min_elevation: f64,
}

#[derive(Debug, Clone)]
pub struct EulerDeviation {
    pub euler_computed: i64,
    pub euler_expected: i64,
    pub deviation: u64,
    pub is_consistent: bool,
}

pub fn classify_critical_points(elevations: &[f64]) -> Vec<CriticalPoint> {
    elevations
        .windows(3)
        .enumerate()
        .map(|(i, w)| match (w[0], w[1], w[2]) {
            (_a, b, _c) if b > w[0] && b > w[2] => CriticalPoint::Peak(i + 1),
            (_a, b, _c) if b < w[0] && b < w[2] => CriticalPoint::Pit(i + 1),
            (_a, b, _c) if (b > w[0] && b < w[2]) || (b < w[0] && b > w[2]) => CriticalPoint::Slope,
            _ => CriticalPoint::Saddle(i + 1),
        })
        .collect()
}

pub fn topographic_morse_complex(elevations: &[f64]) -> MorseSmaleComplex {
    let critical_points = classify_critical_points(elevations);

    let peaks = critical_points
        .iter()
        .filter(|c| matches!(c, CriticalPoint::Peak(_)))
        .count();
    let pits = critical_points
        .iter()
        .filter(|c| matches!(c, CriticalPoint::Pit(_)))
        .count();
    let saddles = critical_points
        .iter()
        .filter(|c| matches!(c, CriticalPoint::Saddle(_)))
        .count();

    MorseSmaleComplex {
        peaks,
        saddles,
        pits,
    }
}

pub fn drainage_basins(elevations: &[f64]) -> Vec<DrainageBasin> {
    let pits: Vec<usize> = classify_critical_points(elevations)
        .iter()
        .filter_map(|c| match c {
            CriticalPoint::Pit(i) => Some(*i),
            _ => None,
        })
        .collect();

    let assignments: Vec<Option<usize>> = (0..elevations.len())
        .map(|start| {
            let mut current = start;
            (0..elevations.len()).fold(None, |found, _| match found {
                Some(pit) => Some(pit),
                None => {
                    match pits.contains(&current) {
                        true => Some(current),
                        false => {
                            let left = match current > 0 {
                                true => Some((current - 1, elevations[current - 1])),
                                false => None,
                            };
                            let right = match current + 1 < elevations.len() {
                                true => Some((current + 1, elevations[current + 1])),
                                false => None,
                            };
                            let next = match (left, right) {
                                (Some((li, le)), Some((ri, re))) => match le < re {
                                    true => match le < elevations[current] {
                                        true => Some(li),
                                        false => None,
                                    },
                                    false => match re < elevations[current] {
                                        true => Some(ri),
                                        false => None,
                                    },
                                },
                                (Some((li, le)), None) => match le < elevations[current] {
                                    true => Some(li),
                                    false => None,
                                },
                                (None, Some((ri, re))) => match re < elevations[current] {
                                    true => Some(ri),
                                    false => None,
                                },
                                (None, None) => None,
                            };
                            match next {
                                Some(n) => {
                                    current = n;
                                    None
                                }
                                None => Some(current), // stuck at a local feature
                            }
                        }
                    }
                }
            })
        })
        .collect();

    pits.iter()
        .map(|&pit| {
            let members: Vec<usize> = assignments
                .iter()
                .enumerate()
                .filter_map(|(i, a)| match a {
                    Some(p) if *p == pit => Some(i),
                    _ => None,
                })
                .collect();
            let min_elevation = members
                .iter()
                .map(|&i| elevations[i])
                .fold(f64::INFINITY, f64::min);
            DrainageBasin {
                pit_index: pit,
                members,
                min_elevation,
            }
        })
        .collect()
}

pub fn euler_deviation(complex: &MorseSmaleComplex, expected_chi: i64) -> EulerDeviation {
    let computed = complex.peaks as i64 - complex.saddles as i64 + complex.pits as i64;
    let dev = (computed - expected_chi).unsigned_abs();
    EulerDeviation {
        euler_computed: computed,
        euler_expected: expected_chi,
        deviation: dev,
        is_consistent: dev == 0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_classify_peak_pit() {
        let elevations = [1.0, 3.0, 1.0];
        let cps = classify_critical_points(&elevations);
        assert_eq!(cps.len(), 1);
        assert_eq!(cps[0], CriticalPoint::Peak(1));
    }

    #[test]
    fn test_classify_pit() {
        let elevations = [3.0, 1.0, 3.0];
        let cps = classify_critical_points(&elevations);
        assert_eq!(cps.len(), 1);
        assert_eq!(cps[0], CriticalPoint::Pit(1));
    }

    #[test]
    fn test_morse_complex_mountain_valley() {
        let elevations = [0.0, 5.0, 2.0, 7.0, 1.0];
        let complex = topographic_morse_complex(&elevations);
        assert!(complex.peaks >= 1);
        assert!(complex.pits >= 1);
    }

    #[test]
    fn test_drainage_basins_simple() {
        let elevations = [5.0, 1.0, 5.0, 1.0, 5.0];
        let basins = drainage_basins(&elevations);
        assert_eq!(basins.len(), 2);
        assert!(basins.iter().all(|b| b.min_elevation <= 2.0));
    }

    #[test]
    fn test_euler_deviation_balanced() {
        let complex = MorseSmaleComplex {
            peaks: 2,
            saddles: 3,
            pits: 1,
        };
        let dev = euler_deviation(&complex, 0);
        assert!(dev.is_consistent);
        assert_eq!(dev.deviation, 0);
    }

    #[test]
    fn test_euler_deviation_obstructed() {
        let complex = MorseSmaleComplex {
            peaks: 3,
            saddles: 1,
            pits: 1,
        };
        let dev = euler_deviation(&complex, 0);
        assert!(!dev.is_consistent);
        assert_eq!(dev.deviation, 3);
    }

    #[test]
    fn test_classify_slope() {
        let elevations = [1.0, 2.0, 3.0];
        let cps = classify_critical_points(&elevations);
        assert_eq!(cps[0], CriticalPoint::Slope);
    }

    #[test]
    fn test_morse_complex_flat() {
        let elevations = [5.0, 5.0, 5.0, 5.0];
        let complex = topographic_morse_complex(&elevations);
        assert_eq!(complex.peaks, 0);
        assert_eq!(complex.pits, 0);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__terrain_morse.rs
