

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
