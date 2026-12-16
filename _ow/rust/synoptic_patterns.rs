// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l441_weather_pattern_classification__synoptic_patterns.rs bytes=14484 sha256=ffe77b2fb56102a19e1b6bcb4fb353ac8d7956085ef7707d05b4ff93e062b233
//! --- yaml
//! title: weather_pattern_classification
//! file_name: synoptic_patterns.rs
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: Synoptic Meteorology & Frontal Analysis
//! substrate: Rust
//! version: 1
//! ---
//!
//! # L441 — Weather Pattern Classification
//!
//! **Operator:** `AtmosphericState → FrontalBoundaries → SynopticType`
//!
//! Formalizes frontal detection, synoptic pattern classification, and
//! atmospheric stability indices as morphisms on the weather state sheaf.
//!
//! ```text
//! &[SurfaceObs] →[detect_fronts]→ Vec<Front>
//! &AtmosphericProfile →[classify_synoptic]→ SynopticType
//! &AtmosphericProfile →[compute_stability]→ StabilityIndices
//! ```
//!
//! ## H¹ Obstruction
//! Temperature discontinuity at fronts: |ΔT| across a frontal boundary.
//! A front is precisely an H¹ tear in the temperature sheaf — sections
//! on either side cannot glue continuously.
//!
//! ## Tower bridges
//! ```text
//! down → L440 (Atmospheric Dynamics — pressure/wind fields)
//! peer → L439 (Remote Sensing — satellite-derived cloud patterns)
//! up   → L442 (Ocean-Atmosphere — SST influence on fronts)
//!        L443 (Climate — frequency of synoptic types)
//! ```

// ============================================================================
// Types
// ============================================================================

/// A surface observation at a weather station.
#[derive(Debug, Clone)]
pub struct SurfaceObs {
    pub station_id: usize,
    pub lat: f64,
    pub lon: f64,
    pub temperature_c: f64,
    pub dewpoint_c: f64,
    pub pressure_hpa: f64,
    pub wind_direction_deg: f64,
    pub wind_speed_ms: f64,
}

/// Detected frontal boundary.
#[derive(Debug, Clone)]
pub struct Front {
    pub front_type: FrontType,
    /// Station pairs on either side of the front.
    pub station_a: usize,
    pub station_b: usize,
    /// Temperature contrast across front (°C).
    pub temperature_contrast: f64,
    /// Wind shift (degrees).
    pub wind_shift: f64,
}

/// Front classification.
#[derive(Debug, Clone, PartialEq)]
pub enum FrontType {
    Cold,
    Warm,
    Occluded,
    Stationary,
}

/// Atmospheric sounding profile level.
#[derive(Debug, Clone)]
pub struct SoundingLevel {
    pub pressure_hpa: f64,
    pub temperature_c: f64,
    pub dewpoint_c: f64,
    pub height_m: f64,
}

/// Atmospheric profile (vertical sounding).
#[derive(Debug, Clone)]
pub struct AtmosphericProfile {
    pub levels: Vec<SoundingLevel>,
}

/// Synoptic weather type classification.
#[derive(Debug, Clone, PartialEq)]
pub enum SynopticType {
    HighPressure,
    LowPressure,
    ColdFront,
    WarmFront,
    Trough,
    Ridge,
    Zonal,
}

/// Atmospheric stability indices.
#[derive(Debug, Clone)]
pub struct StabilityIndices {
    /// Lifted Index (°C): negative = unstable.
    pub lifted_index: f64,
    /// K-Index: higher = more unstable.
    pub k_index: f64,
    /// Total-Totals index.
    pub total_totals: f64,
    /// Overall stability classification.
    pub stability: StabilityClass,
}

/// Stability classification.
#[derive(Debug, Clone, PartialEq)]
pub enum StabilityClass {
    Stable,
    MarginallyUnstable,
    ModeratelyUnstable,
    VeryUnstable,
}

// ============================================================================
// Morphisms
// ============================================================================

/// Detect fronts between adjacent station pairs.
///
/// ```text
/// detect_fronts: &[SurfaceObs] → Vec<Front>
/// ```
///
/// A front is identified when:
/// - Temperature contrast > 5°C between nearby stations
/// - Wind shift > 45°
/// The front type is determined by the sign of the temperature gradient
/// relative to the wind direction.
pub fn detect_fronts(observations: &[SurfaceObs]) -> Vec<Front> {
    observations
        .iter()
        .enumerate()
        .flat_map(|(i, a)| {
            observations.iter().skip(i + 1).filter_map(move |b| {
                let dt = a.temperature_c - b.temperature_c;
                let wind_shift = (a.wind_direction_deg - b.wind_direction_deg).abs();
                let wind_shift = match wind_shift > 180.0 {
                    true => 360.0 - wind_shift,
                    false => wind_shift,
                };

                match dt.abs() > 5.0 && wind_shift > 45.0 {
                    true => {
                        let front_type = match (dt > 0.0, wind_shift > 90.0) {
                            (true, true) => FrontType::Cold,
                            (false, true) => FrontType::Warm,
                            (_, false) => match dt.abs() < 8.0 {
                                true => FrontType::Stationary,
                                false => FrontType::Occluded,
                            },
                        };
                        Some(Front {
                            front_type,
                            station_a: a.station_id,
                            station_b: b.station_id,
                            temperature_contrast: dt.abs(),
                            wind_shift,
                        })
                    }
                    false => None,
                }
            })
        })
        .collect()
}

/// Classify synoptic type from surface pressure pattern.
///
/// ```text
/// classify_synoptic: &[SurfaceObs] → SynopticType
/// ```
///
/// Uses mean pressure and pressure gradient to classify.
pub fn classify_synoptic(observations: &[SurfaceObs]) -> SynopticType {
    let n = observations.len() as f64;
    match n > 0.0 {
        false => SynopticType::Zonal,
        true => {
            let mean_p: f64 = observations.iter().map(|o| o.pressure_hpa).sum::<f64>() / n;
            let p_std: f64 = (observations
                .iter()
                .map(|o| (o.pressure_hpa - mean_p).powi(2))
                .sum::<f64>()
                / n)
                .sqrt();

            match (mean_p, p_std) {
                (p, _) if p > 1025.0 => SynopticType::HighPressure,
                (p, _) if p < 1000.0 => SynopticType::LowPressure,
                (_, s) if s > 5.0 => SynopticType::Trough,
                (_, s) if s < 1.0 => SynopticType::Ridge,
                _ => SynopticType::Zonal,
            }
        }
    }
}

/// Compute atmospheric stability indices from a sounding profile.
///
/// ```text
/// compute_stability: &AtmosphericProfile → StabilityIndices
/// ```
///
/// LI = T_env(500) − T_parcel(500)  (negative = unstable)
/// K = (T850 − T500) + Td850 − (T700 − Td700)
/// TT = T850 + Td850 − 2×T500
pub fn compute_stability(profile: &AtmosphericProfile) -> StabilityIndices {
    let find_level = |target_hpa: f64| -> Option<&SoundingLevel> {
        profile.levels.iter().min_by(|a, b| {
            (a.pressure_hpa - target_hpa)
                .abs()
                .partial_cmp(&(b.pressure_hpa - target_hpa).abs())
                .unwrap_or(std::cmp::Ordering::Equal)
        })
    };

    let l850 = find_level(850.0);
    let l700 = find_level(700.0);
    let l500 = find_level(500.0);

    let (t850, td850) = l850
        .map(|l| (l.temperature_c, l.dewpoint_c))
        .unwrap_or((15.0, 10.0));
    let (t700, td700) = l700
        .map(|l| (l.temperature_c, l.dewpoint_c))
        .unwrap_or((0.0, -5.0));
    let (t500, _td500) = l500
        .map(|l| (l.temperature_c, l.dewpoint_c))
        .unwrap_or((-20.0, -25.0));

    // Simplified lifted index: assume parcel rises dry-adiabatically then moist
    let lapse_rate = 6.5; // °C/km approximate moist adiabatic
    let parcel_t500 = t850 - lapse_rate * 3.5; // ~3.5 km from 850 to 500
    let lifted_index = t500 - parcel_t500;

    // K-Index
    let k_index = (t850 - t500) + td850 - (t700 - td700);

    // Total-Totals
    let total_totals = t850 + td850 - 2.0 * t500;

    let stability = match lifted_index {
        li if li > 2.0 => StabilityClass::Stable,
        li if li > 0.0 => StabilityClass::MarginallyUnstable,
        li if li > -4.0 => StabilityClass::ModeratelyUnstable,
        _ => StabilityClass::VeryUnstable,
    };

    StabilityIndices {
        lifted_index,
        k_index,
        total_totals,
        stability,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn cold_front_obs() -> Vec<SurfaceObs> {
        vec![
            SurfaceObs {
                station_id: 0,
                lat: 40.0,
                lon: -90.0,
                temperature_c: 25.0,
                dewpoint_c: 18.0,
                pressure_hpa: 1010.0,
                wind_direction_deg: 180.0,
                wind_speed_ms: 8.0,
            },
            SurfaceObs {
                station_id: 1,
                lat: 41.0,
                lon: -90.0,
                temperature_c: 12.0,
                dewpoint_c: 5.0,
                pressure_hpa: 1018.0,
                wind_direction_deg: 330.0,
                wind_speed_ms: 12.0,
            },
        ]
    }

    #[test]
    fn test_detect_cold_front() {
        let obs = cold_front_obs();
        let fronts = detect_fronts(&obs);
        assert_eq!(fronts.len(), 1);
        assert!(fronts[0].temperature_contrast > 10.0);
    }

    #[test]
    fn test_no_front_similar_temps() {
        let obs = vec![
            SurfaceObs {
                station_id: 0,
                lat: 40.0,
                lon: -90.0,
                temperature_c: 20.0,
                dewpoint_c: 15.0,
                pressure_hpa: 1013.0,
                wind_direction_deg: 180.0,
                wind_speed_ms: 5.0,
            },
            SurfaceObs {
                station_id: 1,
                lat: 41.0,
                lon: -90.0,
                temperature_c: 19.0,
                dewpoint_c: 14.0,
                pressure_hpa: 1012.0,
                wind_direction_deg: 190.0,
                wind_speed_ms: 6.0,
            },
        ];
        let fronts = detect_fronts(&obs);
        assert!(fronts.is_empty());
    }

    #[test]
    fn test_classify_high_pressure() {
        let obs = vec![SurfaceObs {
            station_id: 0,
            lat: 40.0,
            lon: -90.0,
            temperature_c: 20.0,
            dewpoint_c: 10.0,
            pressure_hpa: 1030.0,
            wind_direction_deg: 0.0,
            wind_speed_ms: 3.0,
        }];
        assert_eq!(classify_synoptic(&obs), SynopticType::HighPressure);
    }

    #[test]
    fn test_classify_low_pressure() {
        let obs = vec![SurfaceObs {
            station_id: 0,
            lat: 50.0,
            lon: -30.0,
            temperature_c: 10.0,
            dewpoint_c: 8.0,
            pressure_hpa: 990.0,
            wind_direction_deg: 270.0,
            wind_speed_ms: 20.0,
        }];
        assert_eq!(classify_synoptic(&obs), SynopticType::LowPressure);
    }

    #[test]
    fn test_stability_stable() {
        let profile = AtmosphericProfile {
            levels: vec![
                SoundingLevel {
                    pressure_hpa: 850.0,
                    temperature_c: 10.0,
                    dewpoint_c: 5.0,
                    height_m: 1500.0,
                },
                SoundingLevel {
                    pressure_hpa: 700.0,
                    temperature_c: 0.0,
                    dewpoint_c: -5.0,
                    height_m: 3000.0,
                },
                SoundingLevel {
                    pressure_hpa: 500.0,
                    temperature_c: -10.0,
                    dewpoint_c: -20.0,
                    height_m: 5500.0,
                },
            ],
        };
        let indices = compute_stability(&profile);
        // Parcel T at 500: 10 - 6.5*3.5 = -12.75, env = -10 → LI = -10 - (-12.75) = 2.75
        assert!(indices.lifted_index > 0.0);
    }

    #[test]
    fn test_stability_unstable() {
        let profile = AtmosphericProfile {
            levels: vec![
                SoundingLevel {
                    pressure_hpa: 850.0,
                    temperature_c: 30.0,
                    dewpoint_c: 25.0,
                    height_m: 1500.0,
                },
                SoundingLevel {
                    pressure_hpa: 700.0,
                    temperature_c: 10.0,
                    dewpoint_c: 5.0,
                    height_m: 3000.0,
                },
                SoundingLevel {
                    pressure_hpa: 500.0,
                    temperature_c: -25.0,
                    dewpoint_c: -30.0,
                    height_m: 5500.0,
                },
            ],
        };
        let indices = compute_stability(&profile);
        // Very warm surface, cold aloft → unstable
        assert!(indices.lifted_index < 0.0);
        assert!(matches!(
            indices.stability,
            StabilityClass::ModeratelyUnstable | StabilityClass::VeryUnstable
        ));
    }

    #[test]
    fn test_k_index_positive() {
        let profile = AtmosphericProfile {
            levels: vec![
                SoundingLevel {
                    pressure_hpa: 850.0,
                    temperature_c: 25.0,
                    dewpoint_c: 20.0,
                    height_m: 1500.0,
                },
                SoundingLevel {
                    pressure_hpa: 700.0,
                    temperature_c: 5.0,
                    dewpoint_c: 0.0,
                    height_m: 3000.0,
                },
                SoundingLevel {
                    pressure_hpa: 500.0,
                    temperature_c: -15.0,
                    dewpoint_c: -25.0,
                    height_m: 5500.0,
                },
            ],
        };
        let indices = compute_stability(&profile);
        // K = (25-(-15)) + 20 - (5-0) = 40 + 20 - 5 = 55
        assert!(indices.k_index > 30.0);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l441_weather_pattern_classification__synoptic_patterns.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__synoptic_patterns.rs bytes=10866 sha256=3065cceb86a6b67ff5921807f09f57fd047d376db67bdac0f43e5ab3aac28aa9


#[derive(Debug, Clone)]
pub struct SurfaceObs {
    pub station_id: usize,
    pub lat: f64,
    pub lon: f64,
    pub temperature_c: f64,
    pub dewpoint_c: f64,
    pub pressure_hpa: f64,
    pub wind_direction_deg: f64,
    pub wind_speed_ms: f64,
}

#[derive(Debug, Clone)]
pub struct Front {
    pub front_type: FrontType,
    pub station_a: usize,
    pub station_b: usize,
    pub temperature_contrast: f64,
    pub wind_shift: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum FrontType {
    Cold,
    Warm,
    Occluded,
    Stationary,
}

#[derive(Debug, Clone)]
pub struct SoundingLevel {
    pub pressure_hpa: f64,
    pub temperature_c: f64,
    pub dewpoint_c: f64,
    pub height_m: f64,
}

#[derive(Debug, Clone)]
pub struct AtmosphericProfile {
    pub levels: Vec<SoundingLevel>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum SynopticType {
    HighPressure,
    LowPressure,
    ColdFront,
    WarmFront,
    Trough,
    Ridge,
    Zonal,
}

#[derive(Debug, Clone)]
pub struct StabilityIndices {
    pub lifted_index: f64,
    pub k_index: f64,
    pub total_totals: f64,
    pub stability: StabilityClass,
}

#[derive(Debug, Clone, PartialEq)]
pub enum StabilityClass {
    Stable,
    MarginallyUnstable,
    ModeratelyUnstable,
    VeryUnstable,
}

pub fn detect_fronts(observations: &[SurfaceObs]) -> Vec<Front> {
    observations
        .iter()
        .enumerate()
        .flat_map(|(i, a)| {
            observations.iter().skip(i + 1).filter_map(move |b| {
                let dt = a.temperature_c - b.temperature_c;
                let wind_shift = (a.wind_direction_deg - b.wind_direction_deg).abs();
                let wind_shift = match wind_shift > 180.0 {
                    true => 360.0 - wind_shift,
                    false => wind_shift,
                };

                match dt.abs() > 5.0 && wind_shift > 45.0 {
                    true => {
                        let front_type = match (dt > 0.0, wind_shift > 90.0) {
                            (true, true) => FrontType::Cold,
                            (false, true) => FrontType::Warm,
                            (_, false) => match dt.abs() < 8.0 {
                                true => FrontType::Stationary,
                                false => FrontType::Occluded,
                            },
                        };
                        Some(Front {
                            front_type,
                            station_a: a.station_id,
                            station_b: b.station_id,
                            temperature_contrast: dt.abs(),
                            wind_shift,
                        })
                    }
                    false => None,
                }
            })
        })
        .collect()
}

pub fn classify_synoptic(observations: &[SurfaceObs]) -> SynopticType {
    let n = observations.len() as f64;
    match n > 0.0 {
        false => SynopticType::Zonal,
        true => {
            let mean_p: f64 = observations.iter().map(|o| o.pressure_hpa).sum::<f64>() / n;
            let p_std: f64 = (observations
                .iter()
                .map(|o| (o.pressure_hpa - mean_p).powi(2))
                .sum::<f64>()
                / n)
                .sqrt();

            match (mean_p, p_std) {
                (p, _) if p > 1025.0 => SynopticType::HighPressure,
                (p, _) if p < 1000.0 => SynopticType::LowPressure,
                (_, s) if s > 5.0 => SynopticType::Trough,
                (_, s) if s < 1.0 => SynopticType::Ridge,
                _ => SynopticType::Zonal,
            }
        }
    }
}

pub fn compute_stability(profile: &AtmosphericProfile) -> StabilityIndices {
    let find_level = |target_hpa: f64| -> Option<&SoundingLevel> {
        profile.levels.iter().min_by(|a, b| {
            (a.pressure_hpa - target_hpa)
                .abs()
                .partial_cmp(&(b.pressure_hpa - target_hpa).abs())
                .unwrap_or(std::cmp::Ordering::Equal)
        })
    };

    let l850 = find_level(850.0);
    let l700 = find_level(700.0);
    let l500 = find_level(500.0);

    let (t850, td850) = l850
        .map(|l| (l.temperature_c, l.dewpoint_c))
        .unwrap_or((15.0, 10.0));
    let (t700, td700) = l700
        .map(|l| (l.temperature_c, l.dewpoint_c))
        .unwrap_or((0.0, -5.0));
    let (t500, _td500) = l500
        .map(|l| (l.temperature_c, l.dewpoint_c))
        .unwrap_or((-20.0, -25.0));

    let lapse_rate = 6.5; // °C/km approximate moist adiabatic
    let parcel_t500 = t850 - lapse_rate * 3.5; // ~3.5 km from 850 to 500
    let lifted_index = t500 - parcel_t500;

    let k_index = (t850 - t500) + td850 - (t700 - td700);

    let total_totals = t850 + td850 - 2.0 * t500;

    let stability = match lifted_index {
        li if li > 2.0 => StabilityClass::Stable,
        li if li > 0.0 => StabilityClass::MarginallyUnstable,
        li if li > -4.0 => StabilityClass::ModeratelyUnstable,
        _ => StabilityClass::VeryUnstable,
    };

    StabilityIndices {
        lifted_index,
        k_index,
        total_totals,
        stability,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cold_front_obs() -> Vec<SurfaceObs> {
        vec![
            SurfaceObs {
                station_id: 0,
                lat: 40.0,
                lon: -90.0,
                temperature_c: 25.0,
                dewpoint_c: 18.0,
                pressure_hpa: 1010.0,
                wind_direction_deg: 180.0,
                wind_speed_ms: 8.0,
            },
            SurfaceObs {
                station_id: 1,
                lat: 41.0,
                lon: -90.0,
                temperature_c: 12.0,
                dewpoint_c: 5.0,
                pressure_hpa: 1018.0,
                wind_direction_deg: 330.0,
                wind_speed_ms: 12.0,
            },
        ]
    }

    #[test]
    fn test_detect_cold_front() {
        let obs = cold_front_obs();
        let fronts = detect_fronts(&obs);
        assert_eq!(fronts.len(), 1);
        assert!(fronts[0].temperature_contrast > 10.0);
    }

    #[test]
    fn test_no_front_similar_temps() {
        let obs = vec![
            SurfaceObs {
                station_id: 0,
                lat: 40.0,
                lon: -90.0,
                temperature_c: 20.0,
                dewpoint_c: 15.0,
                pressure_hpa: 1013.0,
                wind_direction_deg: 180.0,
                wind_speed_ms: 5.0,
            },
            SurfaceObs {
                station_id: 1,
                lat: 41.0,
                lon: -90.0,
                temperature_c: 19.0,
                dewpoint_c: 14.0,
                pressure_hpa: 1012.0,
                wind_direction_deg: 190.0,
                wind_speed_ms: 6.0,
            },
        ];
        let fronts = detect_fronts(&obs);
        assert!(fronts.is_empty());
    }

    #[test]
    fn test_classify_high_pressure() {
        let obs = vec![SurfaceObs {
            station_id: 0,
            lat: 40.0,
            lon: -90.0,
            temperature_c: 20.0,
            dewpoint_c: 10.0,
            pressure_hpa: 1030.0,
            wind_direction_deg: 0.0,
            wind_speed_ms: 3.0,
        }];
        assert_eq!(classify_synoptic(&obs), SynopticType::HighPressure);
    }

    #[test]
    fn test_classify_low_pressure() {
        let obs = vec![SurfaceObs {
            station_id: 0,
            lat: 50.0,
            lon: -30.0,
            temperature_c: 10.0,
            dewpoint_c: 8.0,
            pressure_hpa: 990.0,
            wind_direction_deg: 270.0,
            wind_speed_ms: 20.0,
        }];
        assert_eq!(classify_synoptic(&obs), SynopticType::LowPressure);
    }

    #[test]
    fn test_stability_stable() {
        let profile = AtmosphericProfile {
            levels: vec![
                SoundingLevel {
                    pressure_hpa: 850.0,
                    temperature_c: 10.0,
                    dewpoint_c: 5.0,
                    height_m: 1500.0,
                },
                SoundingLevel {
                    pressure_hpa: 700.0,
                    temperature_c: 0.0,
                    dewpoint_c: -5.0,
                    height_m: 3000.0,
                },
                SoundingLevel {
                    pressure_hpa: 500.0,
                    temperature_c: -10.0,
                    dewpoint_c: -20.0,
                    height_m: 5500.0,
                },
            ],
        };
        let indices = compute_stability(&profile);
        assert!(indices.lifted_index > 0.0);
    }

    #[test]
    fn test_stability_unstable() {
        let profile = AtmosphericProfile {
            levels: vec![
                SoundingLevel {
                    pressure_hpa: 850.0,
                    temperature_c: 30.0,
                    dewpoint_c: 25.0,
                    height_m: 1500.0,
                },
                SoundingLevel {
                    pressure_hpa: 700.0,
                    temperature_c: 10.0,
                    dewpoint_c: 5.0,
                    height_m: 3000.0,
                },
                SoundingLevel {
                    pressure_hpa: 500.0,
                    temperature_c: -25.0,
                    dewpoint_c: -30.0,
                    height_m: 5500.0,
                },
            ],
        };
        let indices = compute_stability(&profile);
        assert!(indices.lifted_index < 0.0);
        assert!(matches!(
            indices.stability,
            StabilityClass::ModeratelyUnstable | StabilityClass::VeryUnstable
        ));
    }

    #[test]
    fn test_k_index_positive() {
        let profile = AtmosphericProfile {
            levels: vec![
                SoundingLevel {
                    pressure_hpa: 850.0,
                    temperature_c: 25.0,
                    dewpoint_c: 20.0,
                    height_m: 1500.0,
                },
                SoundingLevel {
                    pressure_hpa: 700.0,
                    temperature_c: 5.0,
                    dewpoint_c: 0.0,
                    height_m: 3000.0,
                },
                SoundingLevel {
                    pressure_hpa: 500.0,
                    temperature_c: -15.0,
                    dewpoint_c: -25.0,
                    height_m: 5500.0,
                },
            ],
        };
        let indices = compute_stability(&profile);
        assert!(indices.k_index > 30.0);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__synoptic_patterns.rs
