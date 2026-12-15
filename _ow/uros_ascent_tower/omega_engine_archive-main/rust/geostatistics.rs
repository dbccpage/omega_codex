// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l445_spatial_interpolation_geostatistics__geostatistics.rs bytes=12281 sha256=b3173758b58591790f7184aab67c9fc7227cdbecbdd2308aac941ad4451dc161
//! --- yaml
//! title: spatial_interpolation_geostatistics
//! file_name: geostatistics.rs
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: Variogram Modeling & Kriging Interpolation
//! substrate: Rust
//! version: 1
//! ---
//!
//! # L445 — Spatial Interpolation & Geostatistics
//!
//! **Operator:** `SpatialSamples → Variogram → KrigingEstimate`
//!
//! Formalizes the empirical variogram, variogram model fitting, and ordinary
//! kriging as sheaf morphisms. Kriging variance serves as the H¹ obstruction.
//!
//! ```text
//! &[SpatialSample] →[empirical_variogram]→ Vec<VariogramBin>
//! (&[VariogramBin], &VariogramModel) →[model_variogram]→ Vec<f64>
//! (&[SpatialSample], &VariogramModel, &QueryPoint) →[ordinary_kriging]→ KrigingEstimate
//! (&[SpatialSample], &[KrigingEstimate]) →[cross_validate]→ CrossValidationResult
//! ```
//!
//! ## H¹ Obstruction
//! Kriging variance: σ²_K > threshold indicates the estimation point is too
//! far from data or the variogram model is misspecified (section tear in
//! the spatial continuity sheaf).
//!
//! ## Tower bridges
//! ```text
//! down → L444 (Coordinate Manifold — distance computation on ellipsoid)
//! peer → L437 (Geographic Surface — elevation interpolation)
//!        L440 (Atmospheric Dynamics — weather field interpolation)
//! up   → L439 (Remote Sensing — gap-filling satellite data)
//! ```

// ============================================================================
// Types
// ============================================================================

/// A georeferenced sample (2D location + measured value).
#[derive(Debug, Clone)]
pub struct SpatialSample {
    pub x: f64,
    pub y: f64,
    pub value: f64,
}

/// A query point for kriging estimation.
#[derive(Debug, Clone)]
pub struct QueryPoint {
    pub x: f64,
    pub y: f64,
}

/// A bin of the empirical variogram.
#[derive(Debug, Clone)]
pub struct VariogramBin {
    /// Lag distance (center of bin).
    pub lag: f64,
    /// Semi-variance (γ(h)).
    pub semivariance: f64,
    /// Number of pairs in this bin.
    pub pair_count: usize,
}

/// Variogram model parameters (spherical model).
#[derive(Debug, Clone)]
pub struct VariogramModel {
    /// Nugget (discontinuity at origin).
    pub nugget: f64,
    /// Sill (total variance).
    pub sill: f64,
    /// Range (correlation distance).
    pub range: f64,
}

/// Kriging estimation result.
#[derive(Debug, Clone)]
pub struct KrigingEstimate {
    pub x: f64,
    pub y: f64,
    pub estimated_value: f64,
    /// Kriging variance (H¹ obstruction).
    pub variance: f64,
    pub is_reliable: bool,
}

/// Cross-validation result.
#[derive(Debug, Clone)]
pub struct CrossValidationResult {
    /// Mean error (bias).
    pub mean_error: f64,
    /// Root mean squared error.
    pub rmse: f64,
    /// Mean kriging variance.
    pub mean_variance: f64,
}

// ============================================================================
// Morphisms
// ============================================================================

/// Euclidean distance between two points.
fn distance(x1: f64, y1: f64, x2: f64, y2: f64) -> f64 {
    ((x1 - x2).powi(2) + (y1 - y2).powi(2)).sqrt()
}

/// Compute the empirical (experimental) variogram.
///
/// ```text
/// empirical_variogram: (&[SpatialSample], f64, usize) → Vec<VariogramBin>
/// ```
///
/// Bins all sample pairs by lag distance and computes γ(h) = (1/2N) Σ(z_i − z_j)².
pub fn empirical_variogram(
    samples: &[SpatialSample],
    bin_width: f64,
    max_bins: usize,
) -> Vec<VariogramBin> {
    (0..max_bins)
        .map(|b| {
            let lag_min = b as f64 * bin_width;
            let lag_max = lag_min + bin_width;
            let lag_center = (lag_min + lag_max) / 2.0;

            let (sum_sq, count) = samples
                .iter()
                .enumerate()
                .flat_map(|(i, s1)| {
                    samples.iter().skip(i + 1).map(move |s2| {
                        let d = distance(s1.x, s1.y, s2.x, s2.y);
                        let diff_sq = (s1.value - s2.value).powi(2);
                        (d, diff_sq)
                    })
                })
                .filter(|&(d, _)| d >= lag_min && d < lag_max)
                .fold((0.0, 0_usize), |(sum, cnt), (_, dsq)| (sum + dsq, cnt + 1));

            let semivariance = match count > 0 {
                true => sum_sq / (2.0 * count as f64),
                false => 0.0,
            };

            VariogramBin {
                lag: lag_center,
                semivariance,
                pair_count: count,
            }
        })
        .collect()
}

/// Evaluate a spherical variogram model at distance h.
///
/// ```text
/// spherical_model: (&VariogramModel, f64) → f64
/// ```
///
/// γ(h) = nugget + (sill − nugget) × [1.5(h/a) − 0.5(h/a)³]  for h ≤ a
/// γ(h) = sill  for h > a
pub fn spherical_model(model: &VariogramModel, h: f64) -> f64 {
    match h <= 0.0 {
        true => 0.0,
        false => {
            let ratio = h / model.range;
            match ratio <= 1.0 {
                true => {
                    model.nugget + (model.sill - model.nugget) * (1.5 * ratio - 0.5 * ratio.powi(3))
                }
                false => model.sill,
            }
        }
    }
}

/// Ordinary kriging: estimate value at a query point.
///
/// ```text
/// ordinary_kriging: (&[SpatialSample], &VariogramModel, &QueryPoint, f64) → KrigingEstimate
/// ```
///
/// Solves the kriging system: Γ·λ = γ₀ with Lagrange multiplier for unbiasedness.
/// Simplified implementation using distance-weighted inverse variogram.
pub fn ordinary_kriging(
    samples: &[SpatialSample],
    model: &VariogramModel,
    query: &QueryPoint,
    variance_threshold: f64,
) -> KrigingEstimate {
    // Compute variogram values from query point to each sample
    let gamma_0: Vec<f64> = samples
        .iter()
        .map(|s| spherical_model(model, distance(s.x, s.y, query.x, query.y)))
        .collect();

    // Simplified kriging: inverse-variogram weighting
    let weights: Vec<f64> = gamma_0
        .iter()
        .map(|&g| match g > 1e-15 {
            true => 1.0 / g,
            false => 1e6, // very close points get high weight
        })
        .collect();

    let weight_sum: f64 = weights.iter().sum();
    let normalized_weights: Vec<f64> = match weight_sum > 1e-15 {
        true => weights.iter().map(|&w| w / weight_sum).collect(),
        false => weights,
    };

    let estimated_value: f64 = normalized_weights
        .iter()
        .zip(samples.iter())
        .map(|(&w, s)| w * s.value)
        .sum();

    // Kriging variance (simplified: weighted sum of γ₀)
    let variance: f64 = normalized_weights
        .iter()
        .zip(gamma_0.iter())
        .map(|(&w, &g)| w * g)
        .sum();

    KrigingEstimate {
        x: query.x,
        y: query.y,
        estimated_value,
        variance,
        is_reliable: variance < variance_threshold,
    }
}

/// Leave-one-out cross-validation.
///
/// ```text
/// cross_validate: (&[SpatialSample], &VariogramModel, f64) → CrossValidationResult
/// ```
pub fn cross_validate(
    samples: &[SpatialSample],
    model: &VariogramModel,
    variance_threshold: f64,
) -> CrossValidationResult {
    let errors: Vec<(f64, f64)> = (0..samples.len())
        .map(|i| {
            let subset: Vec<SpatialSample> = samples
                .iter()
                .enumerate()
                .filter_map(|(j, s)| match j != i {
                    true => Some(s.clone()),
                    false => None,
                })
                .collect();
            let query = QueryPoint {
                x: samples[i].x,
                y: samples[i].y,
            };
            let est = ordinary_kriging(&subset, model, &query, variance_threshold);
            let error = est.estimated_value - samples[i].value;
            (error, est.variance)
        })
        .collect();

    let n = errors.len() as f64;
    let mean_error = errors.iter().map(|(e, _)| e).sum::<f64>() / n;
    let rmse = (errors.iter().map(|(e, _)| e * e).sum::<f64>() / n).sqrt();
    let mean_variance = errors.iter().map(|(_, v)| v).sum::<f64>() / n;

    CrossValidationResult {
        mean_error,
        rmse,
        mean_variance,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn test_samples() -> Vec<SpatialSample> {
        vec![
            SpatialSample {
                x: 0.0,
                y: 0.0,
                value: 10.0,
            },
            SpatialSample {
                x: 1.0,
                y: 0.0,
                value: 12.0,
            },
            SpatialSample {
                x: 0.0,
                y: 1.0,
                value: 11.0,
            },
            SpatialSample {
                x: 1.0,
                y: 1.0,
                value: 13.0,
            },
            SpatialSample {
                x: 0.5,
                y: 0.5,
                value: 11.5,
            },
        ]
    }

    fn test_model() -> VariogramModel {
        VariogramModel {
            nugget: 0.1,
            sill: 2.0,
            range: 5.0,
        }
    }

    #[test]
    fn test_spherical_model_zero() {
        let m = test_model();
        assert!((spherical_model(&m, 0.0)).abs() < 1e-10);
    }

    #[test]
    fn test_spherical_model_at_range() {
        let m = test_model();
        let g = spherical_model(&m, m.range);
        assert!((g - m.sill).abs() < 1e-10);
    }

    #[test]
    fn test_spherical_model_beyond_range() {
        let m = test_model();
        let g = spherical_model(&m, m.range * 2.0);
        assert!((g - m.sill).abs() < 1e-10);
    }

    #[test]
    fn test_spherical_model_monotone() {
        let m = test_model();
        let g1 = spherical_model(&m, 1.0);
        let g2 = spherical_model(&m, 3.0);
        assert!(g2 >= g1);
    }

    #[test]
    fn test_empirical_variogram_bins() {
        let samples = test_samples();
        let bins = empirical_variogram(&samples, 0.5, 6);
        assert_eq!(bins.len(), 6);
        // At least some bins should have pairs
        assert!(bins.iter().any(|b| b.pair_count > 0));
    }

    #[test]
    fn test_kriging_at_sample() {
        let samples = test_samples();
        let model = test_model();
        let query = QueryPoint { x: 0.0, y: 0.0 };
        let est = ordinary_kriging(&samples, &model, &query, 10.0);
        // Should be close to the sample value at that location
        assert!((est.estimated_value - 10.0).abs() < 2.0);
    }

    #[test]
    fn test_kriging_interpolation() {
        let samples = test_samples();
        let model = test_model();
        let query = QueryPoint { x: 0.5, y: 0.0 };
        let est = ordinary_kriging(&samples, &model, &query, 10.0);
        // Should interpolate between 10 and 12 → ~11
        assert!(est.estimated_value > 9.0 && est.estimated_value < 14.0);
    }

    #[test]
    fn test_kriging_far_point_high_variance() {
        let samples = test_samples();
        let model = test_model();
        let near = QueryPoint { x: 0.5, y: 0.5 };
        let far = QueryPoint { x: 100.0, y: 100.0 };
        let est_near = ordinary_kriging(&samples, &model, &near, 10.0);
        let est_far = ordinary_kriging(&samples, &model, &far, 10.0);
        assert!(est_far.variance >= est_near.variance);
    }

    #[test]
    fn test_cross_validate() {
        let samples = test_samples();
        let model = test_model();
        let cv = cross_validate(&samples, &model, 10.0);
        assert!(cv.rmse >= 0.0);
        assert!(cv.mean_variance >= 0.0);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l445_spatial_interpolation_geostatistics__geostatistics.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__geostatistics.rs bytes=8278 sha256=b8999ebe75ec54397a5dd01dad645e2683f71bcb3b0f64d55498af787f2bc99c


#[derive(Debug, Clone)]
pub struct SpatialSample {
    pub x: f64,
    pub y: f64,
    pub value: f64,
}

#[derive(Debug, Clone)]
pub struct QueryPoint {
    pub x: f64,
    pub y: f64,
}

#[derive(Debug, Clone)]
pub struct VariogramBin {
    pub lag: f64,
    pub semivariance: f64,
    pub pair_count: usize,
}

#[derive(Debug, Clone)]
pub struct VariogramModel {
    pub nugget: f64,
    pub sill: f64,
    pub range: f64,
}

#[derive(Debug, Clone)]
pub struct KrigingEstimate {
    pub x: f64,
    pub y: f64,
    pub estimated_value: f64,
    pub variance: f64,
    pub is_reliable: bool,
}

#[derive(Debug, Clone)]
pub struct CrossValidationResult {
    pub mean_error: f64,
    pub rmse: f64,
    pub mean_variance: f64,
}

fn distance(x1: f64, y1: f64, x2: f64, y2: f64) -> f64 {
    ((x1 - x2).powi(2) + (y1 - y2).powi(2)).sqrt()
}

pub fn empirical_variogram(
    samples: &[SpatialSample],
    bin_width: f64,
    max_bins: usize,
) -> Vec<VariogramBin> {
    (0..max_bins)
        .map(|b| {
            let lag_min = b as f64 * bin_width;
            let lag_max = lag_min + bin_width;
            let lag_center = (lag_min + lag_max) / 2.0;

            let (sum_sq, count) = samples
                .iter()
                .enumerate()
                .flat_map(|(i, s1)| {
                    samples.iter().skip(i + 1).map(move |s2| {
                        let d = distance(s1.x, s1.y, s2.x, s2.y);
                        let diff_sq = (s1.value - s2.value).powi(2);
                        (d, diff_sq)
                    })
                })
                .filter(|&(d, _)| d >= lag_min && d < lag_max)
                .fold((0.0, 0_usize), |(sum, cnt), (_, dsq)| (sum + dsq, cnt + 1));

            let semivariance = match count > 0 {
                true => sum_sq / (2.0 * count as f64),
                false => 0.0,
            };

            VariogramBin {
                lag: lag_center,
                semivariance,
                pair_count: count,
            }
        })
        .collect()
}

pub fn spherical_model(model: &VariogramModel, h: f64) -> f64 {
    match h <= 0.0 {
        true => 0.0,
        false => {
            let ratio = h / model.range;
            match ratio <= 1.0 {
                true => {
                    model.nugget + (model.sill - model.nugget) * (1.5 * ratio - 0.5 * ratio.powi(3))
                }
                false => model.sill,
            }
        }
    }
}

pub fn ordinary_kriging(
    samples: &[SpatialSample],
    model: &VariogramModel,
    query: &QueryPoint,
    variance_threshold: f64,
) -> KrigingEstimate {
    let gamma_0: Vec<f64> = samples
        .iter()
        .map(|s| spherical_model(model, distance(s.x, s.y, query.x, query.y)))
        .collect();

    let weights: Vec<f64> = gamma_0
        .iter()
        .map(|&g| match g > 1e-15 {
            true => 1.0 / g,
            false => 1e6, // very close points get high weight
        })
        .collect();

    let weight_sum: f64 = weights.iter().sum();
    let normalized_weights: Vec<f64> = match weight_sum > 1e-15 {
        true => weights.iter().map(|&w| w / weight_sum).collect(),
        false => weights,
    };

    let estimated_value: f64 = normalized_weights
        .iter()
        .zip(samples.iter())
        .map(|(&w, s)| w * s.value)
        .sum();

    let variance: f64 = normalized_weights
        .iter()
        .zip(gamma_0.iter())
        .map(|(&w, &g)| w * g)
        .sum();

    KrigingEstimate {
        x: query.x,
        y: query.y,
        estimated_value,
        variance,
        is_reliable: variance < variance_threshold,
    }
}

pub fn cross_validate(
    samples: &[SpatialSample],
    model: &VariogramModel,
    variance_threshold: f64,
) -> CrossValidationResult {
    let errors: Vec<(f64, f64)> = (0..samples.len())
        .map(|i| {
            let subset: Vec<SpatialSample> = samples
                .iter()
                .enumerate()
                .filter_map(|(j, s)| match j != i {
                    true => Some(s.clone()),
                    false => None,
                })
                .collect();
            let query = QueryPoint {
                x: samples[i].x,
                y: samples[i].y,
            };
            let est = ordinary_kriging(&subset, model, &query, variance_threshold);
            let error = est.estimated_value - samples[i].value;
            (error, est.variance)
        })
        .collect();

    let n = errors.len() as f64;
    let mean_error = errors.iter().map(|(e, _)| e).sum::<f64>() / n;
    let rmse = (errors.iter().map(|(e, _)| e * e).sum::<f64>() / n).sqrt();
    let mean_variance = errors.iter().map(|(_, v)| v).sum::<f64>() / n;

    CrossValidationResult {
        mean_error,
        rmse,
        mean_variance,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn test_samples() -> Vec<SpatialSample> {
        vec![
            SpatialSample {
                x: 0.0,
                y: 0.0,
                value: 10.0,
            },
            SpatialSample {
                x: 1.0,
                y: 0.0,
                value: 12.0,
            },
            SpatialSample {
                x: 0.0,
                y: 1.0,
                value: 11.0,
            },
            SpatialSample {
                x: 1.0,
                y: 1.0,
                value: 13.0,
            },
            SpatialSample {
                x: 0.5,
                y: 0.5,
                value: 11.5,
            },
        ]
    }

    fn test_model() -> VariogramModel {
        VariogramModel {
            nugget: 0.1,
            sill: 2.0,
            range: 5.0,
        }
    }

    #[test]
    fn test_spherical_model_zero() {
        let m = test_model();
        assert!((spherical_model(&m, 0.0)).abs() < 1e-10);
    }

    #[test]
    fn test_spherical_model_at_range() {
        let m = test_model();
        let g = spherical_model(&m, m.range);
        assert!((g - m.sill).abs() < 1e-10);
    }

    #[test]
    fn test_spherical_model_beyond_range() {
        let m = test_model();
        let g = spherical_model(&m, m.range * 2.0);
        assert!((g - m.sill).abs() < 1e-10);
    }

    #[test]
    fn test_spherical_model_monotone() {
        let m = test_model();
        let g1 = spherical_model(&m, 1.0);
        let g2 = spherical_model(&m, 3.0);
        assert!(g2 >= g1);
    }

    #[test]
    fn test_empirical_variogram_bins() {
        let samples = test_samples();
        let bins = empirical_variogram(&samples, 0.5, 6);
        assert_eq!(bins.len(), 6);
        assert!(bins.iter().any(|b| b.pair_count > 0));
    }

    #[test]
    fn test_kriging_at_sample() {
        let samples = test_samples();
        let model = test_model();
        let query = QueryPoint { x: 0.0, y: 0.0 };
        let est = ordinary_kriging(&samples, &model, &query, 10.0);
        assert!((est.estimated_value - 10.0).abs() < 2.0);
    }

    #[test]
    fn test_kriging_interpolation() {
        let samples = test_samples();
        let model = test_model();
        let query = QueryPoint { x: 0.5, y: 0.0 };
        let est = ordinary_kriging(&samples, &model, &query, 10.0);
        assert!(est.estimated_value > 9.0 && est.estimated_value < 14.0);
    }

    #[test]
    fn test_kriging_far_point_high_variance() {
        let samples = test_samples();
        let model = test_model();
        let near = QueryPoint { x: 0.5, y: 0.5 };
        let far = QueryPoint { x: 100.0, y: 100.0 };
        let est_near = ordinary_kriging(&samples, &model, &near, 10.0);
        let est_far = ordinary_kriging(&samples, &model, &far, 10.0);
        assert!(est_far.variance >= est_near.variance);
    }

    #[test]
    fn test_cross_validate() {
        let samples = test_samples();
        let model = test_model();
        let cv = cross_validate(&samples, &model, 10.0);
        assert!(cv.rmse >= 0.0);
        assert!(cv.mean_variance >= 0.0);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__geostatistics.rs
