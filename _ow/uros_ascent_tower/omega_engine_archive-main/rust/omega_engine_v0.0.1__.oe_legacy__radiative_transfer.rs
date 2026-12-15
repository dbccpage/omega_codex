

#[derive(Debug, Clone)]
pub struct AtmosphericBand {
    pub extinction_coeff: f64,
    pub path_length: f64,
    pub path_radiance: f64,
}

#[derive(Debug, Clone)]
pub struct ToaRadiance {
    pub bands: Vec<f64>,
}

#[derive(Debug, Clone)]
pub struct SurfaceReflectance {
    pub bands: Vec<f64>,
}

#[derive(Debug, Clone)]
pub struct Endmember {
    pub name: String,
    pub spectrum: Vec<f64>,
}

#[derive(Debug, Clone)]
pub struct UnmixingResult {
    pub fractions: Vec<f64>,
    pub residual_norm: f64,
    pub sum_valid: bool,
}

#[derive(Debug, Clone)]
pub struct RadianceResidual {
    pub residual_per_band: Vec<f64>,
    pub total_residual: f64,
    pub is_obstructed: bool,
}

pub fn beer_lambert_transmittance(band: &AtmosphericBand) -> f64 {
    (-band.extinction_coeff * band.path_length).exp()
}

pub fn atmospheric_correction(
    toa: &ToaRadiance,
    atm: &[AtmosphericBand],
    solar_irradiance: f64,
) -> SurfaceReflectance {
    let bands = toa
        .bands
        .iter()
        .zip(atm.iter())
        .map(|(&l_toa, band)| {
            let transmittance = beer_lambert_transmittance(band);
            let denominator = transmittance * solar_irradiance;
            match denominator.abs() > 1e-15 {
                true => ((l_toa - band.path_radiance) / denominator).clamp(0.0, 1.0),
                false => 0.0,
            }
        })
        .collect();

    SurfaceReflectance { bands }
}

pub fn spectral_unmixing(pixel_spectrum: &[f64], endmembers: &[Endmember]) -> UnmixingResult {
    let raw_fractions: Vec<f64> = endmembers
        .iter()
        .map(|em| {
            let dot: f64 = pixel_spectrum
                .iter()
                .zip(em.spectrum.iter())
                .map(|(p, e)| p * e)
                .sum();
            let norm_sq: f64 = em.spectrum.iter().map(|e| e * e).sum();
            match norm_sq > 1e-15 {
                true => (dot / norm_sq).max(0.0),
                false => 0.0,
            }
        })
        .collect();

    let total: f64 = raw_fractions.iter().sum();
    let fractions: Vec<f64> = match total > 1e-15 {
        true => raw_fractions.iter().map(|&f| f / total).collect(),
        false => raw_fractions,
    };

    let modeled: Vec<f64> = (0..pixel_spectrum.len())
        .map(|band| {
            fractions
                .iter()
                .zip(endmembers.iter())
                .map(|(&frac, em)| match band < em.spectrum.len() {
                    true => frac * em.spectrum[band],
                    false => 0.0,
                })
                .sum()
        })
        .collect();

    let residual_per_band: Vec<f64> = pixel_spectrum
        .iter()
        .zip(modeled.iter())
        .map(|(obs, mod_val)| obs - mod_val)
        .collect();

    let residual_norm = residual_per_band.iter().map(|r| r * r).sum::<f64>().sqrt();

    let sum: f64 = fractions.iter().sum();
    let sum_valid = (sum - 1.0).abs() < 0.05;

    UnmixingResult {
        fractions,
        residual_norm,
        sum_valid,
    }
}

pub fn radiance_residual(observed: &[f64], modeled: &[f64], tolerance: f64) -> RadianceResidual {
    let residual_per_band: Vec<f64> = observed
        .iter()
        .zip(modeled.iter())
        .map(|(o, m)| o - m)
        .collect();
    let total = residual_per_band.iter().map(|r| r * r).sum::<f64>().sqrt();
    RadianceResidual {
        residual_per_band,
        total_residual: total,
        is_obstructed: total > tolerance,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_beer_lambert_zero_path() {
        let band = AtmosphericBand {
            extinction_coeff: 0.5,
            path_length: 0.0,
            path_radiance: 0.0,
        };
        let t = beer_lambert_transmittance(&band);
        assert!((t - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_beer_lambert_opaque() {
        let band = AtmosphericBand {
            extinction_coeff: 10.0,
            path_length: 100.0,
            path_radiance: 0.0,
        };
        let t = beer_lambert_transmittance(&band);
        assert!(t < 1e-100);
    }

    #[test]
    fn test_beer_lambert_half_attenuation() {
        let band = AtmosphericBand {
            extinction_coeff: 1.0,
            path_length: 2.0_f64.ln(),
            path_radiance: 0.0,
        };
        let t = beer_lambert_transmittance(&band);
        assert!((t - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_atmospheric_correction_clear_sky() {
        let toa = ToaRadiance {
            bands: vec![0.5, 0.3, 0.1],
        };
        let atm: Vec<AtmosphericBand> = (0..3)
            .map(|_| AtmosphericBand {
                extinction_coeff: 0.01,
                path_length: 1.0,
                path_radiance: 0.02,
            })
            .collect();
        let refl = atmospheric_correction(&toa, &atm, 1.0);
        assert_eq!(refl.bands.len(), 3);
        assert!(refl.bands.iter().all(|&r| r >= 0.0 && r <= 1.0));
    }

    #[test]
    fn test_spectral_unmixing_pure_endmember() {
        let em1 = Endmember {
            name: "vegetation".into(),
            spectrum: vec![0.1, 0.5, 0.3],
        };
        let em2 = Endmember {
            name: "soil".into(),
            spectrum: vec![0.3, 0.3, 0.2],
        };
        let result = spectral_unmixing(&[0.1, 0.5, 0.3], &[em1, em2]);
        assert!(result.fractions[0] > result.fractions[1]);
        assert!(result.sum_valid);
    }

    #[test]
    fn test_spectral_unmixing_sum_to_one() {
        let em1 = Endmember {
            name: "water".into(),
            spectrum: vec![0.05, 0.02, 0.01],
        };
        let em2 = Endmember {
            name: "sand".into(),
            spectrum: vec![0.4, 0.35, 0.3],
        };
        let result = spectral_unmixing(&[0.2, 0.15, 0.12], &[em1, em2]);
        let sum: f64 = result.fractions.iter().sum();
        assert!((sum - 1.0).abs() < 0.05);
    }

    #[test]
    fn test_radiance_residual_zero() {
        let obs = vec![1.0, 2.0, 3.0];
        let modeled = vec![1.0, 2.0, 3.0];
        let r = radiance_residual(&obs, &modeled, 0.1);
        assert!(r.total_residual < 1e-10);
        assert!(!r.is_obstructed);
    }

    #[test]
    fn test_radiance_residual_obstructed() {
        let obs = vec![1.0, 2.0, 3.0];
        let modeled = vec![0.5, 1.5, 2.5];
        let r = radiance_residual(&obs, &modeled, 0.5);
        assert!(r.is_obstructed);
    }
}
