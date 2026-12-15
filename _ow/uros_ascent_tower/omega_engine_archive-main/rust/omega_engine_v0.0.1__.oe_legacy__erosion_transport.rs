

#[derive(Debug, Clone)]
pub struct SlopeCell {
    pub id: usize,
    pub slope: f64,
    pub drainage_area_m2: f64,
    pub elevation_m: f64,
}

#[derive(Debug, Clone)]
pub struct HydroParams {
    pub erodibility: f64,
    pub area_exponent: f64,
    pub slope_exponent: f64,
}

#[derive(Debug, Clone)]
pub struct ErosionRate {
    pub cell_id: usize,
    pub rate: f64,
}

#[derive(Debug, Clone)]
pub struct SedimentLoad {
    pub section_id: usize,
    pub discharge: f64,
    pub velocity: f64,
    pub grain_size: f64,
}

#[derive(Debug, Clone)]
pub struct TransportCapacity {
    pub section_id: usize,
    pub capacity: f64,
    pub is_supply_limited: bool,
}

#[derive(Debug, Clone)]
pub struct MassBalanceResidual {
    pub total_erosion: f64,
    pub total_deposition: f64,
    pub residual: f64,
    pub is_balanced: bool,
}

pub fn erosion_morphism(cell: &SlopeCell, params: &HydroParams) -> ErosionRate {
    let rate = params.erodibility
        * cell.drainage_area_m2.powf(params.area_exponent)
        * cell.slope.abs().powf(params.slope_exponent);
    ErosionRate {
        cell_id: cell.id,
        rate,
    }
}

pub fn erosion_field(cells: &[SlopeCell], params: &HydroParams) -> Vec<ErosionRate> {
    cells
        .iter()
        .map(|cell| erosion_morphism(cell, params))
        .collect()
}

pub fn sediment_transport(loads: &[SedimentLoad]) -> Vec<TransportCapacity> {
    loads
        .iter()
        .map(|load| {
            let capacity = load.discharge * load.velocity * load.velocity
                / (load.grain_size.max(1e-6) * 1000.0);
            TransportCapacity {
                section_id: load.section_id,
                capacity,
                is_supply_limited: capacity > load.discharge * 0.1, // heuristic threshold
            }
        })
        .collect()
}

pub fn mass_conservation_check(
    erosion_rates: &[f64],
    deposition_rates: &[f64],
    tolerance: f64,
) -> MassBalanceResidual {
    let total_erosion: f64 = erosion_rates.iter().sum();
    let total_deposition: f64 = deposition_rates.iter().sum();
    let residual = (total_erosion - total_deposition).abs();
    MassBalanceResidual {
        total_erosion,
        total_deposition,
        residual,
        is_balanced: residual < tolerance,
    }
}

pub fn diffusive_erosion(elevations: &[f64], diffusivity: f64) -> Vec<f64> {
    elevations
        .windows(3)
        .map(|w| diffusivity * (w[0] - 2.0 * w[1] + w[2]))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_erosion_stream_power() {
        let cell = SlopeCell {
            id: 0,
            slope: 0.05,
            drainage_area_m2: 1e6,
            elevation_m: 500.0,
        };
        let params = HydroParams {
            erodibility: 1e-5,
            area_exponent: 0.5,
            slope_exponent: 1.0,
        };
        let rate = erosion_morphism(&cell, &params);
        assert!((rate.rate - 5e-4).abs() < 1e-6, "rate = {}", rate.rate);
    }

    #[test]
    fn test_erosion_zero_slope() {
        let cell = SlopeCell {
            id: 0,
            slope: 0.0,
            drainage_area_m2: 1e6,
            elevation_m: 100.0,
        };
        let params = HydroParams {
            erodibility: 1e-5,
            area_exponent: 0.5,
            slope_exponent: 1.0,
        };
        let rate = erosion_morphism(&cell, &params);
        assert!(rate.rate.abs() < 1e-15);
    }

    #[test]
    fn test_erosion_field_batch() {
        let cells: Vec<SlopeCell> = (0..5)
            .map(|i| SlopeCell {
                id: i,
                slope: 0.01 * (i as f64 + 1.0),
                drainage_area_m2: 1e5,
                elevation_m: 200.0,
            })
            .collect();
        let params = HydroParams {
            erodibility: 1e-4,
            area_exponent: 0.5,
            slope_exponent: 1.0,
        };
        let rates = erosion_field(&cells, &params);
        assert_eq!(rates.len(), 5);
        assert!(rates[4].rate > rates[0].rate);
    }

    #[test]
    fn test_sediment_transport_capacity() {
        let loads = vec![SedimentLoad {
            section_id: 0,
            discharge: 10.0,
            velocity: 2.0,
            grain_size: 0.001,
        }];
        let caps = sediment_transport(&loads);
        assert_eq!(caps.len(), 1);
        assert!(caps[0].capacity > 0.0);
    }

    #[test]
    fn test_mass_conservation_balanced() {
        let erosion = vec![1.0, 2.0, 3.0];
        let deposition = vec![2.5, 1.5, 2.0];
        let result = mass_conservation_check(&erosion, &deposition, 0.1);
        assert!(result.is_balanced);
    }

    #[test]
    fn test_mass_conservation_imbalanced() {
        let erosion = vec![1.0, 2.0, 3.0];
        let deposition = vec![0.5, 0.5, 0.5];
        let result = mass_conservation_check(&erosion, &deposition, 0.1);
        assert!(!result.is_balanced);
    }

    #[test]
    fn test_diffusive_erosion_flat() {
        let elevations = vec![10.0, 10.0, 10.0, 10.0, 10.0];
        let dz = diffusive_erosion(&elevations, 0.1);
        assert!(dz.iter().all(|&d| d.abs() < 1e-10));
    }

    #[test]
    fn test_diffusive_erosion_hill() {
        let elevations = vec![10.0, 5.0, 10.0];
        let dz = diffusive_erosion(&elevations, 1.0);
        assert!(dz[0] > 0.0, "Concave-up should gain elevation");
    }
}
