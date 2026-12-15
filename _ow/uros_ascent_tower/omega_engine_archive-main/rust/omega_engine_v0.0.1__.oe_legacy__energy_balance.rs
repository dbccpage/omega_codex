

pub const STEFAN_BOLTZMANN: f64 = 5.670_374_419e-8;

pub const SOLAR_CONSTANT: f64 = 1361.0;

#[derive(Debug, Clone)]
pub struct RadiativeParams {
    pub albedo: f64,
    pub emissivity: f64,
    pub surface_temp_k: f64,
    pub solar_irradiance: f64,
}

#[derive(Debug, Clone)]
pub struct RadiativeBalance {
    pub absorbed_shortwave: f64,
    pub outgoing_longwave: f64,
    pub imbalance: f64,
    pub is_equilibrium: bool,
}

#[derive(Debug, Clone)]
pub struct ClimateSensitivity {
    pub equilibrium_temp_k: f64,
    pub ecs_k: f64,
    pub feedback_parameter: f64,
}

#[derive(Debug, Clone)]
pub struct GHGForcing {
    pub co2_ppm: f64,
    pub co2_ref_ppm: f64,
    pub forcing: f64,
}

#[derive(Debug, Clone)]
pub struct TransientResponse {
    pub forcing: f64,
    pub ocean_heat_uptake: f64,
    pub warming: f64,
    pub feedback: f64,
}

pub fn stefan_boltzmann_emission(temperature_k: f64, emissivity: f64) -> f64 {
    emissivity * STEFAN_BOLTZMANN * temperature_k.powi(4)
}

pub fn radiative_balance(params: &RadiativeParams) -> RadiativeBalance {
    let asw = params.solar_irradiance * (1.0 - params.albedo) / 4.0;
    let olr = stefan_boltzmann_emission(params.surface_temp_k, params.emissivity);
    let imbalance = asw - olr;

    RadiativeBalance {
        absorbed_shortwave: asw,
        outgoing_longwave: olr,
        imbalance,
        is_equilibrium: imbalance.abs() < 1.0,
    }
}

pub fn climate_sensitivity(params: &RadiativeParams, co2_forcing: f64) -> ClimateSensitivity {
    let asw = params.solar_irradiance * (1.0 - params.albedo) / 4.0;
    let t_eq = (asw / (params.emissivity * STEFAN_BOLTZMANN)).powf(0.25);

    let lambda = 4.0 * params.emissivity * STEFAN_BOLTZMANN * t_eq.powi(3);

    let ecs = match lambda > 1e-15 {
        true => co2_forcing / lambda,
        false => 0.0,
    };

    ClimateSensitivity {
        equilibrium_temp_k: t_eq,
        ecs_k: ecs,
        feedback_parameter: lambda,
    }
}

pub fn co2_forcing(co2_ppm: f64, co2_ref_ppm: f64) -> GHGForcing {
    let forcing = match co2_ppm > 0.0 && co2_ref_ppm > 0.0 {
        true => 5.35 * (co2_ppm / co2_ref_ppm).ln(),
        false => 0.0,
    };
    GHGForcing {
        co2_ppm,
        co2_ref_ppm,
        forcing,
    }
}

pub fn transient_response(
    forcing: f64,
    ocean_heat_uptake: f64,
    feedback: f64,
) -> TransientResponse {
    let warming = match feedback > 1e-15 {
        true => (forcing - ocean_heat_uptake) / feedback,
        false => 0.0,
    };
    TransientResponse {
        forcing,
        ocean_heat_uptake,
        warming,
        feedback,
    }
}

pub fn simple_ebm_temperature(solar: f64, albedo: f64, emissivity: f64) -> f64 {
    let absorbed = solar * (1.0 - albedo) / 4.0;
    match emissivity > 1e-15 {
        true => (absorbed / (emissivity * STEFAN_BOLTZMANN)).powf(0.25),
        false => 0.0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_stefan_boltzmann_earth() {
        let m = stefan_boltzmann_emission(288.0, 1.0);
        assert!(m > 380.0 && m < 400.0, "M = {}", m);
    }

    #[test]
    fn test_stefan_boltzmann_zero() {
        assert!(stefan_boltzmann_emission(0.0, 1.0).abs() < 1e-15);
    }

    #[test]
    fn test_radiative_balance_earth() {
        let params = RadiativeParams {
            albedo: 0.30,
            emissivity: 0.612, // effective emissivity with greenhouse effect
            surface_temp_k: 288.0,
            solar_irradiance: SOLAR_CONSTANT,
        };
        let rb = radiative_balance(&params);
        assert!(rb.absorbed_shortwave > 230.0 && rb.absorbed_shortwave < 250.0);
        assert!(rb.imbalance.abs() < 5.0, "imbalance = {}", rb.imbalance);
    }

    #[test]
    fn test_equilibrium_temperature_no_atmosphere() {
        let t = simple_ebm_temperature(SOLAR_CONSTANT, 0.30, 1.0);
        assert!(t > 250.0 && t < 260.0, "T = {}", t);
    }

    #[test]
    fn test_co2_forcing_doubling() {
        let f = co2_forcing(560.0, 280.0);
        assert!((f.forcing - 3.71).abs() < 0.1, "forcing = {}", f.forcing);
    }

    #[test]
    fn test_co2_forcing_no_change() {
        let f = co2_forcing(280.0, 280.0);
        assert!(f.forcing.abs() < 1e-10);
    }

    #[test]
    fn test_climate_sensitivity_reasonable() {
        let params = RadiativeParams {
            albedo: 0.30,
            emissivity: 0.612,
            surface_temp_k: 288.0,
            solar_irradiance: SOLAR_CONSTANT,
        };
        let cs = climate_sensitivity(&params, 3.7); // 2×CO2 forcing
        assert!(cs.ecs_k > 0.5 && cs.ecs_k < 6.0, "ECS = {}", cs.ecs_k);
    }

    #[test]
    fn test_transient_response() {
        let tr = transient_response(3.7, 0.7, 1.2);
        assert!((tr.warming - 2.5).abs() < 0.01);
    }

    #[test]
    fn test_transient_response_zero_forcing() {
        let tr = transient_response(0.0, 0.0, 1.2);
        assert!(tr.warming.abs() < 1e-10);
    }

    #[test]
    fn test_radiative_balance_imbalance_detected() {
        let params = RadiativeParams {
            albedo: 0.30,
            emissivity: 0.5, // Too low → warming imbalance
            surface_temp_k: 250.0,
            solar_irradiance: SOLAR_CONSTANT,
        };
        let rb = radiative_balance(&params);
        assert!(!rb.is_equilibrium);
    }
}
