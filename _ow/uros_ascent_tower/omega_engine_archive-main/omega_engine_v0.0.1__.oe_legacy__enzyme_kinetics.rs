

#[derive(Debug, Clone, Copy, PartialEq, PartialOrd)]
pub struct SubstrateConcentration(pub f64);

#[derive(Debug, Clone, Copy, PartialEq, PartialOrd)]
pub struct ProductConcentration(pub f64);

#[derive(Debug, Clone, PartialEq)]
pub struct MichaelisMentenParams {
    pub v_max: f64,
    pub k_m: f64,
    pub enzyme_name: String,
}

#[derive(Debug, Clone, PartialEq)]
pub struct HillParams {
    pub v_max: f64,
    pub k_half: f64,
    pub n_hill: f64,
    pub enzyme_name: String,
}

#[derive(Debug, Clone, PartialEq)]
pub struct MWCParams {
    pub l0: f64,
    pub c: f64,
    pub n_subunits: usize,
    pub k_r: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum InhibitionType {
    Competitive,
    Uncompetitive,
    Noncompetitive,
    Mixed { alpha: f64 },
}

#[derive(Debug, Clone, PartialEq)]
pub struct InhibitorEffect {
    pub inhibitor_name: String,
    pub k_i: f64,
    pub inhibitor_conc: f64,
    pub inhibition_type: InhibitionType,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AllostericState {
    Tense,
    Relaxed,
}

#[derive(Debug, Clone, Copy, PartialEq, PartialOrd)]
pub struct KineticRate(pub f64);

#[derive(Debug, Clone)]
pub struct KineticsVerdict {
    pub rate: KineticRate,
    pub saturation: f64,
    pub is_saturated: bool,
    pub catalytic_efficiency: f64,
    pub is_natural_transformation: bool,
}

pub fn michaelis_menten_rate(
    params: &MichaelisMentenParams,
    substrate: SubstrateConcentration,
) -> KineticsVerdict {
    let s = substrate.0.max(0.0);
    let v_max = params.v_max;
    let k_m = params.k_m;

    let rate = v_max * s / (k_m + s);
    let saturation = s / (k_m + s);

    let efficiency = v_max / k_m.max(1e-10);

    KineticsVerdict {
        rate: KineticRate(rate),
        saturation,
        is_saturated: saturation > 0.9,
        catalytic_efficiency: efficiency,
        is_natural_transformation: true, // Always natural for M-M kinetics
    }
}

pub fn lineweaver_burk(
    params: &MichaelisMentenParams,
    substrate: SubstrateConcentration,
) -> (f64, f64) {
    let s = substrate.0.max(1e-10);
    let v = michaelis_menten_rate(params, substrate).rate.0.max(1e-10);

    (1.0 / s, 1.0 / v)
}

pub fn fit_lineweaver_burk(data: &[(f64, f64)]) -> Option<MichaelisMentenParams> {

    let n = data.len() as f64;
    match n < 2.0 {
        true => None,
        false => {
            let sum_x: f64 = data.iter().map(|(x, _)| x).sum();
            let sum_y: f64 = data.iter().map(|(_, y)| y).sum();
            let sum_xy: f64 = data.iter().map(|(x, y)| x * y).sum();
            let sum_x2: f64 = data.iter().map(|(x, _)| x * x).sum();

            let denom = n * sum_x2 - sum_x * sum_x;
            match denom.abs() < 1e-10 {
                true => None,
                false => {
                    let slope = (n * sum_xy - sum_x * sum_y) / denom;
                    let intercept = (sum_y * sum_x2 - sum_x * sum_xy) / denom;

                    match intercept > 1e-10 {
                        false => None,
                        true => {
                            let v_max = 1.0 / intercept;
                            let k_m = slope * v_max;

                            Some(MichaelisMentenParams {
                                v_max,
                                k_m,
                                enzyme_name: "Fitted enzyme".into(),
                            })
                        }
                    }
                }
            }
        }
    }
}

pub fn hill_rate(params: &HillParams, substrate: SubstrateConcentration) -> KineticsVerdict {
    let s = substrate.0.max(0.0);
    let v_max = params.v_max;
    let k_half = params.k_half;
    let n = params.n_hill;

    let s_n = s.powf(n);
    let k_n = k_half.powf(n);

    let rate = v_max * s_n / (k_n + s_n);
    let saturation = s_n / (k_n + s_n);

    let is_cooperative = (n - 1.0).abs() > 0.1;

    KineticsVerdict {
        rate: KineticRate(rate),
        saturation,
        is_saturated: saturation > 0.9,
        catalytic_efficiency: v_max / k_half.max(1e-10),
        is_natural_transformation: true,
    }
}

pub fn hill_plot(params: &HillParams, substrate: SubstrateConcentration) -> Option<(f64, f64)> {
    let s = substrate.0;
    let v = hill_rate(params, substrate).rate.0;
    let v_max = params.v_max;

    match v > 1e-10 && v < v_max - 1e-10 && s > 1e-10 {
        false => None, // Out of range for log plot
        true => {
            let log_s = s.ln();
            let log_ratio = (v / (v_max - v)).ln();
            Some((log_s, log_ratio))
        }
    }
}

pub fn inhibited_rate(
    params: &MichaelisMentenParams,
    substrate: SubstrateConcentration,
    inhibitor: &InhibitorEffect,
) -> KineticsVerdict {
    let s = substrate.0.max(0.0);
    let i = inhibitor.inhibitor_conc;
    let k_i = inhibitor.k_i;

    let inhibition_factor = 1.0 + i / k_i.max(1e-10);

    let (v_max_app, k_m_app) = match &inhibitor.inhibition_type {
        InhibitionType::Competitive => {
            (params.v_max, params.k_m * inhibition_factor)
        }
        InhibitionType::Uncompetitive => {
            (
                params.v_max / inhibition_factor,
                params.k_m / inhibition_factor,
            )
        }
        InhibitionType::Noncompetitive => {
            (params.v_max / inhibition_factor, params.k_m)
        }
        InhibitionType::Mixed { alpha } => {
            let alpha_factor = 1.0 + i / (alpha * k_i).max(1e-10);
            (
                params.v_max / alpha_factor,
                params.k_m * inhibition_factor / alpha_factor,
            )
        }
    };

    let rate = v_max_app * s / (k_m_app + s);
    let saturation = s / (k_m_app + s);

    KineticsVerdict {
        rate: KineticRate(rate),
        saturation,
        is_saturated: saturation > 0.9,
        catalytic_efficiency: v_max_app / k_m_app.max(1e-10),
        is_natural_transformation: true,
    }
}

pub fn mwc_saturation(params: &MWCParams, substrate: SubstrateConcentration) -> f64 {
    let s = substrate.0.max(0.0);
    let n = params.n_subunits as f64;
    let l0 = params.l0;
    let c = params.c;
    let k_r = params.k_r;

    let alpha = s / k_r;

    let r_term_num = alpha * (1.0 + alpha).powf(n - 1.0);
    let t_term_num = l0 * c * alpha * (1.0 + c * alpha).powf(n - 1.0);

    let r_term_den = (1.0 + alpha).powf(n);
    let t_term_den = l0 * (1.0 + c * alpha).powf(n);

    (r_term_num + t_term_num) / (r_term_den + t_term_den)
}

pub fn mwc_r_fraction(params: &MWCParams, substrate: SubstrateConcentration) -> f64 {
    let s = substrate.0.max(0.0);
    let n = params.n_subunits as f64;
    let l0 = params.l0;
    let c = params.c;
    let k_r = params.k_r;

    let alpha = s / k_r;

    let r_term = (1.0 + alpha).powf(n);
    let t_term = l0 * (1.0 + c * alpha).powf(n);

    r_term / (r_term + t_term)
}

pub fn mwc_dominant_state(
    params: &MWCParams,
    substrate: SubstrateConcentration,
) -> AllostericState {
    match mwc_r_fraction(params, substrate) > 0.5 {
        true => AllostericState::Relaxed,
        false => AllostericState::Tense,
    }
}

pub fn substrate_inhibition_rate(
    params: &MichaelisMentenParams,
    substrate: SubstrateConcentration,
    k_si: f64, // Substrate inhibition constant
) -> KineticsVerdict {
    let s = substrate.0.max(0.0);
    let v_max = params.v_max;
    let k_m = params.k_m;

    let denom = k_m + s + s * s / k_si.max(1e-10);
    let rate = v_max * s / denom;

    let s_opt = (k_m * k_si).sqrt();
    let is_inhibited = s > s_opt;

    let v_opt = v_max * s_opt / (k_m + s_opt + s_opt * s_opt / k_si);
    let saturation = rate / v_opt.max(1e-10);

    KineticsVerdict {
        rate: KineticRate(rate),
        saturation: saturation.min(1.0),
        is_saturated: is_inhibited,
        catalytic_efficiency: v_max / k_m.max(1e-10),
        is_natural_transformation: true,
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BisubstrateMechanism {
    SequentialOrdered,
    SequentialRandom,
    PingPong,
}

#[derive(Debug, Clone, PartialEq)]
pub struct BisubstrateParams {
    pub v_max: f64,
    pub k_a: f64,  // K_m for substrate A
    pub k_b: f64,  // K_m for substrate B
    pub k_ia: f64, // Inhibition constant for A (ordered mechanism)
    pub mechanism: BisubstrateMechanism,
}

pub fn bisubstrate_rate(
    params: &BisubstrateParams,
    substrate_a: SubstrateConcentration,
    substrate_b: SubstrateConcentration,
) -> KineticsVerdict {
    let a = substrate_a.0.max(0.0);
    let b = substrate_b.0.max(0.0);
    let v_max = params.v_max;
    let k_a = params.k_a;
    let k_b = params.k_b;
    let k_ia = params.k_ia;

    let rate = match params.mechanism {
        BisubstrateMechanism::SequentialOrdered => {
            let denom = k_ia * k_b + k_b * a + k_a * b + a * b;
            v_max * a * b / denom.max(1e-10)
        }
        BisubstrateMechanism::SequentialRandom => {
            let denom = k_a * k_b + k_b * a + k_a * b + a * b;
            v_max * a * b / denom.max(1e-10)
        }
        BisubstrateMechanism::PingPong => {
            let denom = k_b * a + k_a * b + a * b;
            v_max * a * b / denom.max(1e-10)
        }
    };

    let saturated_rate = v_max;
    let saturation = rate / saturated_rate.max(1e-10);

    KineticsVerdict {
        rate: KineticRate(rate),
        saturation,
        is_saturated: saturation > 0.9,
        catalytic_efficiency: v_max / (k_a * k_b).sqrt().max(1e-10),
        is_natural_transformation: true,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hexokinase_params() -> MichaelisMentenParams {
        MichaelisMentenParams {
            v_max: 100.0, // mM/s
            k_m: 0.1,     // mM (glucose K_m for hexokinase)
            enzyme_name: "Hexokinase".into(),
        }
    }

    #[test]
    fn test_michaelis_menten_half_saturation() {
        let params = hexokinase_params();

        let result = michaelis_menten_rate(&params, SubstrateConcentration(params.k_m));

        let expected_rate = params.v_max / 2.0;
        assert!(
            (result.rate.0 - expected_rate).abs() < 1e-6,
            "At [S] = K_m, rate = V_max/2"
        );
        assert!(
            (result.saturation - 0.5).abs() < 1e-6,
            "At [S] = K_m, saturation = 0.5"
        );
    }

    #[test]
    fn test_michaelis_menten_saturation() {
        let params = hexokinase_params();

        let high_s = SubstrateConcentration(params.k_m * 100.0);
        let result = michaelis_menten_rate(&params, high_s);

        assert!(result.is_saturated, "High [S] should saturate enzyme");
        assert!(
            (result.rate.0 / params.v_max - 1.0).abs() < 0.02,
            "Rate should be ~V_max at high [S]"
        );
    }

    #[test]
    fn test_michaelis_menten_first_order() {
        let params = hexokinase_params();

        let low_s = SubstrateConcentration(params.k_m * 0.01);
        let result = michaelis_menten_rate(&params, low_s);

        let expected_slope = params.v_max / params.k_m;
        let observed_slope = result.rate.0 / low_s.0;

        assert!(
            (observed_slope / expected_slope - 1.0).abs() < 0.02,
            "First-order kinetics at low [S]"
        );
    }

    #[test]
    fn test_hill_cooperativity() {
        let params = HillParams {
            v_max: 100.0,
            k_half: 1.0,
            n_hill: 4.0, // Strong positive cooperativity (like hemoglobin)
            enzyme_name: "Hemoglobin".into(),
        };

        let at_k = hill_rate(&params, SubstrateConcentration(params.k_half));

        assert!(
            (at_k.saturation - 0.5).abs() < 1e-6,
            "At [S] = K_0.5, saturation = 0.5 regardless of n"
        );
    }

    #[test]
    fn test_hill_sigmoidal() {
        let params = HillParams {
            v_max: 100.0,
            k_half: 1.0,
            n_hill: 4.0,
            enzyme_name: "Cooperative enzyme".into(),
        };

        let low = hill_rate(&params, SubstrateConcentration(0.5)).saturation;
        let mid = hill_rate(&params, SubstrateConcentration(1.0)).saturation;
        let high = hill_rate(&params, SubstrateConcentration(2.0)).saturation;

        assert!(
            high - mid > mid - low,
            "Sigmoidal curve steeper at transition for n > 1"
        );
    }

    #[test]
    fn test_competitive_inhibition() {
        let params = hexokinase_params();
        let inhibitor = InhibitorEffect {
            inhibitor_name: "Competitive inhibitor".into(),
            k_i: 0.1,
            inhibitor_conc: 0.1, // [I] = K_i
            inhibition_type: InhibitionType::Competitive,
        };

        let uninhibited = michaelis_menten_rate(&params, SubstrateConcentration(params.k_m));
        let inhibited = inhibited_rate(&params, SubstrateConcentration(params.k_m), &inhibitor);

        assert!(
            inhibited.rate.0 < uninhibited.rate.0,
            "Competitive inhibition reduces rate"
        );
    }

    #[test]
    fn test_noncompetitive_inhibition() {
        let params = hexokinase_params();
        let inhibitor = InhibitorEffect {
            inhibitor_name: "Noncompetitive inhibitor".into(),
            k_i: 0.1,
            inhibitor_conc: 0.1, // [I] = K_i
            inhibition_type: InhibitionType::Noncompetitive,
        };

        let high_s = SubstrateConcentration(params.k_m * 100.0);
        let inhibited = inhibited_rate(&params, high_s, &inhibitor);

        assert!(
            (inhibited.rate.0 / params.v_max - 0.5).abs() < 0.02,
            "Noncompetitive inhibition halves V_max at [I] = K_i"
        );
    }

    #[test]
    fn test_mwc_low_substrate() {
        let params = MWCParams {
            l0: 100.0, // Strong T-state preference
            c: 0.01,   // R-state binds 100x better
            n_subunits: 4,
            k_r: 0.1,
        };

        let state = mwc_dominant_state(&params, SubstrateConcentration(0.001));

        assert_eq!(
            state,
            AllostericState::Tense,
            "At low [S], T-state dominates"
        );
    }

    #[test]
    fn test_mwc_high_substrate() {
        let params = MWCParams {
            l0: 100.0,
            c: 0.01,
            n_subunits: 4,
            k_r: 0.1,
        };

        let state = mwc_dominant_state(&params, SubstrateConcentration(10.0));

        assert_eq!(
            state,
            AllostericState::Relaxed,
            "At high [S], R-state dominates"
        );
    }

    #[test]
    fn test_substrate_inhibition() {
        let params = hexokinase_params();
        let k_si = 10.0; // Substrate inhibition constant

        let optimal = SubstrateConcentration((params.k_m * k_si).sqrt());
        let excess = SubstrateConcentration(optimal.0 * 10.0);

        let rate_optimal = substrate_inhibition_rate(&params, optimal, k_si);
        let rate_excess = substrate_inhibition_rate(&params, excess, k_si);

        assert!(
            rate_excess.rate.0 < rate_optimal.rate.0,
            "Excess substrate inhibits: rate decreases past optimum"
        );
    }

    #[test]
    fn test_bisubstrate_ping_pong() {
        let params = BisubstrateParams {
            v_max: 100.0,
            k_a: 0.1,
            k_b: 0.2,
            k_ia: 0.05,
            mechanism: BisubstrateMechanism::PingPong,
        };

        let result = bisubstrate_rate(
            &params,
            SubstrateConcentration(1.0),
            SubstrateConcentration(1.0),
        );

        assert!(result.rate.0 > 0.0, "Ping-pong gives positive rate");
        assert!(
            result.is_natural_transformation,
            "Bi-substrate is natural transformation"
        );
    }

    #[test]
    fn test_lineweaver_burk_fit() {
        let true_params = hexokinase_params();

        let substrates = [0.01, 0.02, 0.05, 0.1, 0.2, 0.5, 1.0];
        let data: Vec<(f64, f64)> = substrates
            .iter()
            .map(|&s| lineweaver_burk(&true_params, SubstrateConcentration(s)))
            .collect();

        let fitted = fit_lineweaver_burk(&data).expect("Fitting should succeed");

        assert!(
            (fitted.k_m - true_params.k_m).abs() / true_params.k_m < 0.01,
            "Recovered K_m within 1%"
        );
        assert!(
            (fitted.v_max - true_params.v_max).abs() / true_params.v_max < 0.01,
            "Recovered V_max within 1%"
        );
    }
}
