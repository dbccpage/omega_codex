
use std::f64::consts::PI;

#[derive(Debug, Clone)]
pub struct QuantumExtremalSurface {
    pub area: f64,
    pub g_newton: f64,
    pub s_bulk: f64,
}

impl QuantumExtremalSurface {
    pub fn generalized_entropy(&self) -> f64 {
        self.area / (4.0 * self.g_newton) + self.s_bulk
    }

    pub fn is_classical_rt(&self) -> bool {
        self.s_bulk.abs() < 1e-14
    }
}

pub fn dominant_qes(surfaces: &[QuantumExtremalSurface]) -> Option<&QuantumExtremalSurface> {
    surfaces.iter().min_by(|a, b| {
        a.generalized_entropy()
            .partial_cmp(&b.generalized_entropy())
            .unwrap_or(std::cmp::Ordering::Equal)
    })
}

pub fn h1_qes_phase_transition(
    qes1: &QuantumExtremalSurface,
    qes2: &QuantumExtremalSurface,
) -> f64 {
    (qes1.generalized_entropy() - qes2.generalized_entropy()).abs()
}

#[derive(Debug, Clone)]
pub struct PageCurve {
    pub s_bh_initial: f64,
    pub evaporation_rate: f64,
}

impl PageCurve {
    pub fn page_time(&self) -> f64 {
        self.s_bh_initial / (2.0 * self.evaporation_rate)
    }

    pub fn entropy_no_island(&self, t: f64) -> f64 {
        self.evaporation_rate * t
    }

    pub fn entropy_island(&self, t: f64) -> f64 {
        (self.s_bh_initial - self.evaporation_rate * t).max(0.0)
    }

    pub fn entropy(&self, t: f64) -> f64 {
        self.entropy_no_island(t).min(self.entropy_island(t))
    }

    pub fn has_correct_shape(&self) -> bool {
        let t_page = self.page_time();
        let s_early = self.entropy(t_page * 0.1);
        let s_page = self.entropy(t_page);
        let s_late = self.entropy(t_page * 1.5);

        s_early < s_page && s_late < s_page
    }

    pub fn resolves_information_paradox(&self) -> bool {
        let t_final = self.s_bh_initial / self.evaporation_rate;
        let s_final = self.entropy(t_final);
        s_final < 1e-10
    }
}

#[derive(Debug, Clone)]
pub struct HolographicComplexity {
    pub mass: f64,
    pub ads_radius: f64,
    pub g_newton: f64,
}

impl HolographicComplexity {
    pub fn complexity_volume(&self, volume: f64) -> f64 {
        volume / (self.g_newton * self.ads_radius)
    }

    pub fn complexity_action(&self, action: f64) -> f64 {
        action / PI
    }

    pub fn lloyd_bound(&self) -> f64 {
        2.0 * self.mass / PI
    }

    pub fn respects_lloyd_bound(&self, dc_dt: f64) -> bool {
        dc_dt <= self.lloyd_bound() + 1e-14
    }
}

#[derive(Debug, Clone)]
pub struct EntanglementWedge {
    pub boundary_size: f64,
    pub bulk_depth: f64,
}

impl EntanglementWedge {
    pub fn is_nested_in(&self, larger: &EntanglementWedge) -> bool {
        self.boundary_size <= larger.boundary_size + 1e-14
            && self.bulk_depth <= larger.bulk_depth + 1e-14
    }
}

pub fn strong_subadditivity_satisfied(s_ab: f64, s_bc: f64, s_b: f64, s_abc: f64) -> bool {
    s_ab + s_bc >= s_b + s_abc - 1e-14
}

pub fn monogamy_satisfied(s_ab: f64, s_ac: f64, s_a: f64, s_abc: f64) -> bool {
    s_ab + s_ac >= s_a + s_abc - 1e-14
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_qes_reduces_to_rt_when_s_bulk_zero() {
        let qes = QuantumExtremalSurface {
            area: 10.0,
            g_newton: 1.0,
            s_bulk: 0.0,
        };
        assert!(qes.is_classical_rt());
        assert!((qes.generalized_entropy() - 2.5).abs() < 1e-14);
    }

    #[test]
    fn test_page_curve_shape() {
        let page = PageCurve {
            s_bh_initial: 100.0,
            evaporation_rate: 1.0,
        };

        assert!((page.page_time() - 50.0).abs() < 1e-10);

        assert!(page.has_correct_shape(), "Page curve must rise then fall");
    }

    #[test]
    fn test_island_resolves_information_paradox() {
        let page = PageCurve {
            s_bh_initial: 100.0,
            evaporation_rate: 1.0,
        };

        assert!(
            page.resolves_information_paradox(),
            "Island formula must resolve the information paradox"
        );
    }

    #[test]
    fn test_complexity_growth_bounded() {
        let hc = HolographicComplexity {
            mass: 10.0,
            ads_radius: 1.0,
            g_newton: 1.0,
        };

        let bound = hc.lloyd_bound();
        assert!(bound > 0.0);

        assert!(hc.respects_lloyd_bound(bound));
        assert!(!hc.respects_lloyd_bound(bound + 1.0));
    }

    #[test]
    fn test_strong_subadditivity() {
        assert!(strong_subadditivity_satisfied(3.0, 3.0, 2.0, 4.0));

        assert!(!strong_subadditivity_satisfied(1.0, 1.0, 3.0, 3.0));
    }

    #[test]
    fn test_wedge_grows_with_region_size() {
        let small = EntanglementWedge {
            boundary_size: 0.3,
            bulk_depth: 0.5,
        };
        let large = EntanglementWedge {
            boundary_size: 0.6,
            bulk_depth: 0.9,
        };

        assert!(
            small.is_nested_in(&large),
            "Smaller boundary region should have smaller wedge"
        );
        assert!(
            !large.is_nested_in(&small),
            "Larger region should not fit in smaller wedge"
        );
    }

    #[test]
    fn test_h1_qes_transition() {
        let qes1 = QuantumExtremalSurface {
            area: 10.0,
            g_newton: 1.0,
            s_bulk: 1.0,
        };
        let qes2 = QuantumExtremalSurface {
            area: 8.0,
            g_newton: 1.0,
            s_bulk: 3.0,
        };

        let h1 = h1_qes_phase_transition(&qes1, &qes2);
        assert!(
            (h1 - 1.5).abs() < 1e-14,
            "H1 should be |3.5-5.0|=1.5, got {}",
            h1
        );
    }

    #[test]
    fn test_dominant_qes_selects_minimum() {
        let surfaces = vec![
            QuantumExtremalSurface {
                area: 20.0,
                g_newton: 1.0,
                s_bulk: 0.0,
            },
            QuantumExtremalSurface {
                area: 4.0,
                g_newton: 1.0,
                s_bulk: 0.5,
            },
            QuantumExtremalSurface {
                area: 12.0,
                g_newton: 1.0,
                s_bulk: 0.0,
            },
        ];
        let dom = dominant_qes(&surfaces).unwrap();
        assert!((dom.generalized_entropy() - 1.5).abs() < 1e-14);
    }
}
