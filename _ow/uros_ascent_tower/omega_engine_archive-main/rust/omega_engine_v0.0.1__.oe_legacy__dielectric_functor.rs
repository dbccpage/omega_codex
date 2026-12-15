
use std::f64::consts::PI;

#[derive(Debug, Clone, PartialEq)]
pub struct SpatialRegion {
    pub x_min: f64,
    pub x_max: f64,
}

#[derive(Debug, Clone)]
pub struct ElectricFieldSection {
    pub domain: SpatialRegion,
    pub amplitude: f64,
    pub center: f64,
    pub width: f64,
}

#[derive(Debug, Clone)]
pub struct PolarizationSection {
    pub domain: SpatialRegion,
    pub points: Vec<(f64, f64)>,
}

#[derive(Debug, Clone)]
pub struct SusceptibilityFunctor {
    pub local_amplitude: f64,
    pub non_local_length: f64,
    pub non_local_coupling: f64,
}

#[derive(Debug, Clone)]
pub struct DispersionVerdict {
    pub overlap: Option<SpatialRegion>,
    pub h1_obstruction: f64,
    pub is_local: bool,
    pub has_spatial_dispersion: bool,
}

impl SpatialRegion {
    pub fn intersect(&self, other: &SpatialRegion) -> Option<SpatialRegion> {
        let x_min = self.x_min.max(other.x_min);
        let x_max = self.x_max.min(other.x_max);
        if x_min < x_max {
            Some(SpatialRegion { x_min, x_max })
        } else {
            None
        }
    }

    pub fn length(&self) -> f64 {
        self.x_max - self.x_min
    }
}

impl ElectricFieldSection {
    pub fn evaluate(&self, x: f64) -> f64 {
        if x < self.domain.x_min || x > self.domain.x_max {
            return 0.0;
        }
        let dx = x - self.center;
        self.amplitude * (-(dx * dx) / (2.0 * self.width * self.width)).exp()
    }

    pub fn restrict(&self, target: &SpatialRegion) -> Option<ElectricFieldSection> {
        self.domain
            .intersect(target)
            .map(|new_domain| ElectricFieldSection {
                domain: new_domain,
                amplitude: self.amplitude,
                center: self.center,
                width: self.width,
            })
    }
}

impl SusceptibilityFunctor {
    pub fn apply(&self, field: &ElectricFieldSection, grid_points: usize) -> PolarizationSection {
        let u = &field.domain;
        let dx = u.length() / (grid_points as f64).max(1.0);

        let points = (0..=grid_points)
            .map(|i| {
                let x = u.x_min + (i as f64) * dx;

                let p_local = self.local_amplitude * field.evaluate(x);

                let p_nonlocal = if self.non_local_coupling.abs() > 1e-12 {
                    let mut integral = 0.0;
                    for j in 0..=grid_points {
                        let xp = u.x_min + (j as f64) * dx;
                        let weight = if j == 0 || j == grid_points { 0.5 } else { 1.0 };
                        let kernel = (-(x - xp).abs() / self.non_local_length).exp();
                        integral += weight * kernel * field.evaluate(xp) * dx;
                    }
                    self.non_local_coupling * integral
                } else {
                    0.0
                };

                (x, p_local + p_nonlocal)
            })
            .collect();

        PolarizationSection {
            domain: u.clone(),
            points,
        }
    }
}

impl PolarizationSection {
    pub fn evaluate_grid(&self, x: f64) -> f64 {
        if x < self.domain.x_min || x > self.domain.x_max || self.points.is_empty() {
            return 0.0;
        }

        self.points
            .iter()
            .min_by(|a, b| (a.0 - x).abs().partial_cmp(&(b.0 - x).abs()).unwrap())
            .map(|(_, p)| *p)
            .unwrap_or(0.0)
    }

    pub fn restrict(&self, target: &SpatialRegion) -> Option<PolarizationSection> {
        self.domain.intersect(target).map(|new_domain| {
            let filtered_points = self
                .points
                .iter()
                .filter(|(x, _)| *x >= new_domain.x_min && *x <= new_domain.x_max)
                .cloned()
                .collect();

            PolarizationSection {
                domain: new_domain,
                points: filtered_points,
            }
        })
    }
}

pub fn evaluate_naturality_square(
    functor: &SusceptibilityFunctor,
    field_u: &ElectricFieldSection,
    subdomain_v: &SpatialRegion,
) -> DispersionVerdict {
    let overlap = field_u.domain.intersect(subdomain_v);
    if overlap.is_none() {
        return DispersionVerdict {
            overlap: None,
            h1_obstruction: 0.0,
            is_local: true,
            has_spatial_dispersion: false,
        };
    }
    let target = overlap.unwrap();

    let grid_points = 500;

    let p_u = functor.apply(field_u, grid_points);
    let p1 = p_u.restrict(&target); // This is P_1 on V

    let e_v = field_u.restrict(&target).unwrap();
    let p2 = functor.apply(&e_v, grid_points); // This is P_2 on V

    let mut max_defect = 0.0_f64;

    if let Some(p1_section) = p1 {
        let num_samples = 50;
        let dx = target.length() / num_samples as f64;

        for i in 0..=num_samples {
            let x = target.x_min + (i as f64) * dx;
            let val1 = p1_section.evaluate_grid(x);
            let val2 = p2.evaluate_grid(x);
            max_defect = max_defect.max((val1 - val2).abs());
        }
    }

    let h1 = max_defect;
    let is_local = h1 < 1e-5;

    DispersionVerdict {
        overlap: Some(target),
        h1_obstruction: h1,
        is_local,
        has_spatial_dispersion: !is_local,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_local_response_commutes() {
        let functor = SusceptibilityFunctor {
            local_amplitude: 2.0,
            non_local_length: 0.0,
            non_local_coupling: 0.0,
        };

        let field = ElectricFieldSection {
            domain: SpatialRegion {
                x_min: -10.0,
                x_max: 10.0,
            },
            amplitude: 1.0,
            center: 0.0,
            width: 2.0,
        };

        let subdomain = SpatialRegion {
            x_min: -2.0,
            x_max: 2.0,
        };
        let verdict = evaluate_naturality_square(&functor, &field, &subdomain);

        assert!(
            verdict.is_local,
            "Local susceptibility should commute with restriction, H1 = {}",
            verdict.h1_obstruction
        );
        assert!(
            !verdict.has_spatial_dispersion,
            "Local response has no spatial dispersion"
        );
        assert!(verdict.h1_obstruction < 1e-10, "Defect is identically zero");
    }

    #[test]
    fn test_nonlocal_response_fails_commutativity() {
        let functor = SusceptibilityFunctor {
            local_amplitude: 1.0,
            non_local_length: 5.0, // Strong spatial non-locality
            non_local_coupling: 0.5,
        };

        let field = ElectricFieldSection {
            domain: SpatialRegion {
                x_min: -20.0,
                x_max: 20.0,
            },
            amplitude: 1.0,
            center: 5.0, // Pulse center is outside V
            width: 3.0,
        };

        let subdomain = SpatialRegion {
            x_min: -5.0,
            x_max: 0.0,
        };
        let verdict = evaluate_naturality_square(&functor, &field, &subdomain);

        assert!(
            !verdict.is_local,
            "Non-local susceptibility fails to commute with restriction."
        );
        assert!(
            verdict.has_spatial_dispersion,
            "Spatial dispersion correctly detected."
        );
        assert!(
            verdict.h1_obstruction > 0.1,
            "H1 obstruction must be strictly positive: {}",
            verdict.h1_obstruction
        );
    }

    #[test]
    fn test_h1_scales_with_dispersion_coupling() {
        let field = ElectricFieldSection {
            domain: SpatialRegion {
                x_min: -10.0,
                x_max: 10.0,
            },
            amplitude: 1.0,
            center: 2.0,
            width: 1.0,
        };
        let subdomain = SpatialRegion {
            x_min: -5.0,
            x_max: 0.0,
        };

        let functor_weak = SusceptibilityFunctor {
            local_amplitude: 1.0,
            non_local_length: 2.0,
            non_local_coupling: 0.1,
        };
        let verdict_weak = evaluate_naturality_square(&functor_weak, &field, &subdomain);

        let functor_strong = SusceptibilityFunctor {
            local_amplitude: 1.0,
            non_local_length: 2.0,
            non_local_coupling: 0.5,
        };
        let verdict_strong = evaluate_naturality_square(&functor_strong, &field, &subdomain);

        assert!(
            verdict_strong.h1_obstruction > verdict_weak.h1_obstruction,
            "Stronger non-local coupling produces larger H1 obstruction."
        );
    }
}
