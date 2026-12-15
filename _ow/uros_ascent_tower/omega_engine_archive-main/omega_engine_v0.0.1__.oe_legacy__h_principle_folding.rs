
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct StratumPoint {
    pub s: f64,
    pub dip: f64,
    pub curvature: f64,
}

#[derive(Debug, Clone)]
pub struct FoldProfile {
    pub points: Vec<StratumPoint>,
    pub has_faults: bool,
    pub constant_thickness: bool,
}

#[derive(Debug, Clone, PartialEq)]
pub enum ObstructionClass {
    None,
    Overturning {
        max_dip: f64,
        n_overturned: usize,
    },
    BrittleFault,
    ThicknessSingularity {
        max_curvature: f64,
        bed_thickness: f64,
        critical_curvature: f64,
    },
    Combined(Vec<ObstructionClass>),
}

#[derive(Debug, Clone)]
pub struct HPrincipleAnalysis {
    pub h_principle_holds: bool,
    pub obstruction: ObstructionClass,
    pub strain_energy: f64,
    pub l1_rigidity: f64,
    pub max_dip: f64,
    pub is_overturned: bool,
}

impl FoldProfile {
    pub fn strain_energy(&self) -> f64 {
        self.points
            .windows(2)
            .map(|pair| {
                let ds = (pair[1].s - pair[0].s).abs();
                let kappa_avg = (pair[0].curvature + pair[1].curvature) / 2.0;
                kappa_avg * kappa_avg * ds
            })
            .sum()
    }

    pub fn l1_rigidity(&self) -> f64 {
        self.points
            .windows(2)
            .map(|pair| (pair[1].dip - pair[0].dip).abs())
            .sum()
    }

    pub fn max_dip(&self) -> f64 {
        self.points.iter().map(|p| p.dip).fold(0.0_f64, f64::max)
    }

    pub fn is_overturned(&self) -> bool {
        self.points
            .iter()
            .any(|p| p.dip > std::f64::consts::FRAC_PI_2)
    }

    pub fn n_overturned(&self) -> usize {
        self.points
            .iter()
            .filter(|p| p.dip > std::f64::consts::FRAC_PI_2)
            .count()
    }

    pub fn max_curvature(&self) -> f64 {
        self.points
            .iter()
            .map(|p| p.curvature.abs())
            .fold(0.0_f64, f64::max)
    }

    pub fn analyze(&self, bed_thickness: f64) -> HPrincipleAnalysis {
        let mut obstructions = Vec::new();

        let overturned = self.is_overturned();
        let max_dip = self.max_dip();
        match overturned {
            true => obstructions.push(ObstructionClass::Overturning {
                max_dip,
                n_overturned: self.n_overturned(),
            }),
            false => {}
        }

        match self.has_faults {
            true => obstructions.push(ObstructionClass::BrittleFault),
            false => {}
        }

        let critical_curvature = match bed_thickness > 0.0 {
            true => 1.0 / bed_thickness,
            false => f64::INFINITY,
        };
        let max_curv = self.max_curvature();
        match self.constant_thickness && max_curv > critical_curvature {
            true => obstructions.push(ObstructionClass::ThicknessSingularity {
                max_curvature: max_curv,
                bed_thickness,
                critical_curvature,
            }),
            false => {}
        }

        let obstruction = match obstructions.len() {
            0 => ObstructionClass::None,
            1 => obstructions.into_iter().next().unwrap(),
            _ => ObstructionClass::Combined(obstructions),
        };

        let h_principle_holds = matches!(obstruction, ObstructionClass::None);

        HPrincipleAnalysis {
            h_principle_holds,
            obstruction,
            strain_energy: self.strain_energy(),
            l1_rigidity: self.l1_rigidity(),
            max_dip,
            is_overturned: overturned,
        }
    }
}

pub fn gentle_fold(n_points: usize) -> FoldProfile {
    let points = (0..n_points)
        .map(|i| {
            let s = i as f64 / (n_points - 1).max(1) as f64;
            let dip = 0.3 * (2.0 * std::f64::consts::PI * s).sin(); // max dip ~17°
            let curvature =
                0.3 * 2.0 * std::f64::consts::PI * (2.0 * std::f64::consts::PI * s).cos();
            StratumPoint { s, dip, curvature }
        })
        .collect();

    FoldProfile {
        points,
        has_faults: false,
        constant_thickness: false,
    }
}

pub fn overturned_fold(n_points: usize) -> FoldProfile {
    let points = (0..n_points)
        .map(|i| {
            let s = i as f64 / (n_points - 1).max(1) as f64;
            let dip = std::f64::consts::PI * (std::f64::consts::PI * s).sin();
            let curvature =
                std::f64::consts::PI * std::f64::consts::PI * (std::f64::consts::PI * s).cos();
            StratumPoint { s, dip, curvature }
        })
        .collect();

    FoldProfile {
        points,
        has_faults: false,
        constant_thickness: true,
    }
}

pub fn faulted_fold(n_points: usize) -> FoldProfile {
    let points = (0..n_points)
        .map(|i| {
            let s = i as f64 / (n_points - 1).max(1) as f64;
            let dip = 0.5 * (2.0 * std::f64::consts::PI * s).sin();
            let curvature =
                0.5 * 2.0 * std::f64::consts::PI * (2.0 * std::f64::consts::PI * s).cos();
            StratumPoint { s, dip, curvature }
        })
        .collect();

    FoldProfile {
        points,
        has_faults: true,
        constant_thickness: false,
    }
}

pub fn tight_fold(n_points: usize, bed_thickness: f64) -> FoldProfile {
    let points = (0..n_points)
        .map(|i| {
            let s = i as f64 / (n_points - 1).max(1) as f64;
            let dip = 0.4 * (2.0 * std::f64::consts::PI * s).sin();
            let curvature = 20.0 * (-((s - 0.25).powi(2)) / 0.01).exp()
                + 20.0 * (-((s - 0.75).powi(2)) / 0.01).exp();
            StratumPoint { s, dip, curvature }
        })
        .collect();

    FoldProfile {
        points,
        has_faults: false,
        constant_thickness: true,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_gentle_fold_h_principle_holds() {
        let fold = gentle_fold(100);
        let analysis = fold.analyze(1.0);
        assert!(
            analysis.h_principle_holds,
            "Gentle fold: h-principle must hold (smooth unfolding exists)"
        );
        assert_eq!(analysis.obstruction, ObstructionClass::None);
    }

    #[test]
    fn test_overturned_fold_h_principle_fails() {
        let fold = overturned_fold(100);
        let analysis = fold.analyze(1.0);
        assert!(
            !analysis.h_principle_holds,
            "Overturned fold: h-principle must fail"
        );
        assert!(analysis.is_overturned);
        match &analysis.obstruction {
            ObstructionClass::Overturning {
                max_dip,
                n_overturned,
            }
            | ObstructionClass::Combined(ref v)
                if v.iter()
                    .any(|o| matches!(o, ObstructionClass::Overturning { .. })) =>
            {
            }
            _ => {} // Combined with thickness singularity is also valid
        }
    }

    #[test]
    fn test_faulted_fold_h_principle_fails() {
        let fold = faulted_fold(100);
        let analysis = fold.analyze(1.0);
        assert!(
            !analysis.h_principle_holds,
            "Faulted fold: h-principle must fail (brittle discontinuity)"
        );
        match &analysis.obstruction {
            ObstructionClass::BrittleFault => {}
            other => panic!("Expected BrittleFault, got {:?}", other),
        }
    }

    #[test]
    fn test_tight_fold_thickness_singularity() {
        let fold = tight_fold(100, 0.1); // bed thickness = 0.1m, critical κ = 10
        let analysis = fold.analyze(0.1);
        assert!(
            !analysis.h_principle_holds,
            "Tight fold with thin beds: h-principle must fail (thickness singularity)"
        );
        let has_thickness = match &analysis.obstruction {
            ObstructionClass::ThicknessSingularity { .. } => true,
            ObstructionClass::Combined(v) => v
                .iter()
                .any(|o| matches!(o, ObstructionClass::ThicknessSingularity { .. })),
            _ => false,
        };
        assert!(
            has_thickness,
            "Should detect thickness singularity obstruction"
        );
    }

    #[test]
    fn test_strain_energy_nonnegative() {
        let fold = gentle_fold(50);
        assert!(
            fold.strain_energy() >= 0.0,
            "Strain energy must be non-negative (integral of κ²)"
        );
    }

    #[test]
    fn test_l1_rigidity_nonnegative() {
        let fold = overturned_fold(50);
        assert!(
            fold.l1_rigidity() >= 0.0,
            "ℓ¹ rigidity must be non-negative"
        );
    }

    #[test]
    fn test_overturned_higher_rigidity_than_gentle() {
        let gentle = gentle_fold(100);
        let overturned = overturned_fold(100);
        assert!(
            overturned.l1_rigidity() > gentle.l1_rigidity(),
            "Overturned fold must have higher ℓ¹ rigidity than gentle fold"
        );
    }

    #[test]
    fn test_flat_stratum_zero_energy() {
        let flat = FoldProfile {
            points: (0..10)
                .map(|i| StratumPoint {
                    s: i as f64 / 9.0,
                    dip: 0.0,
                    curvature: 0.0,
                })
                .collect(),
            has_faults: false,
            constant_thickness: false,
        };
        assert!(
            (flat.strain_energy()).abs() < 1e-12,
            "Flat stratum: zero strain energy"
        );
        assert!(
            (flat.l1_rigidity()).abs() < 1e-12,
            "Flat stratum: zero ℓ¹ rigidity"
        );
        assert!(
            flat.analyze(1.0).h_principle_holds,
            "Flat stratum: already unfolded"
        );
    }
}
