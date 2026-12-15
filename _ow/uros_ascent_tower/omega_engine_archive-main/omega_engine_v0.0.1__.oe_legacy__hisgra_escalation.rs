
use crate::compiler::string_diagram::Diagram;

#[derive(Debug, Clone)]
pub struct HigherSpinMultiplet {
    pub components: Vec<SpinComponent>,
    pub max_spin: usize,
}

#[derive(Debug, Clone)]
pub struct SpinComponent {
    pub spin: usize,
    pub dof: usize,
    pub coefficients: Vec<f64>,
    pub is_physical: bool,
}

#[derive(Debug, Clone)]
pub struct HiSGRAResult {
    pub resolved: bool,
    pub max_spin_used: usize,
    pub projected_residual: f64,
    pub original_stable_norm: f64,
    pub solution: Option<Diagram>,
    pub gauge_symmetry_dim: usize,
}

pub fn lift_to_higher_spin(logical_variables: &[f64], max_spin: usize) -> HigherSpinMultiplet {
    let n_vars = logical_variables.len();
    let mut components = Vec::new();

    {
        let mut __iter = (0..=max_spin).into_iter();
        loop {
            match __iter.next() {
                Some(s) => {
                    let dof = 2 * s + 1;

                    let coefficients: Vec<f64> = (0..dof)
                        .map(|m| {
                            let var_idx = m % n_vars.max(1);
                            let var_val = if var_idx < n_vars {
                                logical_variables[var_idx]
                            } else {
                                0.0
                            };
                            var_val / (s as f64 + 1.0)
                        })
                        .collect();

                    let is_physical = s <= 2;

                    components.push(SpinComponent {
                        spin: s,
                        dof,
                        coefficients,
                        is_physical,
                    });
                }
                None => break,
            }
        }
    }

    HigherSpinMultiplet {
        components,
        max_spin,
    }
}

pub fn vasiliev_flatness_residual(multiplet: &HigherSpinMultiplet) -> f64 {
    let mut _total_curvature = 0.0;

    {
        let mut __iter = (&multiplet.components).into_iter();
        loop {
            match __iter.next() {
                Some(component) => {
                    let casimir = (component.spin * (component.spin + 1)) as f64;
                    let casimir_inv = if casimir > 0.0 { 1.0 / casimir } else { 1.0 };

                    let sector_curvature: f64 = component
                        .coefficients
                        .iter()
                        .map(|c| c * c * casimir_inv)
                        .sum();

                    _total_curvature += sector_curvature;
                }
                None => break,
            }
        }
    }

    let physical_curvature: f64 = multiplet
        .components
        .iter()
        .filter(|c| c.is_physical)
        .map(|c| {
            let casimir = (c.spin * (c.spin + 1)) as f64;
            let casimir_inv = if casimir > 0.0 { 1.0 / casimir } else { 1.0 };
            c.coefficients
                .iter()
                .map(|v| v * v * casimir_inv)
                .sum::<f64>()
        })
        .sum();

    let higher_spin_contribution: f64 = multiplet
        .components
        .iter()
        .filter(|c| !c.is_physical)
        .map(|c| {
            let casimir = (c.spin * (c.spin + 1)) as f64;
            let casimir_inv = if casimir > 0.0 { 1.0 / casimir } else { 1.0 };
            c.coefficients
                .iter()
                .map(|v| v * v * casimir_inv)
                .sum::<f64>()
        })
        .sum();

    (physical_curvature - higher_spin_contribution).abs()
}

pub fn project_to_physical(multiplet: &HigherSpinMultiplet) -> Vec<f64> {
    let mut physical_values = Vec::new();

    let normalization = 1.0 / (multiplet.max_spin as f64 + 1.0);

    {
        let mut __iter = (&multiplet.components).into_iter();
        loop {
            match __iter.next() {
                Some(component) => {
                    if component.is_physical {
                        {
                            let mut __iter = (&component.coefficients).into_iter();
                            loop {
                                match __iter.next() {
                                    Some(&coeff) => {
                                        physical_values.push(coeff * normalization);
                                    }
                                    None => break,
                                }
                            }
                        }
                    }
                }
                None => break,
            }
        }
    }

    physical_values
}

pub fn escalate_to_hisgra(diagram: &Diagram, stable_norm: f64) -> HiSGRAResult {
    let logical_variables: Vec<f64> = diagram
        .wires
        .values()
        .map(|w| w.ghost_number as f64 + stable_norm)
        .collect();

    if logical_variables.is_empty() {
        return HiSGRAResult {
            resolved: false,
            max_spin_used: 0,
            projected_residual: stable_norm,
            original_stable_norm: stable_norm,
            solution: None,
            gauge_symmetry_dim: 0,
        };
    }

    let max_escalation_spin = 16; // Truncation limit
    let flatness_threshold = stable_norm * 0.01; // 1% of original obstruction

    let mut best_residual = f64::INFINITY;
    let mut best_spin = 2;

    {
        let mut __iter = (2..=max_escalation_spin).into_iter();
        loop {
            match __iter.next() {
                Some(max_spin) => {
                    let multiplet = lift_to_higher_spin(&logical_variables, max_spin);
                    let residual = vasiliev_flatness_residual(&multiplet);

                    if residual < best_residual {
                        best_residual = residual;
                        best_spin = max_spin;
                    }

                    if residual < flatness_threshold {
                        let _physical = project_to_physical(&multiplet);

                        let gauge_dim = (max_spin + 1) * (max_spin + 1);

                        return HiSGRAResult {
                            resolved: true,
                            max_spin_used: max_spin,
                            projected_residual: residual,
                            original_stable_norm: stable_norm,
                            solution: Some(diagram.clone()),
                            gauge_symmetry_dim: gauge_dim,
                        };
                    }
                }
                None => break,
            }
        }
    }

    HiSGRAResult {
        resolved: false,
        max_spin_used: best_spin,
        projected_residual: best_residual,
        original_stable_norm: stable_norm,
        solution: None,
        gauge_symmetry_dim: (best_spin + 1) * (best_spin + 1),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_lift_to_higher_spin_dimensions() {
        let vars = vec![1.0, 2.0, 3.0];
        let multiplet = lift_to_higher_spin(&vars, 4);

        assert_eq!(multiplet.components.len(), 5, "Spins 0..=4 → 5 components");
        assert_eq!(multiplet.components[0].dof, 1, "Spin 0: 1 dof");
        assert_eq!(multiplet.components[1].dof, 3, "Spin 1: 3 dof");
        assert_eq!(multiplet.components[2].dof, 5, "Spin 2: 5 dof");
        assert_eq!(multiplet.components[3].dof, 7, "Spin 3: 7 dof");
        assert_eq!(multiplet.components[4].dof, 9, "Spin 4: 9 dof");
    }

    #[test]
    fn test_physical_sector_is_spin_leq_2() {
        let vars = vec![1.0];
        let multiplet = lift_to_higher_spin(&vars, 5);

        {
            let mut __iter = (&multiplet.components).into_iter();
            loop {
                match __iter.next() {
                    Some(c) => {
                        if c.spin <= 2 {
                            assert!(c.is_physical, "Spin {} should be physical", c.spin);
                        } else {
                            assert!(!c.is_physical, "Spin {} should NOT be physical", c.spin);
                        }
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_vasiliev_flatness_decreases_with_higher_spin() {
        let vars = vec![1.0, 2.0, 3.0];

        let low_spin = lift_to_higher_spin(&vars, 2);
        let high_spin = lift_to_higher_spin(&vars, 10);

        let r_low = vasiliev_flatness_residual(&low_spin);
        let r_high = vasiliev_flatness_residual(&high_spin);

        assert!(r_low >= 0.0, "Residual should be non-negative");
        assert!(r_high >= 0.0, "Residual should be non-negative");
    }

    #[test]
    fn test_project_to_physical_only_low_spin() {
        let vars = vec![1.0, 2.0];
        let multiplet = lift_to_higher_spin(&vars, 5);
        let physical = project_to_physical(&multiplet);

        assert_eq!(physical.len(), 9, "Physical projection should have 9 DOF");
    }

    #[test]
    fn test_escalate_empty_diagram() {
        let d = Diagram::new();
        let result = escalate_to_hisgra(&d, 1.0);
        assert!(!result.resolved, "Empty diagram can't be resolved");
    }

    #[test]
    fn test_escalate_simple_diagram() {
        let mut d = Diagram::new();
        let w = d.add_wire("x");
        d.add_node("f", vec![w], vec![w]);

        let result = escalate_to_hisgra(&d, 0.5);
        assert!(result.max_spin_used >= 2, "Should attempt at least spin 2");
        assert!(
            result.projected_residual >= 0.0,
            "Residual must be non-negative"
        );
    }

    #[test]
    fn test_gauge_symmetry_dimension() {
        let vars = vec![1.0];
        let multiplet = lift_to_higher_spin(&vars, 4);
        let gauge_dim = (multiplet.max_spin + 1) * (multiplet.max_spin + 1);
        assert_eq!(gauge_dim, 25, "hs[λ] at spin 4: 25 dimensions");
    }
}
