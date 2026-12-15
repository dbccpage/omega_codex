//! ENC-4: Dynamical Systems
//!
//! Domain: flows, update rules, differential structure, discrete dynamics,
//! fixed-point systems.
//! Wires to kernels k13-k17.
//!
//! Analyzes the dynamical profile of an ATP module — detecting orbits
//! (blessed cycles = intentional flows), cohomology (obstruction/fixed-point
//! candidates), and time-evolution patterns.

use crate::compiler::parser::{AtpModule, Declaration};

/// Dynamical profile of an ATP module.
#[derive(Debug, Clone, Default)]
pub struct DynamicalProfile {
    /// k13: Number of orbit declarations (blessed cycles / flows).
    pub orbit_count: usize,
    /// Names of orbits (for reporting).
    pub orbit_names: Vec<String>,
    /// Number of cohomology declarations (obstruction / fixed-point candidates).
    pub cohomology_count: usize,
    /// Number of self-referencing morphisms (source type == target type).
    pub endomorphism_count: usize,
    /// Whether the module has any dynamical structure.
    pub has_dynamics: bool,
    /// Ratio of orbits to total declarations (dynamism index).
    pub dynamism_index: f64,
}

/// Analyze the dynamical structure of an ATP module.
///
/// Corresponds to ENC-4 (flows, update rules, differential structure,
/// discrete dynamics, fixed-point). Wires to k13-k17 kernels.
pub fn analyze_dynamics(module: &AtpModule) -> DynamicalProfile {
    let mut dp = DynamicalProfile::default();

    module.declarations.iter().for_each(|decl| {
        match decl {
            Declaration::Orbit(o) => {
                dp.orbit_count += 1;
                dp.orbit_names.push(o.name.clone());
                // Check if it's an endomorphism (same source and target).
                if o.source.base_name() == o.target.base_name() {
                    dp.endomorphism_count += 1;
                }
            }
            Declaration::Cohomology(_) => {
                dp.cohomology_count += 1;
            }
            Declaration::Morphism(m) => {
                // Detect endomorphisms (potential discrete dynamics).
                if m.source.base_name() == m.target.base_name() {
                    dp.endomorphism_count += 1;
                }
            }
            _ => {}
        }
    });

    dp.has_dynamics = dp.orbit_count > 0 || dp.endomorphism_count > 0;
    dp.dynamism_index = if module.declarations.is_empty() {
        0.0
    } else {
        dp.orbit_count as f64 / module.declarations.len() as f64
    };

    dp
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::lexer::tokenize;
    use crate::compiler::parser::parse;

    #[test]
    fn test_no_dynamics() {
        let src = "manifold M : Dim(3) where\n  section x : M\n  proof p : ok";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let dp = analyze_dynamics(&module);
        assert!(!dp.has_dynamics);
        assert_eq!(dp.orbit_count, 0);
    }

    #[test]
    fn test_endomorphism_detected() {
        let src = "morphism evolve : State -> State where\n  evolve(x) = step(x)\n  proof p : ok";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let dp = analyze_dynamics(&module);
        assert_eq!(dp.endomorphism_count, 1);
        assert!(dp.has_dynamics);
    }

    #[test]
    fn test_orbit_detected() {
        let src = "orbit feedback : Output -> Input where\n  feedback(r) = adjust(r)\n  proof p : liveness";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let dp = analyze_dynamics(&module);
        assert_eq!(dp.orbit_count, 1);
        assert!(dp.has_dynamics);
        assert!(dp.dynamism_index > 0.0);
    }
}
