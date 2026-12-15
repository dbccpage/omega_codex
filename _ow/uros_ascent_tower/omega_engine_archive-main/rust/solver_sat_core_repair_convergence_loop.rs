use crate::obstruction_engine::evaluators::descent_evaluator::{
    DescentEvaluator, ObstructionCoordinates,
};
use crate::obstruction_engine::generators::CandidateGenerator;
use crate::obstruction_engine::types::alternating_projection_dtos::{
    Level, MultiScaleSystem, ProjectionDichotomy, ProjectionResult,
};
use crate::obstruction_engine::types::{FinitePosetGraph, Section};

pub fn run_alternating_projection_loop(
    poset: FinitePosetGraph,
    section: Section,
    generators: &[Box<dyn CandidateGenerator<Level, Level>>],
    evaluator: &DescentEvaluator,
) -> ProjectionResult {
    let current = Level {
        poset,
        section,
        phi: f64::INFINITY,
    };

    let mut accepted = current;

    for generator in generators {
        for candidate in generator.generate(&accepted) {
            let old_coords = ObstructionCoordinates {
                phi_1: accepted.phi,
                gamma_2: 0.0,
                r_cl: 0.0,
                xi: 0.0,
                phi_1_solver: accepted.phi,
            };
            let new_coords = ObstructionCoordinates {
                phi_1: candidate.phi,
                gamma_2: 0.0,
                r_cl: 0.0,
                xi: 0.0,
                phi_1_solver: candidate.phi,
            };

            let config =
                crate::obstruction_engine::evaluators::descent_evaluator::DescentConfig::default();
            let (decision, _) =
                crate::obstruction_engine::evaluators::descent_evaluator::DescentEvaluator::accept(
                    old_coords, new_coords, &config,
                );
            if decision
                == crate::obstruction_engine::evaluators::evaluation_result::EvaluationDecision::Accept
            {
                accepted = candidate;
            }
        }
    }

    ProjectionResult {
        system: MultiScaleSystem {
            levels: vec![accepted],
            maps: Vec::new(),
        },
        // diagnostics only, no policy-derived metadata
        steps: Vec::new(),
        converged: false,
        phi_star: 0.0,
        dichotomy: ProjectionDichotomy::Resolution,
        phi_meta: 0.0,
    }
}
