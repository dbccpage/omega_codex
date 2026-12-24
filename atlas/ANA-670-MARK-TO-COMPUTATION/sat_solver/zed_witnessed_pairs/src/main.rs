//! Compare Zed's integer constraint solver with direct Boolean enumeration
//! for every simple labelled graph on five vertices. An edge records the two
//! positions named by a witnessed-difference report.

use engine_solvers::solver_sat_dpll::BooleanProblem;

const VERTICES: u32 = 5;
type Edge = (u32, u32);

fn has_boolean_colouring(edges: &[Edge]) -> bool {
    (0..1_u32 << VERTICES).any(|bits| {
        let colour = |vertex: u32| (bits >> vertex) & 1;
        edges.iter().all(|&(i, j)| colour(i) != colour(j))
    })
}

fn solve_with_zed(edges: &[Edge]) -> Result<bool, Box<dyn std::error::Error>> {
    let contexts = edges
        .iter()
        .map(|&(i, j)| vec![i as usize, j as usize])
        .collect::<Vec<_>>();
    let problem = BooleanProblem::new(VERTICES as usize, &[], &contexts)?;
    let Some(model) = omega_zed_solver::solve_binary(&problem)? else {
        return Ok(false);
    };
    assert_eq!(model.len(), VERTICES as usize);
    assert!(
        edges
            .iter()
            .all(|&(i, j)| model[i as usize] != model[j as usize])
    );
    Ok(true)
}

fn check_zed_predicates() -> Result<(), Box<dyn std::error::Error>> {
    use zed_intern::Interner;
    use zed_kernel::Value;
    use zed_span::FileId;

    let source = include_str!("../difference.zed");
    let mut names = Interner::new();
    let (_, _, _, module) = zed_check::elaborate_module_source(FileId(0), source, &mut names)?;
    let named = names.intern("named_pair");
    let erased = names.intern("erased_triple");
    for a in [false, true] {
        for b in [false, true] {
            let pair = [Value::Bool(a), Value::Bool(b)];
            assert_eq!(
                module.kernel.eval_call(named, &pair, &mut names)?,
                Value::Bool(a != b)
            );
            for c in [false, true] {
                let triple = [Value::Bool(a), Value::Bool(b), Value::Bool(c)];
                let ones = u8::from(a) + u8::from(b) + u8::from(c);
                assert_eq!(
                    module.kernel.eval_call(erased, &triple, &mut names)?,
                    Value::Bool(ones == 1 || ones == 2)
                );
            }
        }
    }
    println!("Zed kernel: 4 named-pair and 8 erased-triple truth-table rows passed.");
    Ok(())
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    check_zed_predicates()?;
    let pairs: Vec<Edge> = (0..VERTICES)
        .flat_map(|i| (i + 1..VERTICES).map(move |j| (i, j)))
        .collect();
    let graph_count = 1_u32 << pairs.len();
    let mut sat = 0;
    for graph in 0..graph_count {
        let edges: Vec<_> = pairs
            .iter()
            .enumerate()
            .filter(|(index, _)| graph & (1 << index) != 0)
            .map(|(_, edge)| *edge)
            .collect();
        let found = solve_with_zed(&edges)?;
        assert_eq!(found, has_boolean_colouring(&edges), "graph mask {graph}");
        sat += u32::from(found);
    }
    println!(
        "{graph_count} graphs, {sat} SAT with checked model, {} UNSAT. All match enumeration.",
        graph_count - sat
    );
    Ok(())
}
