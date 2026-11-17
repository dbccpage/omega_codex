use serde::Deserialize;
use simplex_nf::{check, circulation_of, verify_potential, Edge, Graph, Step, Witness};
use std::collections::BTreeMap;
use std::path::PathBuf;

#[derive(Deserialize)]
struct Fixture {
    cases: Vec<Case>,
}

#[derive(Deserialize)]
struct Case {
    id: String,
    vertices: Vec<String>,
    edges: Vec<JsonEdge>,
    faces: Vec<Vec<usize>>,
    expect: String,
}

#[derive(Deserialize)]
struct JsonEdge {
    src: String,
    tgt: String,
    weight: i64,
}

fn fixture() -> Fixture {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../dag/derivations/bqnf/fixtures/cochain_cases.json");
    serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap()
}

fn graph_of(case: &Case) -> Graph {
    let index: BTreeMap<_, _> = case
        .vertices
        .iter()
        .enumerate()
        .map(|(i, name)| (name.as_str(), i))
        .collect();
    Graph {
        vertex_count: case.vertices.len(),
        edges: case
            .edges
            .iter()
            .map(|edge| Edge {
                src: index[edge.src.as_str()],
                tgt: index[edge.tgt.as_str()],
                weight: edge.weight,
            })
            .collect(),
    }
}

fn face_sum(graph: &Graph, face: &[usize]) -> i64 {
    face.iter().map(|index| graph.edges[*index].weight).sum()
}

fn assert_case(case: &Case) {
    let graph = graph_of(case);
    let witness = check(&graph).unwrap_or_else(|err| panic!("{}: {err}", case.id));
    match case.expect.as_str() {
        "potential" => match witness {
            Witness::Potential(potential) => {
                verify_potential(&graph, &potential).unwrap();
                independent_potential(&graph, &potential);
            }
            Witness::Cycle { .. } => panic!("{} returned a cycle for an exact defect", case.id),
        },
        "cycle" => match witness {
            Witness::Cycle { steps, circulation } => {
                let recomputed = circulation_of(&graph, &steps).unwrap();
                assert_eq!(recomputed, circulation, "{}", case.id);
                assert_ne!(circulation, 0, "{}", case.id);
                independent_cycle(&graph, &steps, circulation);
            }
            Witness::Potential(_) => {
                panic!("{} returned a potential for a non-exact defect", case.id)
            }
        },
        other => panic!("unknown expectation {other}"),
    }
}

fn independent_potential(graph: &Graph, potential: &[i64]) {
    for edge in &graph.edges {
        assert_eq!(edge.weight, potential[edge.tgt] - potential[edge.src]);
    }
}

fn independent_cycle(graph: &Graph, steps: &[Step], circulation: i64) {
    let mut walk = Vec::new();
    let mut sum = 0_i128;
    for step in steps {
        let edge = &graph.edges[step.edge];
        let weight = i128::from(edge.weight);
        let (from, to, signed_weight) = if step.reversed {
            (edge.tgt, edge.src, -weight)
        } else {
            (edge.src, edge.tgt, weight)
        };
        if let Some(previous) = walk.last() {
            assert_eq!(*previous, from);
        } else {
            walk.push(from);
        }
        walk.push(to);
        sum += signed_weight;
    }
    assert!(!walk.is_empty());
    assert_eq!(walk.first(), walk.last());
    assert_eq!(sum, i128::from(circulation));
}

#[test]
fn zero_defect_returns_checkable_potential() {
    let fixture = fixture();
    let case = fixture
        .cases
        .iter()
        .find(|case| case.id == "zero_defect")
        .unwrap();
    assert_case(case);
    assert!(case.faces.is_empty());
}

#[test]
fn exact_defect_returns_checkable_potential() {
    let fixture = fixture();
    let case = fixture
        .cases
        .iter()
        .find(|case| case.id == "nonzero_exact_defect")
        .unwrap();
    assert_case(case);
    let graph = graph_of(case);
    match check(&graph).unwrap() {
        Witness::Potential(potential) => assert_eq!(potential, vec![0, 4]),
        Witness::Cycle { .. } => panic!("exact edge was reported as a cycle"),
    }
}

#[test]
fn unfilled_cycle_has_nonzero_circulation() {
    let fixture = fixture();
    let case = fixture
        .cases
        .iter()
        .find(|case| case.id == "unfilled_cycle_nonzero_circulation")
        .unwrap();
    assert!(case.faces.is_empty());
    assert_case(case);
}

#[test]
fn filled_triangle_closure_violation_is_a_nonzero_cycle() {
    let fixture = fixture();
    let case = fixture
        .cases
        .iter()
        .find(|case| case.id == "filled_triangle_closure_violation")
        .unwrap();
    let graph = graph_of(case);
    assert_eq!(case.faces.len(), 1);
    assert_ne!(
        face_sum(&graph, &case.faces[0]),
        0,
        "declared face is a closure violation"
    );
    assert_case(case);
}

#[test]
fn disconnected_components_have_independent_constants() {
    let fixture = fixture();
    let case = fixture
        .cases
        .iter()
        .find(|case| case.id == "disconnected_exact_components")
        .unwrap();
    let graph = graph_of(case);
    let Witness::Potential(potential) = check(&graph).unwrap() else {
        panic!("disconnected exact graph returned a cycle");
    };
    independent_potential(&graph, &potential);
    let mut shifted = potential.clone();
    shifted[2] += 7;
    shifted[3] += 7;
    independent_potential(&graph, &shifted);
    shifted[3] += 1;
    assert!(verify_potential(&graph, &shifted).is_err());
}

#[test]
fn parallel_edges_and_loops_have_checkable_obstructions() {
    for edges in [
        vec![
            Edge {
                src: 0,
                tgt: 1,
                weight: 2,
            },
            Edge {
                src: 0,
                tgt: 1,
                weight: 3,
            },
        ],
        vec![
            Edge {
                src: 0,
                tgt: 1,
                weight: 2,
            },
            Edge {
                src: 1,
                tgt: 0,
                weight: 3,
            },
        ],
        vec![Edge {
            src: 0,
            tgt: 0,
            weight: 1,
        }],
    ] {
        let graph = Graph {
            vertex_count: 2,
            edges,
        };
        let Witness::Cycle { steps, circulation } = check(&graph).unwrap() else {
            panic!("expected an obstruction");
        };
        assert_ne!(circulation, 0);
        assert_eq!(circulation_of(&graph, &steps), Ok(circulation));
        independent_cycle(&graph, &steps, circulation);
    }
}

#[test]
fn witness_verifiers_reject_invalid_edges() {
    let mut graph = Graph {
        vertex_count: 2,
        edges: vec![Edge {
            src: 0,
            tgt: 1,
            weight: 1,
        }],
    };
    assert!(circulation_of(
        &graph,
        &[Step {
            edge: 0,
            reversed: false
        }]
    )
    .is_err());
    assert!(circulation_of(
        &graph,
        &[Step {
            edge: 1,
            reversed: false
        }]
    )
    .is_err());
    graph.edges[0].tgt = 2;
    assert!(verify_potential(&graph, &[0, 1]).is_err());
}
