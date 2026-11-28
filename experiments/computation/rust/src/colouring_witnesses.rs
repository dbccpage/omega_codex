use std::collections::{BTreeMap, BTreeSet};

type Triple = [usize; 3];

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Vertex {
    Base,
    Pin(usize, bool),
    Aux(Triple, usize),
}

// All inputs are positive literals. The base, opposites and all 15 edges are present.
fn edges(triple: Triple, share_all_aux: bool) -> Vec<(Vertex, Vertex)> {
    let mut result = Vec::new();
    let name = if share_all_aux { [0; 3] } else { triple };
    for atom in triple {
        let positive = Vertex::Pin(atom, true);
        let negative = Vertex::Pin(atom, false);
        result.extend([(Vertex::Base, positive), (Vertex::Base, negative), (positive, negative)]);
    }
    for (i, atom) in triple.into_iter().enumerate() {
        let aux = Vertex::Aux(name, i);
        result.push((aux, Vertex::Aux(name, (i + 1) % 3)));
        result.push((aux, Vertex::Pin(atom, true)));
    }
    result
}

fn count_extensions(triples: &[Triple], pins: [bool; 3], share_all_aux: bool) -> usize {
    let graph: Vec<_> = triples.iter().flat_map(|t| edges(*t, share_all_aux)).collect();
    assert_eq!(graph.len(), 15 * triples.len());
    let auxiliaries: BTreeSet<_> = graph.iter().flat_map(|&(u, v)| [u, v])
        .filter(|v| matches!(v, Vertex::Aux(..))).collect();
    let index: BTreeMap<_, _> = auxiliaries.into_iter().enumerate().map(|(i, v)| (v, i)).collect();
    (0..3usize.pow(index.len() as u32)).filter(|word| {
        let color = |v: Vertex| match v {
            Vertex::Base => 2,
            Vertex::Pin(a, positive) => usize::from(pins[a] == positive),
            Vertex::Aux(..) => word / 3usize.pow(index[&v] as u32) % 3,
        };
        graph.iter().all(|&(u, v)| color(u) != color(v))
    }).count()
}

#[test]
fn each_mixed_assignment_has_two_completions() {
    for bits in 0..8 {
        let pins = [bits & 1 != 0, bits & 2 != 0, bits & 4 != 0];
        let mixed = pins[0] != pins[1] || pins[1] != pins[2];
        assert_eq!(count_extensions(&[[0, 1, 2]], pins, false), if mixed { 2 } else { 0 });
    }
}

#[test]
fn names_of_auxiliary_vertices_control_multiplicity() {
    let pins = [false, true, false];
    let a = [0, 0, 1];
    let b = [0, 1, 0];
    assert_eq!(count_extensions(&[a, a], pins, false), 2);
    assert_eq!(count_extensions(&[a, b], pins, false), 4);
    assert_eq!(count_extensions(&[a, b], pins, true), 0);
}
