use std::collections::BTreeMap;

// A key lists the head of the formal edge leaving each tail in vertex order.
type Polynomial = BTreeMap<Vec<usize>, usize>;

fn single_cycle(next: &[usize]) -> bool {
    if next.is_empty() {
        return true;
    }
    let mut seen = vec![false; next.len()];
    let mut vertex = 0;
    for _ in 0..next.len() {
        if seen[vertex] {
            return false;
        }
        seen[vertex] = true;
        vertex = next[vertex];
    }
    vertex == 0
}

fn cycle_polynomial(n: usize) -> Polynomial {
    fn visit(next: &mut [usize], at: usize, out: &mut Polynomial) {
        if at == next.len() {
            if single_cycle(next) {
                *out.entry(next.to_vec()).or_default() += 1;
            }
            return;
        }
        for i in at..next.len() {
            next.swap(i, at);
            visit(next, at + 1, out);
            next.swap(i, at);
        }
    }
    let mut out = Polynomial::new();
    visit(&mut (0..n).collect::<Vec<_>>(), 0, &mut out);
    out
}

fn position_tables(n: usize, anchored: bool) -> Polynomial {
    if n == 0 {
        return BTreeMap::from([(Vec::new(), 1)]);
    }
    let mut out = Polynomial::new();
    for mask in 0..(1u32 << (n * n)) {
        if anchored && mask & 1 == 0 {
            continue;
        }
        let mut order = Vec::new();
        let mut columns = 0u32;
        for i in 0..n {
            let row = (mask >> (i * n)) & ((1 << n) - 1);
            if row.count_ones() != 1 || columns & row != 0 {
                break;
            }
            columns |= row;
            order.push(row.trailing_zeros() as usize);
        }
        if order.len() == n {
            let mut edges = vec![0; n];
            for i in 0..n {
                edges[order[i]] = order[(i + 1) % n];
            }
            *out.entry(edges).or_default() += 1;
        }
    }
    out
}

#[test]
fn directed_cycles_match_anchored_tables() {
    for n in 0..=4 {
        let cycles = cycle_polynomial(n);
        assert_eq!(position_tables(n, true), cycles);
        let mut repeated = cycles;
        for coefficient in repeated.values_mut() {
            *coefficient *= n.max(1);
        }
        assert_eq!(position_tables(n, false), repeated);
    }
    assert!(!single_cycle(&[1, 0, 3, 2]));
}

#[test]
fn cancellation_depends_on_the_coefficient_field() {
    let two = vec![1, 0];
    assert_eq!(position_tables(2, true)[&two] % 2, 1);
    assert_eq!(position_tables(2, false)[&two] % 2, 0);
    let anchored = position_tables(3, true);
    let unanchored = position_tables(3, false);
    for edges in [vec![1, 2, 0], vec![2, 0, 1]] {
        assert_eq!(anchored[&edges] % 3, 1);
        assert_eq!(unanchored[&edges] % 3, 0);
    }
    assert_eq!(anchored.len(), 2);
    assert_eq!(anchored.values().sum::<usize>() % 2, 0);
}

fn single_incidence(variable: usize, row: usize, edge: usize, left: usize, right: usize,
                    tabs: usize) -> bool {
    // Side options 0, 1, 2 represent Some(false), Some(true), None.
    let tab = |t| tabs & (1usize << t) != 0usize;
    let edge_ports = (0usize..4).all(|t| (edge == t) ^ !tab(t));
    let left_ports = ((left == 2) ^ (variable == 1))
        && (0usize..2).all(|b| (left == b) ^ !tab(2 + b));
    let right_ports = ((right == 2) ^ (row == 1))
        && (0usize..2).all(|b| (right == b) ^ !tab(2 * b + 1));
    edge_ports && left_ports && right_ports
}

#[test]
fn ten_port_pairs_determine_each_incident_weight() {
    let mut counts = [[0usize; 4]; 4];
    for variable in 0..2 {
        for row in 0..2 {
            for edge in 0..4 {
                for left in 0..3 {
                    for right in 0..3 {
                        for tabs in 0..16 {
                            if single_incidence(variable, row, edge, left, right, tabs) {
                                counts[2 * variable + row][edge] += 1;
                            }
                        }
                    }
                }
            }
        }
    }
    for (ends, weights) in counts.iter().enumerate() {
        for (edge, &count) in weights.iter().enumerate() {
            assert_eq!(count, usize::from(ends == edge));
        }
    }
    for unused in 0..=2 {
        let mut polynomial = [0usize; 4];
        for _assignment in 0..(1 << unused) {
            for weights in counts {
                for (t, value) in weights.iter().enumerate() {
                    polynomial[t] += *value;
                }
            }
        }
        assert_eq!(polynomial, [1 << unused; 4]);
    }
}
