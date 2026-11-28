use std::collections::BTreeSet;

type Wire = i32;

#[derive(Clone, Copy)]
enum Op {
    Xor,
    And,
    Or,
}

impl Op {
    fn eval(self, a: bool, b: bool) -> bool {
        match self {
            Self::Xor => a ^ b,
            Self::And => a && b,
            Self::Or => a || b,
        }
    }
}

struct Circuit {
    vertices: usize,
    zero: Wire,
    gates: Vec<(Op, Wire, Wire)>,
    clauses: BTreeSet<Vec<Wire>>,
}

impl Circuit {
    fn new(vertices: usize) -> Self {
        let zero = vertices as Wire + 1;
        Self {
            vertices,
            zero,
            gates: vec![],
            clauses: BTreeSet::from([vec![-zero]]),
        }
    }

    fn clause(&mut self, mut lits: Vec<Wire>) {
        lits.sort_unstable();
        lits.dedup();
        if !lits.iter().any(|w| lits.contains(&-w)) {
            self.clauses.insert(lits);
        }
    }

    fn gate(&mut self, op: Op, a: Wire, b: Wire) -> Wire {
        self.gates.push((op, a, b));
        let out = self.zero + self.gates.len() as Wire;
        for av in [false, true] {
            for bv in [false, true] {
                // If the input literals have these values, the output must equal op(av,bv).
                self.clause(vec![
                    if av { -a } else { a },
                    if bv { -b } else { b },
                    if op.eval(av, bv) { out } else { -out },
                ]);
            }
        }
        out
    }

    fn add(&mut self, left: &[Wire], right: &[Wire]) -> Vec<Wire> {
        assert_eq!(left.len(), right.len());
        let mut carry = self.zero;
        let mut sum = Vec::new();
        for (&a, &b) in left.iter().zip(right) {
            let half = self.gate(Op::Xor, a, b);
            sum.push(self.gate(Op::Xor, half, carry));
            let direct = self.gate(Op::And, a, b);
            let indirect = self.gate(Op::And, half, carry);
            carry = self.gate(Op::Or, direct, indirect);
        }
        sum.push(carry);
        sum
    }

    fn compile(vertices: usize, edges: &[(usize, usize)], threshold: usize) -> Self {
        let mut circuit = Self::new(vertices);
        if threshold > edges.len() {
            circuit.clause(vec![]);
            return circuit;
        }
        let mut layer: Vec<_> = edges
            .iter()
            .map(|&(a, b)| {
                assert!(a < vertices && b < vertices);
                vec![circuit.gate(Op::Xor, a as Wire + 1, b as Wire + 1)]
            })
            .collect();
        layer.resize(edges.len().next_power_of_two(), vec![circuit.zero]);
        while layer.len() > 1 {
            layer = layer
                .chunks_exact(2)
                .map(|pair| circuit.add(&pair[0], &pair[1]))
                .collect();
        }
        let mut at_least = -circuit.zero;
        for (i, &bit) in layer[0].iter().enumerate() {
            let op = if threshold >> i & 1 == 1 {
                Op::And
            } else {
                Op::Or
            };
            at_least = circuit.gate(op, bit, at_least);
        }
        circuit.clause(vec![at_least]);
        circuit
    }

    fn evaluate(&self, labeling: usize) -> Vec<bool> {
        let mut values = vec![false];
        values.extend((0..self.vertices).map(|v| labeling >> v & 1 == 1));
        values.push(false);
        for &(op, a, b) in &self.gates {
            values.push(op.eval(read(&values, a), read(&values, b)));
        }
        values
    }

    fn accepts(&self, values: &[bool]) -> bool {
        self.clauses
            .iter()
            .all(|c| c.iter().any(|&lit| read(values, lit)))
    }
}

fn read(values: &[bool], wire: Wire) -> bool {
    values[wire.unsigned_abs() as usize] ^ (wire < 0)
}

#[test]
fn each_gate_forces_exactly_one_extension() {
    for op in [Op::And, Op::Or, Op::Xor] {
        for (a, b) in [(1, 2), (-1, 2), (1, 1), (1, -1)] {
            let mut circuit = Circuit::new(2);
            let out = circuit.gate(op, a, b);
            for labeling in 0..4 {
                let mut values = circuit.evaluate(labeling);
                assert!(circuit.accepts(&values));
                values[out as usize] ^= true;
                assert!(!circuit.accepts(&values));
            }
        }
    }
}

#[test]
fn thresholds_match_all_four_vertex_graphs() {
    let pairs: Vec<_> = (0..4)
        .flat_map(|a| (a + 1..4).map(move |b| (a, b)))
        .collect();
    for mask in 0..(1 << pairs.len()) {
        let edges: Vec<_> = pairs
            .iter()
            .enumerate()
            .filter(|(i, _)| (mask >> i) & 1 == 1)
            .map(|(_, e)| *e)
            .collect();
        for threshold in 0..=edges.len() + 1 {
            let circuit = Circuit::compile(4, &edges, threshold);
            let padded = edges.len().next_power_of_two();
            let height = padded.ilog2() as usize;
            if threshold <= edges.len() {
                let stages = 2 * padded - height - 2;
                assert_eq!(circuit.gates.len(), edges.len() + 5 * stages + height + 1);
            }
            assert!(circuit.clauses.len() <= 4 * circuit.gates.len() + 2);
            assert!(circuit.clauses.iter().all(|c| c.len() <= 3));
            for labeling in 0..16 {
                let count = edges
                    .iter()
                    .filter(|&&(a, b)| (labeling >> a ^ labeling >> b) & 1 == 1)
                    .count();
                assert_eq!(
                    circuit.accepts(&circuit.evaluate(labeling)),
                    count >= threshold
                );
            }
        }
    }
}

#[test]
fn rule_ninety_single_cell_queries() {
    for time in 0_usize..32 {
        let mut influences = 0;
        for position in 0..=2 * time {
            let mut row = vec![false; 2 * time + 1];
            row[position] = true;
            for _ in 0..time {
                row = row.windows(3).map(|w| w[0] ^ w[2]).collect();
            }
            let active = position % 2 == 0 && (position / 2 & !time) == 0;
            assert_eq!(row, vec![active]);
            influences += usize::from(active);
        }
        assert_eq!(influences, 1 << time.count_ones());
    }
}
