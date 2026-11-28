#[derive(Clone, Copy, Debug)]
enum Operand {
    Leaf(u8),
    Wire(usize),
}

#[derive(Clone, Copy, Debug)]
enum Op { Add, Mul }

#[derive(Clone, Copy, Debug)]
struct Gate(Op, Operand, Operand);

#[derive(Clone, Copy, Debug)]
enum Row { Leaf(u8), Binary(Op, usize, usize) }

// Compare ordered expressions so equality holds for every interpretation of the leaves.
#[derive(Clone, Debug, Eq, PartialEq)]
enum Expr {
    Atom(u8),
    Sum(Box<Expr>, Box<Expr>),
    Product(Box<Expr>, Box<Expr>),
}

fn combine(op: Op, left: Expr, right: Expr) -> Expr {
    match op {
        Op::Add => Expr::Sum(Box::new(left), Box::new(right)),
        Op::Mul => Expr::Product(Box::new(left), Box::new(right)),
    }
}

fn eval_gates(gates: &[Gate], out: Operand) -> Option<Expr> {
    fn value(src: Operand, previous: &[Expr]) -> Option<Expr> {
        match src {
            Operand::Leaf(k) => Some(Expr::Atom(k)),
            Operand::Wire(i) => previous.get(i).cloned(),
        }
    }
    let mut previous = Vec::new();
    for &Gate(op, a, b) in gates {
        previous.push(combine(op, value(a, &previous)?, value(b, &previous)?));
    }
    value(out, &previous)
}

fn eval_rows(rows: &[Row], out: usize) -> Option<Expr> {
    let mut values: Vec<Expr> = Vec::new();
    for row in rows {
        let result = match *row {
            Row::Leaf(i) => Expr::Atom(i),
            Row::Binary(op, a, b) => combine(op, values.get(a)?.clone(), values.get(b)?.clone()),
        };
        values.push(result);
    }
    values.get(out).cloned()
}

fn charge_inputs(gates: &[Gate], out: Operand) -> Option<(Vec<Row>, usize)> {
    fn materialize(arg: Operand, indices: &[usize], rows: &mut Vec<Row>) -> Option<usize> {
        match arg {
            Operand::Wire(i) => indices.get(i).copied(),
            Operand::Leaf(k) => {
                let i = rows.len();
                rows.push(Row::Leaf(k));
                Some(i)
            }
        }
    }
    let mut rows = Vec::new();
    let mut indices = Vec::new();
    for &Gate(op, a, b) in gates {
        let left = materialize(a, &indices, &mut rows)?;
        let right = materialize(b, &indices, &mut rows)?;
        indices.push(rows.len());
        rows.push(Row::Binary(op, left, right));
    }
    match out {
        Operand::Leaf(k) => Some((vec![Row::Leaf(k)], 0)),
        Operand::Wire(i) => Some((rows, *indices.get(i)?)),
    }
}

fn uncharge_inputs(rows: &[Row], out: usize) -> Option<(Vec<Gate>, Operand)> {
    let mut wires = Vec::new();
    let mut gates = Vec::new();
    for &row in rows {
        let src = match row {
            Row::Leaf(k) => Operand::Leaf(k),
            Row::Binary(op, i, j) => {
                let wire = Operand::Wire(gates.len());
                gates.push(Gate(op, *wires.get(i)?, *wires.get(j)?));
                wire
            }
        };
        wires.push(src);
    }
    Some((gates, *wires.get(out)?))
}

#[test]
fn all_programs_through_three_operations() {
    fn visit(gates: &mut Vec<Gate>, counts: &mut [usize; 4]) {
        let n = gates.len();
        counts[n] += 1;
        let choices: Vec<_> = [Operand::Leaf(0), Operand::Leaf(1)].iter().copied()
            .chain((0..n).map(Operand::Wire)).collect();
        for &out in &choices {
            let expected = eval_gates(gates, out).unwrap();
            let (rows, position) = charge_inputs(gates, out).unwrap();
            assert!(rows.len() <= 1.max(3 * n));
            assert_eq!(eval_rows(&rows, position).unwrap(), expected);
            let (back, out2) = uncharge_inputs(&rows, position).unwrap();
            assert!(back.len() <= rows.len());
            assert_eq!(eval_gates(&back, out2).unwrap(), expected);
        }
        if n == 3 { return; }
        for op in [Op::Add, Op::Mul] {
            for &a in &choices {
                for &b in &choices {
                    gates.push(Gate(op, a, b));
                    visit(gates, counts);
                    gates.pop();
                }
            }
        }
    }
    let mut counts = [0; 4];
    visit(&mut vec![], &mut counts);
    assert_eq!(counts, [1, 8, 144, 4608]);
}

#[test]
fn empty_direct_and_unavailable_outputs() {
    let leaf = Operand::Leaf(0);
    assert_eq!(charge_inputs(&[], leaf).unwrap().0.len(), 1);
    assert!(charge_inputs(&[], Operand::Wire(0)).is_none());
    assert!(charge_inputs(&[Gate(Op::Add, leaf, Operand::Wire(0))], leaf).is_none());
    assert!(uncharge_inputs(&[Row::Binary(Op::Add, 1, 1), Row::Leaf(0)], 1).is_none());
    assert!(uncharge_inputs(&[], 0).is_none());
    let (rows, _) = charge_inputs(&[Gate(Op::Add, leaf, Operand::Leaf(1))], Operand::Wire(0)).unwrap();
    assert_eq!(rows.len(), 3);
    let mut padded = vec![Row::Leaf(0); 20];
    padded.extend([Row::Leaf(1), Row::Binary(Op::Add, 0, 20)]);
    let (ops, output) = uncharge_inputs(&padded, 21).unwrap();
    let (compact, compact_out) = charge_inputs(&ops, output).unwrap();
    assert_eq!((padded.len(), ops.len(), compact.len()), (22, 1, 3));
    assert_eq!(eval_rows(&compact, compact_out), eval_rows(&padded, 21));
}

#[test]
fn four_input_nand_descriptions_and_truth_tables() {
    use std::collections::BTreeSet;
    fn enumerate(wires: &mut Vec<u16>, remaining: usize, seen: &mut BTreeSet<u16>) -> usize {
        if remaining == 0 {
            seen.extend(wires.iter().copied());
            return wires.len();
        }
        let mut descriptions = 0;
        for a in 0..wires.len() {
            for b in 0..wires.len() {
                wires.push(!(wires[a] & wires[b]));
                descriptions += enumerate(wires, remaining - 1, seen);
                wires.pop();
            }
        }
        descriptions
    }
    let mut inputs = vec![0xff00, 0xf0f0, 0xcccc, 0xaaaa];
    for (depth, (descriptions, functions)) in
        [(4, 4), (80, 14), (2400, 45), (100800, 143)].into_iter().enumerate()
    {
        let mut tables = BTreeSet::new();
        assert_eq!(enumerate(&mut inputs, depth, &mut tables), descriptions);
        assert_eq!(tables.len(), functions);
        assert!(!tables.contains(&0x6996)); // parity of the four inputs
    }
}
