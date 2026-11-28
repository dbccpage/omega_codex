#[derive(Clone, Copy, PartialEq, Debug)]
struct Gate {
    table: u8,
    left: usize,
    right: usize,
}

impl Gate {
    fn output(self, a: bool, b: bool) -> bool {
        let index = 2 * a as usize + b as usize;
        self.table & (1 << index) != 0
    }

    fn normalize(self, count: usize) -> Gate {
        let mut table = 0;
        for bit in 0..4 {
            let a = self.left < count && bit & 2 != 0;
            let b = self.right < count && bit & 1 != 0;
            table |= (self.output(a, b) as u8) << bit;
        }
        Gate { table, left: if self.left < count { self.left } else { 0 },
                      right: if self.right < count { self.right } else { 0 } }
    }
}

fn wires(input: &[bool], gates: &[Gate]) -> Vec<bool> {
    let mut w = input.to_vec();
    for g in gates {
        let a = w.get(g.left).copied().unwrap_or(false);
        let b = w.get(g.right).copied().unwrap_or(false);
        w.push(g.output(a, b));
    }
    w
}

fn live(inputs: usize, gates: &[Gate]) -> bool {
    gates.iter().enumerate().all(|(i, g)| g.left < inputs+i && g.right < inputs+i)
}

fn digits(value: usize, width: usize) -> Vec<bool> {
    (0..width).map(|i| value >> i & 1 == 1).collect()
}

fn value(bits: &[bool]) -> usize {
    bits.iter().enumerate().map(|(i,b)| (*b as usize) << i).sum()
}

fn encode(width: usize, gates: &[Gate]) -> Vec<bool> {
    let mut word = vec![true; width];
    word.push(false);
    for g in gates {
        word.extend(digits(g.table.into(), 4));
        word.extend(digits(g.left, width));
        word.extend(digits(g.right, width));
    }
    word
}

fn decode(word: &[bool]) -> Vec<Gate> {
    let width = word.iter().take_while(|b| **b).count();
    let data = word.get(width+1..).unwrap_or_default();
    data.chunks_exact(4+2*width).map(|b| Gate {
        table: value(&b[..4]) as u8,
        left: value(&b[4..4+width]),
        right: value(&b[4+width..]),
    }).collect()
}

#[test]
fn all_single_gate_normalizations() {
    for n in 0..=4 {
        for mask in 0..1<<n {
            let x = digits(mask, n);
            for table in 0..16 {
                for left in 0..=n+1 {
                    for right in 0..=n+1 {
                        let g = Gate {table, left, right};
                        let norm = g.normalize(n);
                        assert_eq!(wires(&x, &[norm]), wires(&x, &[g]));
                        assert_eq!(live(n, &[norm]), n > 0);
                    }
                }
            }
        }
    }
}

#[test]
fn empty_length_exception() {
    let always = Gate {table: 15, left: 0, right: 0};
    assert_eq!(wires(&[], &[always]), [true]);
    assert!(!live(0, &[always]));
    assert_eq!(wires(&[], &[]).last().copied().unwrap_or(false), false);
    for n in 1..=8 {
        assert!(live(n, &[always]));
        for x in 0..1<<n {
            assert_eq!(wires(&digits(x,n), &[always]).last(), Some(&true));
        }
    }
}

#[test]
fn witness_width_and_suffix() {
    let gates = [Gate {table: 8, left: 0, right: 1}, Gate {table: 6, left: 0, right: 2}];
    assert!(live(2, &gates));
    for (width, length) in [(2,19),(4,29)] {
        let code = encode(width, &gates);
        assert_eq!(code.len(), length);
        assert_eq!(decode(&code), gates);
        for extra in 0..4+2*width {
            let mut padded = code.clone();
            padded.extend(vec![true; extra]);
            assert_eq!(decode(&padded), gates);
        }
    }
    let alias = decode(&encode(1, &gates));
    assert_eq!(alias[1].right, 0);
    assert_ne!(wires(&[true,false], &gates), wires(&[true,false], &alias));
}
