type Line = fn(usize, usize, usize) -> usize;

fn field_line(slope: usize, x: usize, y: usize) -> usize {
    // Polynomial bits in F₂[t]. Reduce t² to t+1.
    let product = (if slope & 1 != 0 { x } else { 0 })
        ^ (if slope & 2 != 0 { x << 1 } else { 0 });
    let reduced = if product & 4 != 0 { product ^ 0b111 } else { product };
    reduced ^ y
}

fn ring_line(slope: usize, x: usize, y: usize) -> usize {
    (slope * x + 4 - y) % 4
}

#[test]
fn slope_pairs_count_common_incidents() {
    for a in 0..4 {
        for x in 0..4 {
            for y in 0..4 {
                for line in [field_line as Line, ring_line] {
                    assert_eq!(line(x, a, line(a, x, y)), y);
                }
            }
        }
        for b in 0..4 {
            let mut field = [[0; 4]; 4];
            let mut ring = [[0; 4]; 4];
            for x in 0..4 {
                for y in 0..4 {
                    field[field_line(a, x, y)][field_line(b, x, y)] += 1;
                    ring[ring_line(a, x, y)][ring_line(b, x, y)] += 1;
                }
            }
            for u in 0..4 {
                for v in 0..4 {
                    let expected = if a == b { 4 * usize::from(u == v) } else { 1 };
                    assert_eq!(field[u][v], expected);
                    let ring_expected = if a != b && a % 2 == b % 2 {
                        2 * usize::from(u % 2 == v % 2)
                    } else {
                        expected
                    };
                    assert_eq!(ring[u][v], ring_expected);
                }
            }
        }
    }
}

#[test]
fn energy_depends_on_the_supplied_arithmetic() {
    let f = |a: usize, u: usize| -> i32 {
        if a % 2 == 1 { 0 } else if u % 2 == 0 { 1 } else { -1 }
    };
    let samples: Vec<_> = (0..4).flat_map(|a| (0..4).map(move |u| f(a, u))).collect();
    assert_eq!(samples.iter().sum::<i32>(), 0);
    assert_eq!(samples.iter().map(|v| v * v).sum::<i32>(), 8);
    for (line, expected) in [(field_line as Line, 32), (ring_line as Line, 64)] {
        let mut energy = 0;
        for x in 0..4 {
            for y in 0..4 {
                let image = (0..4).map(|a| f(a, line(a, x, y))).sum::<i32>();
                energy += image * image;
            }
        }
        assert_eq!(energy, expected);
    }
}
