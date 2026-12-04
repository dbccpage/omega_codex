// Independent count of six-cliques in the upper triangle of a packed graph.
// Input rows use little-endian bit order, with padding to the next byte.
use std::io::{self, Read};

fn main() {
    let n: usize = std::env::args()
        .nth(1)
        .expect("vertex count")
        .parse()
        .unwrap();
    assert!((1..=6000).contains(&n));
    let stride = n.div_ceil(8);
    let mut raw = Vec::new();
    io::stdin().read_to_end(&mut raw).unwrap();
    assert_eq!(raw.len(), n * stride);
    let edge = |u: usize, v: usize| raw[u * stride + v / 8] & (1 << (v % 8)) != 0;
    let mut forward = vec![Vec::new(); n];
    for (i, next) in forward.iter_mut().enumerate() {
        assert!(!edge(i, i));
        for j in i + 1..n {
            assert_eq!(edge(i, j), edge(j, i));
            if edge(i, j) {
                next.push(j);
            }
        }
    }
    let mut cliques = 0u128;
    let mut common = Vec::new();
    for i in 0..n {
        for &j in &forward[i] {
            for &k in &forward[j] {
                if !edge(i, k) {
                    continue;
                }
                // i<j<k are the smallest three vertices of a prospective six-clique.
                common.clear();
                common.extend(
                    forward[k]
                        .iter()
                        .copied()
                        .filter(|&v| edge(i, v) && edge(j, v)),
                );
                for (a, &u) in common.iter().enumerate() {
                    for (b, &v) in common.iter().enumerate().skip(a + 1) {
                        if edge(u, v) {
                            cliques += common[b + 1..]
                                .iter()
                                .filter(|&&w| edge(u, w) && edge(v, w))
                                .count() as u128;
                        }
                    }
                }
            }
        }
    }
    println!("{cliques}");
}
