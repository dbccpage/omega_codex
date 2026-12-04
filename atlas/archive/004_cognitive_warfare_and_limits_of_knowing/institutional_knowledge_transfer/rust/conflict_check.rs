//! Direct decoder search over small relations. No graph coloring is used in the decoder oracle.
use std::collections::BTreeSet;

type Row = (usize, usize, usize); // outgoing observation, receiver prior, correct profile

fn feasible(rows: &[Row], colors: usize) -> bool {
    let senders = rows.iter().map(|row| row.0 + 1).max().unwrap_or(0);
    let priors = rows.iter().map(|row| row.1 + 1).max().unwrap_or(0);
    (0..colors.pow(senders as u32)).any(|encoding| {
        let message = |sender| (encoding / colors.pow(sender)) % colors;
        let mut lookup = vec![None; priors * colors];
        for &(sender, prior, answer) in rows {
            let slot = &mut lookup[prior * colors + message(sender as u32)];
            if slot.is_some() && *slot != Some(answer) {
                return false;
            }
            *slot = Some(answer);
        }
        true
    })
}

fn proper(rows: &[Row], colors: usize) -> bool {
    let n = rows.iter().map(|row| row.0 + 1).max().unwrap_or(0);
    let mut conflicts = BTreeSet::new();
    for &(a, r, p) in rows {
        for &(b, t, q) in rows {
            if r == t && p != q {
                conflicts.insert((a, b));
            }
        }
    }
    fn assign(i: usize, n: usize, k: usize, edges: &BTreeSet<(usize,usize)>, labels: &mut Vec<usize>) -> bool {
        if i == n { return true; }
        for color in 0..k {
            if edges.contains(&(i,i)) || (0..i).any(|j| edges.contains(&(i,j)) && labels[j] == color) {
                continue;
            }
            labels.push(color);
            if assign(i+1, n, k, edges, labels) { return true; }
            labels.pop();
        }
        false
    }
    assign(0, n, colors, &conflicts, &mut Vec::new())
}

fn main() {
    let universe: Vec<Row> = (0..2).flat_map(|s| (0..2).flat_map(move |r| (0..2).map(move |a| (s,r,a)))).collect();
    let mut probes = 0;
    for mask in 0..(1 << universe.len()) {
        let rows: Vec<_> = universe.iter().enumerate().filter(|(i,_)| mask & (1 << i) != 0).map(|(_,row)| *row).collect();
        for k in 1..=3 {
            assert_eq!(feasible(&rows,k), proper(&rows,k), "mask {mask} alphabet {k}");
            probes += 1;
        }
    }
    let triangle = [(0,0,0), (1,0,1), (1,1,0), (2,1,1), (2,2,0), (0,2,1)];
    assert!(!feasible(&triangle,2) && feasible(&triangle,3));
    let unrestricted: Vec<Row> = triangle.iter().enumerate().map(|(i,&(_,r,a))| (i,r,a)).collect();
    assert!(feasible(&unrestricted,2));
    let truth = |k| (0u8..8).all(|a| (0u8..8).any(|z| k & (1 << z) != 0 && (a^z).count_ones() <= 1));
    let minimum = (0..256u32).filter(|&k| truth(k)).map(u32::count_ones).min();
    assert_eq!(minimum,Some(2));
    println!("{{\"relations\":256,\"decoder_coloring_comparisons\":{probes},\"triangle_alphabet\":3,\"full_view_alphabet\":2,\"radius_one_binary_triple_centres\":2}}");
}
