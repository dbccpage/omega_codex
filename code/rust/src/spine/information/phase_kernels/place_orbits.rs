//! Canonical representatives of mass-preserving, self-composing kernels on prime fields.
//! The equivalence uses one permutation of the sites, diagonal conjugation and a global phase.

use super::place_cost_p5::{self_composes, Table};

fn prime(p: usize) -> bool {
    p >= 2 && (2..).take_while(|&d| d <= p / d).all(|d| p % d != 0)
}

// Lexicographic successor without storing a factorial-size list.
fn next_permutation(items: &mut [usize]) -> bool {
    let Some(pivot) = items.windows(2).rposition(|w| w[0] < w[1]) else {
        return false;
    };
    let next = items.iter().rposition(|&v| v > items[pivot]).unwrap();
    items.swap(pivot, next);
    items[pivot + 1..].reverse();
    true
}

fn normalize(table: &Table, order: &[usize]) -> Table {
    let p = order.len();
    let base = order[0];
    order
        .iter()
        .map(|&x| {
            order
                .iter()
                .map(|&y| {
                    (table[x][y] + 2 * p - table[x][base] + table[y][base] - table[base][base]) % p
                })
                .collect()
        })
        .collect()
}

/// Lexicographically least first-column-zero normalized table over all simultaneous site permutations.
/// Invalid shapes, composite orders, and out-of-range exponents return None.
pub fn representative(table: &Table) -> Option<Table> {
    let p = table.len();
    if !prime(p)
        || table
            .iter()
            .any(|r| r.len() != p || r.iter().any(|&v| v >= p))
    {
        return None;
    }
    let mut order: Vec<_> = (0..p).collect();
    let mut best = normalize(table, &order);
    while next_permutation(&mut order) {
        best = best.min(normalize(table, &order));
    }
    Some(best)
}

fn visit_profiles(base: &Table, visit: &mut impl FnMut(&Table)) {
    let p = base.len();
    let mut profile = vec![0; p];
    loop {
        let table: Table = base
            .iter()
            .map(|row| row.iter().zip(&profile).map(|(a, b)| (a + b) % p).collect())
            .collect();
        if self_composes(&table, p) && representative(&table).as_ref() == Some(&table) {
            visit(&table);
        }
        let Some(i) = (1..p).rev().find(|&i| profile[i] + 1 < p) else {
            break;
        };
        profile[i] += 1;
        profile[i + 1..].fill(0);
    }
}

fn visit_rows(base: &mut Table, visit: &mut impl FnMut(&Table)) {
    let p = base[0].len();
    if base.len() == p {
        visit_profiles(base, visit);
        return;
    }
    let mut row: Vec<_> = (0..p).collect();
    loop {
        if base.iter().all(|other| {
            let mut seen = vec![false; p];
            row.iter()
                .zip(other)
                .all(|(&a, &b)| !std::mem::replace(&mut seen[(a + p - b) % p], true))
        }) {
            base.push(row.clone());
            visit_rows(base, visit);
            base.pop();
        }
        if !next_permutation(&mut row[1..]) {
            break;
        }
    }
}

/// Streams exactly one representative per admissible orbit. Runtime grows factorially
/// with p, but the enumeration only retains the current row prefix and profile.
pub fn visit_representatives(p: usize, mut visit: impl FnMut(&Table)) -> Result<(), &'static str> {
    if !prime(p) {
        return Err("the site count must be prime");
    }
    visit_rows(&mut vec![vec![0; p]], &mut visit);
    Ok(())
}
