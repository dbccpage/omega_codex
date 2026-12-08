fn bit(i: usize) -> usize {
    1usize
        .checked_shl(u32::try_from(i).expect("shift does not fit u32"))
        .expect("shift does not fit usize")
}

fn has(m: usize, i: usize) -> bool {
    m & bit(i) != 0
}

trait LocalGlobalCheck {
    fn local(&self) -> bool;
    fn global(&self) -> bool;
    fn obstruction(&self) -> bool;
}

fn check(x: &impl LocalGlobalCheck, local: bool, global: bool, obstruction: bool) {
    assert_eq!(x.local(), local);
    assert_eq!(x.global(), global);
    assert_eq!(x.obstruction(), obstruction);
    assert_eq!(global, !obstruction);
}

struct Reports<'a> {
    key_count: usize,
    key: &'a [usize],
    readout: &'a [bool],
}

impl LocalGlobalCheck for Reports<'_> {
    fn local(&self) -> bool {
        assert_eq!(self.key.len(), self.readout.len());
        assert!(self.key.iter().all(|&k| k < self.key_count));
        true
    }
    fn global(&self) -> bool {
        (0..bit(self.key_count)).any(|decoder| {
            (0..self.key.len()).all(|i| has(decoder, self.key[i]) == self.readout[i])
        })
    }
    fn obstruction(&self) -> bool {
        (0..self.key.len()).any(|i| {
            (0..self.key.len()).any(|j| {
                self.key[i] == self.key[j] && self.readout[i] != self.readout[j]
            })
        })
    }
}

#[test]
fn checked_reports() {
    for keys in 0..bit(2) {
        for values in 0..bit(2) {
            let k = [usize::from(has(keys, 0)), usize::from(has(keys, 1))];
            let v = [has(values, 0), has(values, 1)];
            let bad = k[0] == k[1] && v[0] != v[1];
            check(&Reports { key_count: 2, key: &k, readout: &v }, true, !bad, bad);
        }
    }
    let v = [false, true, true, false];
    for k in [[0, 0, 1, 1], [0, 1, 0, 1]] {
        check(&Reports { key_count: 2, key: &k, readout: &v }, true, false, true);
    }
    check(
        &Reports { key_count: 4, key: &[0, 1, 2, 3], readout: &v },
        true, true, false,
    );
}

fn rank(rows: impl IntoIterator<Item = usize>, width: usize) -> usize {
    let mut pivots = vec![0usize; width];
    let mut r = 0usize;
    for mut row in rows {
        assert!(row < bit(width));
        for i in (0..width).rev() {
            if has(row, i) {
                if pivots[i] == 0 {
                    pivots[i] = row;
                    r = r.checked_add(1).expect("rank overflow");
                    break;
                }
                row ^= pivots[i];
            }
        }
    }
    r
}

struct Parity<'a> {
    vars: usize,
    rows: &'a [(usize, bool)],
}

impl LocalGlobalCheck for Parity<'_> {
    fn local(&self) -> bool {
        self.rows.iter().all(|&(m, b)| m != 0 || !b)
    }
    fn global(&self) -> bool {
        (0..bit(self.vars)).any(|s| {
            self.rows.iter().all(|&(m, b)| ((m & s).count_ones() & 1 != 0) == b)
        })
    }
    fn obstruction(&self) -> bool {
        (0..bit(self.rows.len())).any(|q| {
            let mut sum = (0usize, false);
            for (i, &(m, b)) in self.rows.iter().enumerate() {
                if has(q, i) {
                    sum = (sum.0 ^ m, sum.1 ^ b);
                }
            }
            sum == (0, true)
        })
    }
}

#[test]
fn checked_parity() {
    for a in 0..bit(1) {
        for b in 0..bit(1) {
            for rhs in 0..bit(2) {
                let u = has(rhs, 0);
                let v = has(rhs, 1);
                let rows = [(a, u), (b, v)];
                let local = (a != 0 || !u) && (b != 0 || !v);
                let global = local && (a != b || u == v);
                check(&Parity { vars: 1, rows: &rows }, local, global, !global);
            }
        }
    }

    let fixtures: [(usize, &[usize], usize, usize); 3] = [
        (9, &[7, 56, 448, 73, 146, 292], 5, 6),
        (6, &[21, 41, 38, 26], 3, 4),
        (3, &[3, 6, 5], 2, 3),
    ];
    for (n, masks, r, r_aug) in fixtures {
        let good: Vec<_> = masks.iter().map(|&m| (m, false)).collect();
        let mut bad = good.clone();
        bad.last_mut().expect("nonempty cover").1 = true;
        assert_eq!(rank(masks.iter().copied(), n), r);
        assert_eq!(
            rank(
                bad.iter().map(|&(m, b)| if b { m | bit(n) } else { m }),
                n.checked_add(1).expect("augmented width overflow")
            ),
            r_aug
        );
        check(&Parity { vars: n, rows: &good }, true, true, false);
        check(&Parity { vars: n, rows: &bad }, true, false, true);
    }
    check(&Parity { vars: 3, rows: &[(3, true), (6, true)] }, true, true, false);
}

struct Routed<'a> {
    n: usize,
    links: &'a [(usize, usize, bool)],
}

impl Routed<'_> {
    fn agrees(&self, s: usize) -> bool {
        self.links.iter().all(|&(u, v, flip)| (has(s, u) ^ has(s, v)) == flip)
    }

    fn reachable(&self, root: usize) -> Vec<[bool; 2]> {
        let mut r = vec![[false; 2]; self.n];
        r[root][0] = true;
        let bound = self.n.checked_mul(2).expect("lift size overflow");
        for _ in 0..=bound {
            let mut next = r.clone();
            for &(u, v, flip) in self.links {
                for i in 0usize..2 {
                    let j = i ^ usize::from(flip);
                    next[v][j] |= r[u][i];
                    next[u][j] |= r[v][i];
                }
            }
            if next == r {
                return r;
            }
            r = next;
        }
        panic!("lift closure did not stabilize");
    }

    fn glue_routes(&self) -> Option<usize> {
        let mut seen = vec![false; self.n];
        let mut s = 0usize;
        for root in 0..self.n {
            if !seen[root] {
                let r = self.reachable(root);
                for (v, [even, odd]) in r.into_iter().enumerate() {
                    if even && odd {
                        return None;
                    }
                    if even || odd {
                        seen[v] = true;
                        if odd {
                            s |= bit(v);
                        }
                    }
                }
            }
        }
        assert!(self.agrees(s));
        Some(s)
    }

    fn betti(&self) -> (usize, usize) {
        let r = rank(self.links.iter().map(|&(u, v, _)| bit(u) ^ bit(v)), self.n);
        (
            self.n.checked_sub(r).expect("rank exceeds vertices"),
            self.links.len().checked_sub(r).expect("rank exceeds links"),
        )
    }
}

impl LocalGlobalCheck for Routed<'_> {
    fn local(&self) -> bool {
        self.links.iter().all(|&(u, v, _)| u < self.n && v < self.n)
    }
    fn global(&self) -> bool {
        (0..bit(self.n)).any(|s| self.agrees(s))
    }
    fn obstruction(&self) -> bool {
        (0..self.n).any(|a| self.reachable(a)[a][1])
    }
}

fn check_routed(d: &Routed<'_>, global: bool, betti: (usize, usize)) {
    check(d, true, global, !global);
    assert_eq!(d.glue_routes().is_some(), global);
    assert_eq!(d.betti(), betti);
}

#[test]
fn checked_routed() {
    for mask in 0..bit(2) {
        let mut links = Vec::new();
        if has(mask, 0) {
            links.push((0, 0, false));
        }
        if has(mask, 1) {
            links.push((0, 0, true));
        }
        check_routed(&Routed { n: 1, links: &links }, !has(mask, 1), (1, links.len()));
    }
    check_routed(&Routed { n: 2, links: &[(0, 1, false)] }, true, (1, 0));
    check_routed(&Routed { n: 2, links: &[(0, 1, true)] }, true, (1, 0));
    check_routed(
        &Routed { n: 2, links: &[(0, 1, false), (0, 1, true)] },
        false, (1, 1),
    );
    for last in [false, true] {
        let links = [(0, 1, false), (1, 2, false), (2, 3, false), (3, 0, last)];
        check_routed(&Routed { n: 4, links: &links }, !last, (1, 1));
    }
}

fn neg(elements: &[usize], p: usize) -> usize {
    let n = elements.iter().copied().filter(|&q| p & q == 0).fold(0, |a, q| a | q);
    assert!(elements.contains(&n));
    for &q in elements {
        assert_eq!(p & q == 0, q & n == q);
    }
    n
}

fn check_truth(elements: &[usize], future: &[usize], expected: &[usize]) {
    let top = bit(future.len()).checked_sub(1).expect("top mask underflow");
    assert_eq!(elements.len(), expected.len());
    assert!(elements.contains(&0) && elements.contains(&top));
    for &p in elements {
        assert_eq!(p & top, p);
        for &q in elements {
            assert!(elements.contains(&(p & q)));
            assert!(elements.contains(&(p | q)));
        }
        for (i, &f) in future.iter().enumerate() {
            assert!(!has(p, i) || p & f == f);
        }
    }
    for (&p, &want) in elements.iter().zip(expected.iter()) {
        let np = neg(elements, p);
        let nn = neg(elements, np);
        assert_eq!(np | nn, want);
        let mut gluing = 0usize;
        for (i, &f) in future.iter().enumerate() {
            let mut present = Vec::new();
            if has(p, i) {
                present.push((0, 1, false));
            }
            if has(np, i) {
                present.push((0, 1, true));
            }
            let b1 = if present.is_empty() { 2 } else { 1 };
            check_routed(&Routed { n: 2, links: &present }, true, (b1, 0));
            let section = (0..bit(2)).any(|s| {
                let same = has(s, 0) == has(s, 1);
                (f & p == 0 || same) && (f & np == 0 || !same)
            });
            if section {
                gluing |= bit(i);
            }
        }
        assert_eq!(gluing, want);
    }
}

#[test]
fn checked_heyting_sizes_and_sign_gluing() {
    check_truth(&[0, 2, 3], &[3, 2], &[3, 3, 3]);
    check_truth(&[0, 4, 6, 7], &[7, 6, 4], &[7, 7, 7, 7]);
    check_truth(&[0, 1, 2, 3], &[1, 2], &[3, 3, 3, 3]);
    check_truth(&[0, 2, 4, 6, 7], &[7, 2, 4], &[7, 6, 6, 7, 7]);
}
