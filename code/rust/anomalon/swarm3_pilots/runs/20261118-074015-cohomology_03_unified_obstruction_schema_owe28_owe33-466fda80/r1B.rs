fn pow2(i: usize) -> u16 {
    1u16.checked_shl(u32::try_from(i).expect("shift conversion"))
        .expect("mask width")
}

fn bit(mask: u16, i: usize) -> bool {
    mask & pow2(i) != 0
}

trait LocalGlobalCheck {
    fn local_fine(&self) -> bool;
    fn global(&self) -> bool;
    fn obstruction(&self) -> bool;
}

fn check<T: LocalGlobalCheck>(t: &T, fine: bool, global: bool) {
    assert_eq!(t.local_fine(), fine);
    assert_eq!(t.global(), global);
    assert_eq!(t.obstruction(), !global);
}

// One binary report, n records, readout restricted to 0 and 1.
// A decoder need only use these two outputs on attained reports.
struct Report {
    n: usize,
    words: u16,
    readout: u16,
}

impl Report {
    fn matches(&self, decoder: u16, i: usize) -> bool {
        let column = if bit(self.words, i) { 1 } else { 0 };
        bit(decoder, column) == bit(self.readout, i)
    }
}

impl LocalGlobalCheck for Report {
    fn local_fine(&self) -> bool {
        (0..self.n).all(|i| (0..4).any(|d| self.matches(d, i)))
    }
    fn global(&self) -> bool {
        (0..4).any(|d| (0..self.n).all(|i| self.matches(d, i)))
    }
    fn obstruction(&self) -> bool {
        (0..self.n).any(|i| (0..self.n).any(|j| {
            bit(self.words, i) == bit(self.words, j)
                && bit(self.readout, i) != bit(self.readout, j)
        }))
    }
}

#[test]
fn checked_reports() {
    for n in 0..=2 {
        let mut count = 0usize;
        for words in 0..pow2(n) {
            for readout in 0..pow2(n) {
                let t = Report { n, words, readout };
                let bad = n == 2 && matches!(words, 0 | 3)
                    && matches!(readout, 1 | 2);
                check(&t, true, !bad);
                if t.global() {
                    count = count.checked_add(1).expect("report count");
                }
            }
        }
        assert_eq!(count, [1, 4, 12][n]);
    }
}

fn odd(m: u16) -> bool {
    (0..16).fold(false, |a, i| a ^ bit(m, i))
}

struct Parity<'a> {
    vars: usize,
    rows: &'a [u16],
    rhs: u16,
}

impl Parity<'_> {
    fn matches(&self, x: u16, i: usize) -> bool {
        odd(x & self.rows[i]) == bit(self.rhs, i)
    }
}

impl LocalGlobalCheck for Parity<'_> {
    fn local_fine(&self) -> bool {
        (0..self.rows.len()).all(|i| {
            (0..pow2(self.vars)).any(|x| self.matches(x, i))
        })
    }
    fn global(&self) -> bool {
        (0..pow2(self.vars)).any(|x| {
            (0..self.rows.len()).all(|i| self.matches(x, i))
        })
    }
    fn obstruction(&self) -> bool {
        (0..pow2(self.rows.len())).any(|s| {
            let mut row = 0u16;
            for (i, &r) in self.rows.iter().enumerate() {
                if bit(s, i) {
                    row ^= r;
                }
            }
            row == 0 && odd(s & self.rhs)
        })
    }
}

fn binary_rank(vars: usize, rows: &[u16]) -> usize {
    assert!(vars <= 16);
    let mut pivots = [0u16; 16];
    let mut rank = 0usize;
    for &r in rows {
        let mut v = r;
        for i in (0..vars).rev() {
            if bit(v, i) {
                if pivots[i] == 0 {
                    pivots[i] = v;
                    rank = rank.checked_add(1).expect("rank");
                    break;
                }
                v ^= pivots[i];
            }
        }
    }
    rank
}

#[test]
fn checked_parity() {
    check(&Parity { vars: 0, rows: &[], rhs: 0 }, true, true);
    for row in 0u16..=1 {
        for rhs in 0u16..=1 {
            let ok = row != 0 || rhs == 0;
            check(&Parity { vars: 1, rows: &[row], rhs }, ok, ok);
        }
    }
    let triangle = [3, 6, 5];
    assert_eq!(binary_rank(3, &triangle), 2);
    for rhs in 0..8 {
        check(&Parity { vars: 3, rows: &triangle, rhs },
              true, matches!(rhs, 0 | 3 | 5 | 6));
    }
}

// Two objects; each parallel link carries identity or flip.
// The first link, when present, supplies the route to the second object.
struct Routed<'a>(&'a [bool]);

impl Routed<'_> {
    fn natural(&self, x: bool, y: bool) -> bool {
        self.0.iter().all(|&s| (x ^ s) == y)
    }
    fn via_route(&self, x: bool) -> bool {
        let y = self.0.first().map_or(false, |&s| x ^ s);
        self.natural(x, y)
    }
}

impl LocalGlobalCheck for Routed<'_> {
    fn local_fine(&self) -> bool {
        true // Each object admits the orientation (false, true).
    }
    fn global(&self) -> bool {
        [false, true].iter().any(|&x| {
            [false, true].iter().any(|&y| self.natural(x, y))
        })
    }
    fn obstruction(&self) -> bool {
        self.0.iter().any(|s| self.0.iter().any(|t| s != t))
    }
}

#[test]
fn checked_routed() {
    for n in 0..=2 {
        let rank = binary_rank(2, &[3, 3][..n]);
        let b0 = 2usize.checked_sub(rank).expect("object count");
        let b1 = n.checked_sub(rank).expect("link count");
        assert_eq!((rank, b0, b1), [(0, 2, 0), (1, 1, 0), (1, 1, 1)][n]);
        for mask in 0..pow2(n) {
            let signs = [bit(mask, 0), bit(mask, 1)];
            let t = Routed(&signs[..n]);
            let ok = n != 2 || matches!(mask, 0 | 3);
            check(&t, true, ok);
            for root in [false, true] {
                assert_eq!(t.via_route(root), ok);
            }
        }
    }
}

// Lattice elements are sets, encoded by masks. Implication is the
// largest open having intersection with a contained in b.
fn imp(opens: &[u16], a: u16, b: u16) -> u16 {
    let mut out = 0u16;
    for &u in opens {
        if u & a & !b == 0 {
            out |= u;
        }
    }
    assert!(opens.contains(&out));
    assert_eq!(out & a & !b, 0);
    out
}

fn truth_table(opens: &[u16], negs: &[u16], wlem: &[u16]) {
    let top = *opens.last().expect("nonempty lattice");
    assert_eq!(negs.len(), opens.len());
    assert_eq!(wlem.len(), opens.len());
    for (i, &p) in opens.iter().enumerate() {
        let np = imp(opens, p, 0);
        let nnp = imp(opens, np, 0);
        assert_eq!(np, negs[i]);
        assert_eq!(np | nnp, wlem[i]);
        let mut glued = 0u16;
        for same in [false, true] {
            let eq = if same { top } else { 0 };
            let ne = if same { 0 } else { top };
            glued |= imp(opens, p, eq) & imp(opens, np, ne);
        }
        assert_eq!(glued, wlem[i]);
    }
}

#[test]
fn checked_truth_tables() {
    truth_table(&[0], &[0], &[0]);
    truth_table(&[0, 1], &[1, 0], &[1, 1]);
    truth_table(&[0, 1, 3], &[3, 0, 0], &[3, 3, 3]);
    truth_table(&[0, 1, 3, 7], &[7, 0, 0, 0], &[7, 7, 7, 7]);
    truth_table(&[0, 1, 2, 3], &[3, 2, 1, 0], &[3, 3, 3, 3]);
    // Tips have masks 1 and 2; the upset containing the root is 7.
    truth_table(&[0, 1, 2, 3, 7], &[7, 2, 1, 0, 0], &[7, 3, 3, 7, 7]);
}
