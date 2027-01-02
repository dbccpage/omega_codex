type Mask = u16;
const B: [bool; 2] = [false, true];

fn unit(i: usize) -> Mask {
    1u16.checked_shl(u32::try_from(i).expect("shift conversion"))
        .expect("mask width")
}

fn has(m: Mask, i: usize) -> bool {
    m & unit(i) != 0
}

fn odd(m: Mask) -> bool {
    m.count_ones() & 1 != 0
}

trait LocalGlobalCheck {
    fn fine(&self) -> bool;
    fn global(&self) -> bool;
    fn obstruction(&self) -> bool;
}

fn check(d: &impl LocalGlobalCheck, fine: bool, global: bool) {
    assert_eq!(d.fine(), fine);
    assert_eq!(d.global(), global);
    assert_eq!(d.obstruction(), !global);
}

struct Report<'a> {
    alphabet: usize,
    keys: &'a [usize],
    out: Mask,
}

impl Report<'_> {
    fn fits(&self, decoder: Mask, i: usize) -> bool {
        assert!(self.keys[i] < self.alphabet);
        has(decoder, self.keys[i]) == has(self.out, i)
    }
}

impl LocalGlobalCheck for Report<'_> {
    fn fine(&self) -> bool {
        (0..self.keys.len()).all(|i| (0..unit(self.alphabet)).any(|d| self.fits(d, i)))
    }

    fn global(&self) -> bool {
        (0..unit(self.alphabet)).any(|d| (0..self.keys.len()).all(|i| self.fits(d, i)))
    }

    fn obstruction(&self) -> bool {
        (0..self.keys.len()).any(|i| {
            (0..self.keys.len()).any(|j| {
                self.keys[i] == self.keys[j] && has(self.out, i) != has(self.out, j)
            })
        })
    }
}

#[test]
fn checked_reports() {
    for n in 0..=2 {
        let mut good = 0usize;
        for k in 0..unit(n) {
            let keys: Vec<usize> = (0..n).map(|i| if has(k, i) { 1 } else { 0 }).collect();
            for out in 0..unit(n) {
                let d = Report { alphabet: 2, keys: &keys, out };
                let bad = n == 2 && matches!(k, 0 | 3) && matches!(out, 1 | 2);
                check(&d, true, !bad);
                if d.global() {
                    good = good.checked_add(1).expect("report count");
                }
            }
        }
        assert_eq!(good, [1, 4, 12][n]);
    }
    for k in [[0, 0, 1, 1], [0, 1, 0, 1]] {
        check(&Report { alphabet: 2, keys: &k, out: 6 }, true, false);
    }
    check(&Report { alphabet: 4, keys: &[0, 1, 2, 3], out: 6 }, true, true);
}

fn rank(width: usize, rows: &[Mask]) -> usize {
    let mut pivot = vec![0u16; width];
    let mut n = 0usize;
    for &r in rows {
        assert!(r < unit(width));
        let mut t = r;
        for i in (0..width).rev() {
            if has(t, i) {
                if pivot[i] == 0 {
                    pivot[i] = t;
                    n = n.checked_add(1).expect("rank count");
                    break;
                }
                t ^= pivot[i];
            }
        }
    }
    n
}

struct Cover<'a> {
    vars: usize,
    rows: &'a [Mask],
    rhs: Mask,
}

impl Cover<'_> {
    fn fits(&self, x: Mask, i: usize) -> bool {
        odd(x & self.rows[i]) == has(self.rhs, i)
    }
}

impl LocalGlobalCheck for Cover<'_> {
    fn fine(&self) -> bool {
        (0..self.rows.len()).all(|i| (0..unit(self.vars)).any(|x| self.fits(x, i)))
    }

    fn global(&self) -> bool {
        (0..unit(self.vars)).any(|x| (0..self.rows.len()).all(|i| self.fits(x, i)))
    }

    fn obstruction(&self) -> bool {
        (0..unit(self.rows.len())).any(|q| {
            let mut row = 0u16;
            for (i, &r) in self.rows.iter().enumerate() {
                if has(q, i) {
                    row ^= r;
                }
            }
            row == 0 && odd(q & self.rhs)
        })
    }
}

fn cover_case(vars: usize, rows: &[Mask], rhs: Mask, fine: bool, ok: bool, r: usize) {
    assert!(rhs < unit(rows.len()));
    let aug: Vec<_> = rows.iter().enumerate().map(|(i, &v)| {
        if has(rhs, i) { v | unit(vars) } else { v }
    }).collect();
    assert_eq!(rank(vars, rows), r);
    assert_eq!(
        rank(vars.checked_add(1).expect("augmented width"), &aug),
        if ok { r } else { r.checked_add(1).expect("augmented rank") }
    );
    check(&Cover { vars, rows, rhs }, fine, ok);
}

#[test]
fn checked_covers() {
    cover_case(0, &[], 0, true, true, 0);
    for rhs in 0..2 {
        cover_case(0, &[0], rhs, rhs == 0, rhs == 0, 0);
    }
    let grid = [7, 56, 448, 73, 146, 292];
    cover_case(9, &grid, 32, true, false, 5);
    cover_case(9, &grid, 0, true, true, 5);
    let four = [21, 41, 38, 26];
    cover_case(6, &four, 14, true, false, 3);
    cover_case(6, &four, 15, true, true, 3);
    for rhs in 0..8 {
        cover_case(3, &[3, 6, 5], rhs, true, matches!(rhs, 0 | 3 | 5 | 6), 2);
    }
    cover_case(3, &[3, 6], 3, true, true, 2);
}

// A mask selects a subset of the two possible parallel crossing signs.
struct Signs(Mask);

impl Signs {
    fn present(&self, flip: bool) -> bool {
        self.0 & (if flip { 2 } else { 1 }) != 0
    }

    fn natural(&self, x: bool, y: bool) -> bool {
        B.into_iter().all(|s| !self.present(s) || (x ^ s) == y)
    }

    // At either object every loop is a concatenation of two-step returns.
    fn fixed(&self, x: bool) -> bool {
        B.into_iter().all(|s| B.into_iter().all(|t| {
            !self.present(s) || !self.present(t) || ((x ^ s) ^ t) == x
        }))
    }

    fn loop_pairs(&self) -> bool {
        (0..2).all(|_| B.into_iter().any(|x| self.fixed(x)))
    }
}

impl LocalGlobalCheck for Signs {
    fn fine(&self) -> bool {
        (0..2).all(|_| (0..4).any(|q| has(q, 0) != has(q, 1)))
    }

    fn global(&self) -> bool {
        B.into_iter().any(|x| B.into_iter().any(|y| self.natural(x, y)))
    }

    fn obstruction(&self) -> bool {
        self.present(false) && self.present(true)
    }
}

#[derive(Clone, Copy)]
enum Plan {
    Separate,
    Via(bool),
}

const PLANS: [Plan; 3] = [Plan::Separate, Plan::Via(false), Plan::Via(true)];

impl Plan {
    fn valid(self, d: &Signs) -> bool {
        match self {
            Plan::Separate => d.0 == 0,
            Plan::Via(s) => d.present(s),
        }
    }

    fn transport(self, x: bool, y: bool) -> (bool, bool) {
        match self {
            Plan::Separate => (x, y),
            Plan::Via(s) => (x, x ^ s),
        }
    }
}

#[test]
fn checked_routes() {
    for m in 0..4u16 {
        let d = Signs(m);
        let ok = m != 3;
        check(&d, true, ok);
        assert_eq!(d.loop_pairs(), ok);
        let n = usize::try_from(m.count_ones()).expect("link count");
        let r = rank(2, &[3, 3][..n]);
        let b0 = 2usize.checked_sub(r).expect("place count");
        let b1 = n.checked_sub(r).expect("link count");
        assert_eq!((r, b0, b1), [(0, 2, 0), (1, 1, 0), (1, 1, 1)][n]);
        for plan in PLANS {
            if plan.valid(&d) {
                for x in B {
                    for y in B {
                        let (u, v) = plan.transport(x, y);
                        assert_eq!(d.natural(u, v), ok);
                    }
                }
            }
        }
    }
}

fn point_action(m: Mask, x: usize) -> usize {
    if has(m, x.checked_div(2).expect("block index")) { x ^ 1 } else { x }
}

#[test]
fn checked_single_loop_vs_common_fixedness() {
    let group = [0u16, 5, 6, 3];
    assert_eq!(5u16 ^ 6, 3);
    for g in group {
        for h in group {
            assert!(group.contains(&(g ^ h)));
        }
        assert!((0..6).any(|x| (0..6).any(|y| {
            x != y && point_action(g, x) == x && point_action(g, y) == y
        })));
    }
    assert!(!(0..6).any(|x| point_action(5, x) == x && point_action(6, x) == x));
}

fn neg(opens: &[Mask], p: Mask) -> Mask {
    let n = opens.iter().copied().filter(|&q| q & p == 0).fold(0, |s, q| s | q);
    assert!(opens.contains(&n));
    for &q in opens {
        assert_eq!(q & p == 0, q & n == q);
    }
    n
}

// future[i] includes i. Expected columns are in increasing upset-mask order.
fn truth(future: &[Mask], opens: &[Mask], negs: &[Mask], wlem: &[Mask], routes: &[Mask]) {
    let all: Vec<_> = (0..unit(future.len())).filter(|&p| {
        future.iter().enumerate().all(|(i, &f)| !has(p, i) || p & f == f)
    }).collect();
    assert_eq!(all.as_slice(), opens);
    assert_eq!((negs.len(), wlem.len(), routes.len()), (all.len(), all.len(), all.len()));
    for (k, &p) in opens.iter().enumerate() {
        let np = neg(opens, p);
        assert_eq!(np, negs[k]);
        assert_eq!(np | neg(opens, np), wlem[k]);
        let d: Vec<_> = (0..future.len()).map(|i| {
            Signs((if has(p, i) { 1 } else { 0 }) | (if has(np, i) { 2 } else { 0 }))
        }).collect();
        assert!(d.iter().all(Signs::loop_pairs));
        let mut glued = 0u16;
        let mut routed = 0u16;
        for (i, &f) in future.iter().enumerate() {
            let persists = |x, y| (0..d.len()).all(|v| !has(f, v) || d[v].natural(x, y));
            if B.into_iter().any(|x| B.into_iter().any(|y| persists(x, y))) {
                glued |= unit(i);
            }
            for plan in PLANS {
                if (0..d.len()).all(|v| !has(f, v) || plan.valid(&d[v])) {
                    routed |= unit(i);
                    for x in B {
                        for y in B {
                            let (u, v) = plan.transport(x, y);
                            assert!(persists(u, v));
                        }
                    }
                }
            }
        }
        assert_eq!(glued, wlem[k]);
        assert_eq!(routed, routes[k]);
    }
}

#[test]
fn checked_truth_and_gluing() {
    truth(&[], &[0], &[0], &[0], &[0]);
    truth(&[1], &[0, 1], &[1, 0], &[1, 1], &[1, 1]);
    truth(&[1, 3], &[0, 1, 3], &[3, 0, 0], &[3, 3, 3], &[3, 1, 3]);
    truth(&[1, 3, 7], &[0, 1, 3, 7], &[7, 0, 0, 0], &[7, 7, 7, 7], &[7, 1, 3, 7]);
    truth(&[1, 2], &[0, 1, 2, 3], &[3, 2, 1, 0], &[3, 3, 3, 3], &[3, 3, 3, 3]);
    truth(
        &[1, 2, 7], &[0, 1, 2, 3, 7], &[7, 2, 1, 0, 0],
        &[7, 3, 3, 7, 7], &[7, 3, 3, 3, 7],
    );
}
