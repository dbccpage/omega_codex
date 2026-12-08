// rustc --edition 2021 --test stage8.rs
type Probe = (usize, usize, bool);

fn inc(x: usize) -> usize {
    x.checked_add(1).expect("increment overflow")
}
fn pow(b: usize, e: usize) -> usize {
    b.checked_pow(u32::try_from(e).expect("exponent out of range"))
        .expect("power overflow")
}
fn digit(m: usize, b: usize, k: usize) -> usize {
    m.checked_div(pow(b, k)).expect("division refused")
        .checked_rem(b).expect("remainder refused")
}
fn bit(m: usize, k: usize) -> bool {
    digit(m, 2, k) == 1
}
fn pairs(n: usize) -> Vec<(usize, usize)> {
    (0..n).flat_map(|i| (inc(i)..n).map(move |j| (i, j))).collect()
}
fn parts(n: usize) -> Vec<Vec<usize>> {
    fn go(n: usize, p: &mut Vec<usize>, fresh: usize, out: &mut Vec<Vec<usize>>) {
        if p.len() == n {
            out.push(p.clone());
            return;
        }
        for a in 0..=fresh {
            p.push(a);
            go(n, p, fresh.max(inc(a)), out);
            p.pop();
        }
    }
    let mut out = Vec::new();
    go(n, &mut Vec::new(), 0, &mut out);
    out
}
fn reps(t: &[Probe], extent: usize) -> Vec<usize> {
    let mut c: Vec<_> = (0..extent).collect();
    for &(u, v, yes) in t.iter().rev() {
        if yes {
            let (a, b) = (c[u], c[v]);
            for z in &mut c {
                if *z == b { *z = a; }
            }
        }
    }
    c
}
fn consistent(t: &[Probe], p: &[usize]) -> bool {
    t.iter().all(|&(u, v, yes)| (p[u] == p[v]) == yes)
}
fn lookup(t: &[Probe], x: usize, y: usize) -> bool {
    x == y || t.iter().any(|&(u, v, yes)| {
        yes && ((u, v) == (x, y) || (u, v) == (y, x))
    })
}
fn nt(t: &[Probe], n: usize) -> bool {
    (0..n).any(|x| (0..n).any(|y| (0..n).any(|z|
        lookup(t, x, y) && lookup(t, y, z) && !lookup(t, x, z))))
}
fn sharp(p: &[usize], n: usize, e: impl Fn(usize, usize) -> bool) -> bool {
    (0..n).all(|x| (0..n).all(|y| (p[x] == p[y]) == e(x, y)))
}
// extent includes all query endpoints; n limits only the actor comparisons.
fn row(t: &[Probe], ps: &[Vec<usize>], extent: usize, n: usize)
    -> (usize, bool, bool, bool)
{
    let c = reps(t, extent);
    let ok: Vec<_> = ps.iter().filter(|p| consistent(t, p)).collect();
    assert!(ok.is_empty() || consistent(t, &c));
    let fixes = ok.iter().all(|p| ok.iter().all(|q| sharp(p, n, |x,y| q[x] == q[y])));
    let closes = ok.iter().all(|p| sharp(p, n, |x,y| c[x] == c[y]));
    let direct = ok.iter().all(|p| sharp(p, n, |x,y| lookup(t, x, y)));
    (ok.len(), fixes, closes, direct)
}
fn census(n: usize) -> [usize; 8] {
    let ps = parts(n);
    let ij = pairs(n);
    let mut ans = [0usize; 8];
    for code in 0..pow(3, ij.len()) {
        let mut t = Vec::new();
        for (k, &(u, v)) in ij.iter().enumerate() {
            match digit(code, 3, k) {
                0 => (),
                1 => t.push((u, v, true)),
                2 => t.push((u, v, false)),
                _ => unreachable!(),
            }
        }
        let (m, fixes, closes, direct) = row(&t, &ps, n, n);
        assert_eq!(fixes, m <= 1);
        assert_eq!(fixes, closes);
        let raw = nt(&t, n);
        let flags = [true, m != 0, m == 1, fixes, closes, raw,
                     raw && m != 0, fixes && !direct];
        for (k, flag) in flags.into_iter().enumerate() {
            if flag { ans[k] = inc(ans[k]); }
        }
    }
    ans
}

#[test]
fn checked_ternary_census() {
    assert_eq!(census(0), [1,1,1,1,1,0,0,0]);
    assert_eq!(census(1), [1,1,1,1,1,0,0,0]);
    assert_eq!(census(2), [3,3,2,2,2,0,0,0]);
    assert_eq!(parts(3).len(), 5);
    assert_eq!(census(3), [27,24,14,17,17,6,3,3]);

    let t = [(0,1,true), (1,2,true)];
    let bad = [(0,1,true), (0,2,false), (1,2,true)];
    let ps = parts(3);
    assert!(t.len() < 3);
    assert_eq!(row(&t, &ps, 3, 3), (1,true,true,false));
    assert_eq!(row(&bad, &ps, 3, 3), (0,true,true,true));
    assert!(nt(&t, 3) && nt(&bad, 3));
    for x in 0..3 {
        for y in 0..3 { assert_eq!(lookup(&t,x,y), lookup(&bad,x,y)); }
    }
    assert!(!lookup(&t,0,2));
}

#[test]
fn checked_bridge_and_trees() {
    let t = [(0,2,true), (1,2,true)];
    assert_eq!(row(&t, &parts(3), 3, 2), (1,true,true,false));
    let cut: Vec<_> = t.iter().copied().filter(|e| e.0 < 2 && e.1 < 2).collect();
    let c = reps(&t, 3);
    let d = reps(&cut, 2);
    assert_eq!(c[0], c[1]);
    assert_ne!(d[0], d[1]);

    let ps = parts(4);
    assert_eq!(ps.len(), 15);
    let ij = pairs(4);
    let (mut triples, mut trees) = (0, 0);
    for mask in 0..pow(2, ij.len()) {
        let s: Vec<_> = ij.iter().enumerate().filter(|(k,_)| bit(mask,*k))
            .map(|(_, &(i,j))| (i,j,true)).collect();
        if s.len() != 3 { continue; }
        triples = inc(triples);
        let covers = (0..4).all(|x| s.iter().any(|e| e.0 == x || e.1 == x));
        let (m, fixes, closes, direct) = row(&s, &ps, 4, 4);
        assert_eq!(m, if covers { 1 } else { 2 });
        assert_eq!((fixes, closes, direct), (covers, covers, false));
        if covers { trees = inc(trees); }
    }
    assert_eq!((triples, trees), (20,16));
}

struct R {
    data: usize,
    forms: Vec<usize>,
    inst: Vec<(usize,Vec<usize>)>,
    rules: Vec<usize>,
    reqs: Vec<(usize,usize)>,
}
impl R {
    fn wf(&self) -> bool {
        self.forms.iter().all(|&a| a >= 1)
            && self.rules.iter().all(|&f| f < self.forms.len())
            && self.reqs.iter().all(|&(i,j)| i < j && j < self.data)
            && self.inst.iter().all(|(f,args)| {
                self.forms.get(*f) == Some(&args.len()) &&
                    args.iter().all(|&x| x < self.data)
            })
    }
    fn read(&self, f: usize, args: &[usize]) -> bool {
        self.rules.contains(&f) ||
            self.inst.iter().any(|(g,a)| *g == f && a.as_slice() == args)
    }
    fn unary(&self, i: usize, j: usize) -> bool {
        (0..self.forms.len()).any(|f| self.read(f,&[i]) != self.read(f,&[j]))
    }
    fn sep(&self, i: usize, j: usize) -> bool {
        let radix = inc(self.data);
        self.forms.iter().enumerate().any(|(f,&a)| {
            (0..pow(radix,a)).any(|code| {
                let s: Vec<_> = (0..a).map(|k| digit(code,radix,k)).collect();
                if !s.contains(&self.data) { return false; }
                let plug = |x| -> Vec<_> {
                    s.iter().map(|&z| if z == self.data { x } else { z }).collect()
                };
                self.read(f,&plug(i)) != self.read(f,&plug(j))
            })
        })
    }
}
fn table(forms: &[usize], mask: usize, rule_mask: usize) -> R {
    let mut inst = Vec::new();
    let mut k = 0;
    for (f,&a) in forms.iter().enumerate() {
        for word in 0..pow(3,a) {
            if bit(mask,k) {
                inst.push((f,(0..a).map(|pos| digit(word,3,pos)).collect()));
            }
            k = inc(k);
        }
    }
    R {
        data: 3, forms: forms.to_vec(), inst,
        rules: (0..forms.len()).filter(|&f| bit(rule_mask,f)).collect(),
        reqs: Vec::new(),
    }
}

#[test]
fn checked_unary_census() {
    let qs = pairs(3);
    for (fs, all_expected, uniform_expected) in [(1usize,16,16),(2,256,128)] {
        let forms = vec![1;fs];
        let bits = fs.checked_mul(3).expect("table size overflow");
        let (mut all, mut uniform, mut diffs) = (0,0,0);
        for m in 0..pow(2,bits) {
            for rules in 0..pow(2,fs) {
                let mut r = table(&forms,m,rules);
                all = inc(all);
                if r.rules.is_empty() || r.rules.len() == fs { uniform = inc(uniform); }
                for marked in 0..pow(2,qs.len()) {
                    r.reqs = qs.iter().enumerate().filter(|(k,_)| bit(marked,*k))
                        .map(|(_,q)| *q).collect();
                    assert!(r.wf());
                    for i in 0..3 {
                        for j in 0..3 {
                            if r.unary(i,j) != r.sep(i,j) { diffs = inc(diffs); }
                        }
                    }
                }
            }
        }
        assert_eq!((all,uniform,diffs), (all_expected,uniform_expected,0));
    }
}

#[test]
fn checked_binary_census() {
    let mut each = [0usize;3];
    let (mut ordered, mut unordered) = (0,0);
    for m in 0..512 {
        let r = table(&[2],m,0);
        assert!(r.wf());
        for i in 0..3 {
            for j in 0..3 {
                assert!(!r.unary(i,j));
                if r.sep(i,j) { ordered = inc(ordered); }
            }
        }
        for (k,(i,j)) in pairs(3).into_iter().enumerate() {
            if r.sep(i,j) {
                each[k] = inc(each[k]);
                unordered = inc(unordered);
            }
        }
    }
    assert_eq!(each, [496;3]);
    assert_eq!((unordered,ordered), (1488,2976));

    let mut r = table(&[2],1,0);
    assert!(r.wf() && r.sep(0,1) && !r.unary(0,1));
    r.inst = vec![(0,vec![0])];
    assert!(!r.wf() && !r.sep(0,1) && r.unary(0,1));
}
