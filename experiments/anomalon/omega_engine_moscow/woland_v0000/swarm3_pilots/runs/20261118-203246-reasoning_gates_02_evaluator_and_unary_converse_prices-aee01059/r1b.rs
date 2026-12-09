type T = Vec<(usize, usize, bool)>;

fn inc(x: usize) -> usize { x.checked_add(1).expect("increment overflow") }
fn pow(b: usize, n: usize) -> usize {
    b.checked_pow(u32::try_from(n).expect("exponent overflow")).expect("power overflow")
}
fn digit(m: usize, b: usize, k: usize) -> usize {
    m.checked_div(pow(b,k)).unwrap().checked_rem(b).unwrap()
}
fn bit(m: usize, k: usize) -> bool { digit(m,2,k) != 0 }
fn pairs(n: usize) -> Vec<(usize,usize)> {
    (0..n).flat_map(|i| (inc(i)..n).map(move |j| (i,j))).collect()
}
fn parts(n: usize) -> Vec<Vec<usize>> {
    fn go(n: usize, p: &mut Vec<usize>, fresh: usize, out: &mut Vec<Vec<usize>>) {
        if p.len() == n { out.push(p.clone()); return }
        for a in 0..=fresh {
            p.push(a);
            go(n,p,fresh.max(inc(a)),out);
            p.pop();
        }
    }
    let mut out = vec![];
    go(n,&mut vec![],0,&mut out);
    out
}
fn consistent(t: &T, p: &[usize]) -> bool {
    t.iter().all(|&(u,v,b)| (p[u] == p[v]) == b)
}
fn cls(t: &T, extent: usize) -> Vec<usize> {
    let mut c: Vec<_> = (0..extent).collect();
    for &(u,v,b) in t.iter().rev() {
        if b {
            let (into,from) = (c[u],c[v]);
            for r in &mut c { if *r == from { *r = into; } }
        }
    }
    c
}
fn direct(t: &T, i: usize, j: usize) -> bool {
    i == j || t.iter().any(|&(u,v,b)| b && ((u,v)==(i,j) || (u,v)==(j,i)))
}
fn sharp(n: usize, p: &[usize], test: impl Fn(usize,usize)->bool) -> bool {
    (0..n).all(|i| (0..n).all(|j| test(i,j) == (p[i]==p[j])))
}
fn census(n: usize) -> [usize;7] {
    let ps = parts(n);
    let ij = pairs(n);
    let mut counts = [0usize;7];
    for code in 0..pow(3,ij.len()) {
        let mut t = vec![];
        for (k,&(i,j)) in ij.iter().enumerate() {
            match digit(code,3,k) {
                0 => (), a => t.push((i,j,a==1)),
            }
        }
        let ms: Vec<_> = ps.iter().filter(|p| consistent(&t,p)).collect();
        let c = cls(&t,n);
        let fix = ms.iter().all(|p| ms.iter().all(|q| sharp(n,p,|i,j| q[i]==q[j])));
        let acq = ms.iter().all(|p| sharp(n,p,|i,j| c[i]==c[j]));
        let bad = ms.iter().any(|p| !sharp(n,p,|i,j| direct(&t,i,j)));
        let nt = (0..n).any(|i| (0..n).any(|j| (0..n).any(|k|
            direct(&t,i,j) && direct(&t,j,k) && !direct(&t,i,k))));
        assert_eq!(fix,acq);
        assert!(ms.is_empty() || consistent(&t,&c));
        for (z,b) in counts.iter_mut().zip(
            [true,!ms.is_empty(),fix,acq,fix && bad,nt,nt && !ms.is_empty()]) {
            if b { *z = inc(*z); }
        }
    }
    counts
}
#[test]
fn transcript_counts() {
    assert_eq!(census(0),[1,1,1,1,0,0,0]);
    assert_eq!(census(1),[1,1,1,1,0,0,0]);
    assert_eq!(census(2),[3,3,2,2,0,0,0]);
    assert_eq!(parts(3).len(),5);
    assert_eq!(census(3),[27,24,17,17,3,6,3]);
}
#[test]
fn bridge_and_trees() {
    let t = vec![(0,2,true),(1,2,true)];
    let c = cls(&t,3);
    assert_eq!(c[0],c[1]);
    let cut: T = t.iter().copied().filter(|&(i,j,_)| i<2 && j<2).collect();
    let cc = cls(&cut,2);
    assert_ne!(cc[0],cc[1]);
    let all = parts(4);
    assert_eq!(all.len(),15);
    let ij = pairs(4);
    let mut trees = 0;
    for code in 0..pow(2,ij.len()) {
        let s: T = ij.iter().enumerate().filter(|(k,_)| bit(code,*k))
            .map(|(_,&(i,j))| (i,j,true)).collect();
        if s.len()!=3 { continue }
        let ms: Vec<_> = all.iter().filter(|p| consistent(&s,p)).collect();
        let c4 = cls(&s,4);
        let connected = ms.len()==1;
        assert_eq!(connected,c4.iter().all(|&x| x==c4[0]));
        if connected {
            trees = inc(trees);
            assert!(sharp(4,ms[0],|i,j| c4[i]==c4[j]));
            assert!(!sharp(4,ms[0],|i,j| direct(&s,i,j)));
        }
    }
    assert_eq!(trees,16);
}

struct R {
    forms: Vec<usize>,
    inst: Vec<(usize,Vec<usize>)>,
    rules: usize,
}
impl R {
    fn read(&self, f: usize, args: &[usize]) -> bool {
        bit(self.rules,f) || self.inst.iter().any(|(g,a)| *g==f && a==args)
    }
    fn unary(&self, i: usize, j: usize) -> bool {
        (0..self.forms.len()).any(|f| self.read(f,&[i]) != self.read(f,&[j]))
    }
    fn ctx_sep(&self, i: usize, j: usize) -> bool {
        self.forms.iter().enumerate().any(|(f,&a)| {
            (0..pow(4,a)).any(|code| {
                let slots: Vec<_> = (0..a).map(|k| digit(code,4,k)).collect();
                if !slots.contains(&3) { return false }
                let plug = |x: usize| -> Vec<usize> {
                    slots.iter().map(|&s| if s==3 {x} else {s}).collect()
                };
                self.read(f,&plug(i)) != self.read(f,&plug(j))
            })
        })
    }
}
fn table(forms: &[usize], mask: usize, rules: usize) -> R {
    let mut inst = vec![];
    let mut k = 0;
    for (f,&a) in forms.iter().enumerate() {
        for word in 0..pow(3,a) {
            if bit(mask,k) {
                inst.push((f,(0..a).map(|pos| digit(word,3,pos)).collect()));
            }
            k = inc(k);
        }
    }
    R { forms: forms.to_vec(), inst, rules }
}
#[test]
fn unary_census() {
    for (fs,regimes) in [(1usize,16usize),(2,256)] {
        let forms = vec![1;fs];
        let mut seen = 0;
        let mut diffs = 0;
        let mut demand_diffs = 0;
        let ordered: Vec<_> = (0..3).flat_map(|i| (0..3).map(move |j| (i,j))).collect();
        for m in 0..pow(2,fs.checked_mul(3).unwrap()) {
            for rules in 0..pow(2,fs) {
                seen = inc(seen);
                let r = table(&forms,m,rules);
                let u: Vec<_> = ordered.iter().map(|&(i,j)| r.unary(i,j)).collect();
                let s: Vec<_> = ordered.iter().map(|&(i,j)| r.ctx_sep(i,j)).collect();
                for (&a,&b) in u.iter().zip(&s) { if a!=b { diffs=inc(diffs); } }
                for marked in 0..pow(2,ordered.len()) {
                    for polarity in [true,false] {
                        let scan = |v: &[bool]| (0..ordered.len()).any(|k|
                            bit(marked,k) && v[k]==polarity);
                        if scan(&u)!=scan(&s) { demand_diffs=inc(demand_diffs); }
                    }
                }
            }
        }
        assert_eq!((seen,diffs,demand_diffs),(regimes,0,0));
    }
}
#[test]
fn binary_census() {
    let mut per_pair = [0usize;3];
    let mut ordered_count = 0usize;
    for m in 0..512 {
        let r = table(&[2],m,0);
        for i in 0..3 {
            for j in 0..3 {
                assert!(!r.unary(i,j));
                if r.ctx_sep(i,j) { ordered_count=inc(ordered_count); }
            }
        }
        for (k,(i,j)) in pairs(3).into_iter().enumerate() {
            if r.ctx_sep(i,j) { per_pair[k]=inc(per_pair[k]); }
        }
    }
    assert_eq!(per_pair,[496;3]);
    assert_eq!(ordered_count,2976);
    let malformed = R { forms: vec![2], inst: vec![(0,vec![0])], rules: 0 };
    assert!(malformed.unary(0,1));
    assert!(!malformed.ctx_sep(0,1));
}
