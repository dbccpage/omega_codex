use std::collections::{BTreeMap, HashSet};

type N = usize;
type Hist = BTreeMap<N, N>;
type Keys = HashSet<(N, N)>;

fn add(a: N, b: N) -> N { a.checked_add(b).expect("addition overflow") }
fn sub(a: N, b: N) -> N { a.checked_sub(b).expect("negative difference") }
fn mul(a: N, b: N) -> N { a.checked_mul(b).expect("product overflow") }
fn pow(a: N, b: N) -> N {
    a.checked_pow(u32::try_from(b).expect("exponent out of range"))
        .expect("power overflow")
}
fn exact(a: N, b: N) -> N {
    assert_eq!(a.checked_rem(b), Some(0));
    a.checked_div(b).expect("division refused")
}
fn fact(n: N) -> N { (1..=n).fold(1, mul) }
fn choose(n: N, k: N) -> N { exact(fact(n), mul(fact(k), fact(sub(n,k)))) }
fn pos(n: N, i: N, j: N) -> N { add(mul(n,i),j) }
fn code(w: &[N], b: N) -> N {
    w.iter().fold(0, |a,&x| {
        assert!(x < b);
        add(mul(a,b),x)
    })
}
fn bump(h: &mut Hist, s: N) {
    assert!(s > 0);
    let v = h.entry(s).or_default();
    *v = add(*v,1);
}
fn tuple(h: &Hist, g: N) -> (N,N,N,N,N) {
    let (mut t, mut c) = (0,0);
    for (&s,&v) in h {
        assert!(v > 0);
        t = add(t,v);
        c = add(c,exact(v,exact(g,s)));
    }
    let r = h.get(&1).copied().unwrap_or(0);
    (t,r,sub(t,r),c,*h.keys().next_back().expect("empty histogram"))
}
fn check(h: &Hist, g: N, t: N, c: N, lit: &[(N,N)]) {
    let want: Hist = lit.iter().copied().collect();
    assert_eq!(want.len(),lit.len());
    assert_eq!(h,&want);
    let r = want.get(&1).copied().unwrap_or(0);
    assert_eq!(tuple(h,g),(t,r,sub(t,r),c,*want.keys().next_back().unwrap()));
}

fn product<F: FnMut(&[N])>(opts: &[Vec<N>], v: &mut Vec<N>, f: &mut F) {
    if v.len() == opts.len() {
        f(v);
        return;
    }
    for &x in &opts[v.len()] {
        v.push(x);
        product(opts,v,f);
        v.pop().unwrap();
    }
}
fn words(n: N, b: N) -> Vec<Vec<N>> {
    let opts = vec![(0..b).collect::<Vec<_>>(); n];
    let mut w = Vec::new();
    product(&opts,&mut Vec::new(),&mut |v| w.push(v.to_vec()));
    let keys: HashSet<_> = w.iter().map(|v| {
        assert_eq!(v.len(),n);
        code(v,b)
    }).collect();
    assert_eq!(keys.len(),w.len());
    assert_eq!(w.len(),pow(b,n));
    w
}
fn perms(n: N) -> Vec<Vec<N>> {
    let p: Vec<_> = words(n,n).into_iter().filter(|v|
        (0..n).all(|i| !v[..i].contains(&v[i]))
    ).collect();
    assert_eq!(p.len(),fact(n));
    p
}
fn parts(n: N) -> Vec<Vec<N>> {
    fn go(n: N, k: N, v: &mut Vec<N>, out: &mut Vec<Vec<N>>) {
        if v.len() == n {
            out.push(v.clone());
            return;
        }
        for x in 0..=k {
            v.push(x);
            go(n,k.max(add(x,1)),v,out);
            v.pop().unwrap();
        }
    }
    let mut out = Vec::new();
    go(n,0,&mut Vec::new(),&mut out);
    out
}

// Independent size: no restricted-growth words and no table generator.
fn relation_total(n: N, m: N, proper: bool) -> N {
    let cells = mul(n,n);
    let pairs = exact(mul(n,sub(n,1)),2);
    let mut total = 0;
    for mask in 0..pow(2,pairs) {
        let mut bits = mask;
        let mut rel = vec![false; cells];
        for i in 0..n {
            rel[pos(n,i,i)] = true;
            for j in 0..i {
                let b = bits.checked_rem(2).unwrap() != 0;
                bits = bits.checked_div(2).unwrap();
                rel[pos(n,i,j)] = b;
                rel[pos(n,j,i)] = b;
            }
        }
        assert_eq!(bits,0);
        let r = |i,j| rel[pos(n,i,j)];
        if !(0..n).all(|i| (0..n).all(|j| (0..n).all(|k|
            !r(i,j) || !r(j,k) || r(i,k)
        ))) { continue; }
        let w = rel.iter().fold(0, |a,&b| if b { add(a,1) } else { a });
        for z in 0..=m {
            if proper && (z == 0 || z == m) { continue; }
            let tables = mul(pow(z,w),pow(sub(m,z),sub(cells,w)));
            total = add(total,mul(choose(m,z),tables));
        }
    }
    total
}
fn lawful(n: N, z: &[N], d: &[N]) -> bool {
    if d.len() != mul(n,n) || z.iter().any(|&v| v >= 2)
        || d.iter().any(|&v| v >= z.len()) { return false; }
    let r = |i,j| z[d[pos(n,i,j)]] != 0;
    (0..n).all(|i| r(i,i) && (0..n).all(|j| r(i,j) == r(j,i)
        && (0..n).all(|k| !r(i,j) || !r(j,k) || r(i,k))))
}
fn difference(n: N, m: N, proper: bool) -> (Hist, Keys) {
    let (mut h, mut keys) = (Hist::new(),Keys::new());
    let mut actions = Vec::new();
    let qs = perms(m);
    for p in perms(n) {
        let mut cell = Vec::new();
        for &i in &p { for &j in &p { cell.push(pos(n,i,j)); } }
        for q in &qs { actions.push((cell.clone(),q.clone())); }
    }
    let partitions = parts(n);
    for z in words(m,2) {
        let size = z.iter().copied().fold(0,add);
        if size == 0 || (proper && size == m) { continue; }
        let zkey = code(&z,2);
        for e in &partitions {
            let mut opts = Vec::new();
            let mut inside = Vec::new();
            for &i in e { for &j in e {
                inside.push(i == j);
                opts.push((0..m).filter(|&r| (z[r] != 0) == (i == j))
                                 .collect::<Vec<N>>());
            }}
            let group: Vec<_> = actions.iter().filter(|(cell,q)|
                (0..m).all(|r| z[r] == z[q[r]]) &&
                (0..inside.len()).all(|i| inside[i] == inside[cell[i]])
            ).collect();
            product(&opts,&mut Vec::new(),&mut |d| {
                assert!(lawful(n,&z,d));
                assert!(!proper || (z.contains(&0) && z.contains(&1)));
                assert!(keys.insert((zkey,code(d,m))));
                let mut s = 0;
                for g in &group {
                    if (0..d.len()).all(|i| g.1[d[i]] == d[g.0[i]]) {
                        s = add(s,1);
                    }
                }
                bump(&mut h,s);
            });
        }
    }
    assert_eq!(keys.len(),relation_total(n,m,proper));
    assert_eq!(keys.len(),h.values().copied().fold(0,add));
    (h,keys)
}

#[test]
fn difference_tables() {
    fn row(n:N,m:N,p:bool,t:N,c:N,lit:&[(N,N)]) {
        check(&difference(n,m,p).0,mul(fact(n),fact(m)),t,c,lit);
    }
    row(1,1,false,1,1,&[(1,1)]);
    row(1,2,false,4,2,&[(1,4)]);
    row(1,3,false,12,3,&[(1,6),(2,6)]);
    row(2,1,false,1,1,&[(2,1)]);
    row(2,2,false,20,8,&[(1,8),(2,12)]);
    row(2,3,false,156,21,&[(1,72),(2,78),(4,6)]);
    row(3,1,false,1,1,&[(6,1)]);
    row(3,2,false,522,55,&[(1,420),(2,90),(3,4),(6,8)]);
    row(3,3,false,21870,673,&[(1,19872),(2,1872),(3,60),(6,60),(12,6)]);
    row(4,1,false,1,1,&[(24,1)]);
    row(4,2,false,65566,1545,&[(1,58464),(2,6576),(3,128),(4,228),
                                (6,120),(8,42),(24,8)]);
    row(4,3,true,246195,1998,&[(1,213264),(2,29880),(3,576),(4,1548),
                               (6,576),(8,324),(24,24),(48,3)]);
}

fn unary(n: N, m: N) -> (Hist,Hist) {
    let ps = perms(n);
    let qs = perms(m);
    let obs = words(n,m);
    let (mut full,mut fixed) = (Hist::new(),Hist::new());
    for a in words(n,n) {
        let comm: Vec<_> = ps.iter().filter(|p| (0..n).all(|x|
            p[a[x]] == a[p[x]]
        )).collect();
        for o in &obs {
            let (mut s,mut f) = (0,0);
            for p in &comm {
                if (0..n).all(|x| o[x] == o[p[x]]) { f = add(f,1); }
                for q in &qs {
                    if (0..n).all(|x| q[o[x]] == o[p[x]]) { s = add(s,1); }
                }
            }
            bump(&mut full,s);
            bump(&mut fixed,f);
        }
    }
    (full,fixed)
}

#[test]
fn unary_tables() {
    let mut sum = 0;
    let mut row = |n:N,m:N,t:N,c:N,hh:&[(N,N)],d:N,ff:&[(N,N)]| {
        let (h,f) = unary(n,m);
        assert_eq!(t,mul(pow(n,n),pow(m,n)));
        check(&h,mul(fact(n),fact(m)),t,c,hh);
        check(&f,fact(n),t,d,ff);
        sum = add(sum,t);
    };
    row(1,1,1,1,&[(1,1)],1,&[(1,1)]);
    row(1,2,2,1,&[(1,2)],2,&[(1,2)]);
    row(1,3,3,1,&[(2,3)],3,&[(1,3)]);
    row(2,1,4,3,&[(1,2),(2,2)],3,&[(1,2),(2,2)]);
    row(2,2,16,6,&[(1,8),(2,8)],10,&[(1,12),(2,4)]);
    row(2,3,36,6,&[(1,12),(2,18),(4,6)],21,&[(1,30),(2,6)]);
    row(3,1,27,7,&[(1,18),(2,6),(3,2),(6,1)],
                 7,&[(1,18),(2,6),(3,2),(6,1)]);
    row(3,2,216,22,&[(1,180),(2,30),(3,4),(6,2)],
                  44,&[(1,180),(2,30),(3,4),(6,2)]);
    row(3,3,729,29,&[(1,540),(2,144),(3,12),(4,18),(6,12),(12,3)],
                 138,&[(1,648),(2,72),(3,6),(6,3)]);
    let a = &[(1,144),(2,84),(3,8),(4,12),(6,4),(8,3),(24,1)];
    row(4,1,256,19,a,19,a);
    row(4,2,4096,114,&[(1,3120),(2,840),(3,32),(4,60),(6,24),(8,18),(24,2)],
                 218,&[(1,3264),(2,720),(3,32),(4,48),(6,24),(8,6),(24,2)]);
    row(4,3,20736,190,&[(1,16272),(2,3744),(3,48),(4,504),(6,72),(8,72),
                         (12,12),(16,9),(48,3)],
                 1005,&[(1,18000),(2,2484),(3,72),(4,108),(6,60),(8,9),(24,3)]);
    assert_eq!(sum,26122);
}

#[test]
fn membership_controls() {
    let key = |z:&[N],d:&[N]| (code(z,2),code(d,z.len()));
    let one = difference(1,1,false).1;
    assert_eq!(one,HashSet::from([key(&[1],&[0])]));
    assert!(difference(1,1,true).1.is_empty());
    let two = difference(2,2,false).1;
    assert!(two.contains(&key(&[1,0],&[0,1,1,0])));
    assert!(!two.contains(&key(&[1,0],&[0,0,1,0])));
    let three = difference(3,2,false).1;
    assert!(!three.contains(&key(&[1,0],&[0,0,1,0,0,0,1,0,0])));
    let (full,fixed) = unary(1,3);
    assert_eq!(full,Hist::from([(2,3)]));
    assert_eq!(fixed,Hist::from([(1,3)]));
}
