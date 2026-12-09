type N = usize;
type P<T> = (T, T);
type A<T> = (N, T, T);
type C = [N; 4];

fn add(a: N, b: N) -> N { a.checked_add(b).expect("add overflow") }
fn sub(a: N, b: N) -> N { a.checked_sub(b).expect("sub underflow") }
fn mul(a: N, b: N) -> N { a.checked_mul(b).expect("mul overflow") }

fn words<T: Copy>(alphabet: &[T], bound: u32) -> Vec<Vec<T>> {
    let mut level = vec![vec![]];
    let mut all = level.clone();
    for _ in 0..usize::try_from(bound).expect("bound overflow") {
        let mut layer = Vec::with_capacity(mul(level.len(), alphabet.len()));
        for w in &level {
            for &a in alphabet {
                let mut v = w.clone();
                v.push(a);
                layer.push(v);
            }
        }
        all.extend(layer.iter().cloned());
        level = layer;
    }
    all
}

fn walk(mut x: N, w: &[N]) -> N {
    let f = [[1,2], [3,3], [2,3], [3,3], [4,2]];
    for &a in w { x = f[x][a]; }
    x
}
fn append<T: Copy>(x: &[T], y: &[T]) -> Vec<T> {
    let mut out = Vec::with_capacity(add(x.len(), y.len()));
    out.extend_from_slice(x);
    out.extend_from_slice(y);
    out
}
fn code(e: N) -> [N; 2] {
    match e { 0 => [0,1], 1 => [1,0], _ => panic!("not binary") }
}
fn encode(s: &[N]) -> Vec<N> {
    let mut out = Vec::with_capacity(mul(2,s.len()));
    for &e in s { out.extend_from_slice(&code(e)); }
    out
}
// A second total selector for this encoding and append source step.
fn by_suffix(s: &[N], e: N) -> Vec<N> {
    let target = encode(&append(s, &[e]));
    target.strip_prefix(encode(s).as_slice()).expect("bad encoding").to_vec()
}

#[test]
fn checked_translations() {
    let mu = [0,1,1,2,0];
    let core = [0,1,2,3,0];
    let a = [0,1];
    let b = [1,0,1];
    for x in 0..5 {
        for e in 0..2 {
            let y = walk(x, &[e]);
            assert!(mu[x] <= mu[y] && (mu[x] != mu[y] || core[x] == core[y]));
        }
    }
    assert_eq!((a.len(),b.len()), (2,3));
    assert_eq!((core[walk(0,&a[..1])],core[walk(0,&b[..1])]), (1,2));
    assert_eq!(core[4],core[0]);
    assert_eq!((core[walk(4,&a)],core[walk(4,&b)]), (2,3));
    for x in [0,3] {
        let (mut i,mut j) = (x,x);
        for k in 0..=4 {
            assert_eq!((i,j), if k == 0 {(x,x)} else {(3,3)});
            i = walk(i,&a);
            j = walk(j,&b);
        }
    }

    let ws = words(&[0usize,1],4);
    assert_eq!(ws.len(),31);
    let mut comparisons = 0;
    let mut equal = 0;
    for x in &ws { for u in &ws { for v in &ws {
        let same = append(x,u) == append(x,v);
        assert_eq!(same,u == v);
        comparisons = add(comparisons,1);
        if same { equal = add(equal,1); }
    }}}
    assert_eq!((comparisons,equal),(29791,961));

    // Fixed encoding, two commuting selectors, and an exhaustive rival-word
    // check against the *prescribed successor*, not just cancellation.
    let mut instances = 0;
    for s in &ws {
        for e in 0..2 {
            let x = encode(s);
            let y = encode(&append(s,&[e]));
            let first = code(e).to_vec();
            let second = by_suffix(s,e);
            assert_eq!(append(&x,&first),y);
            assert_eq!(append(&x,&second),y);
            let mut hits = 0;
            for w in &ws {
                if append(&x,w) == y {
                    hits = add(hits,1);
                    assert_eq!(w,&first);
                    assert_eq!(w,&second);
                }
            }
            assert_eq!(hits,1);
            instances = add(instances,1);
        }
    }
    assert_eq!(instances,62);
    for h in &ws {
        let (mut s,mut i,mut j) = (Vec::new(),Vec::new(),Vec::new());
        for &e in h {
            i.extend_from_slice(&code(e));
            j.extend_from_slice(&by_suffix(&s,e));
            s.push(e);
        }
        assert_eq!(i,encode(h));
        assert_eq!(j,i);
    }
    let (mut one,mut two) = (Vec::new(),Vec::new());
    for k in 0..=4 {
        assert_eq!(one,vec![0usize;k]);
        assert_eq!(two,vec![0usize;mul(2,k)]);
        if k == 1 { assert_ne!(one,two); }
        one = append(&one,&[0]);
        two = append(&two,&[0,0]);
    }
}

fn cons<T: Copy>(a: T, xs: &[T]) -> Vec<T> { append(&[a],xs) }
fn del<T: Copy + Eq>(a: T, xs: &[T]) -> Vec<T> {
    let i = xs.iter().position(|&b| a == b).expect("missing");
    append(&xs[..i],&xs[add(i,1)..])
}

fn read<T>(n: N, a: &[A<T>], l: &[P<T>]) -> C {
    let mut t = [n,0,0,l.len()];
    for (q,_,_) in a {
        assert!(*q < 2);
        let i = add(1,*q);
        t[i] = add(t[i],1);
    }
    assert_eq!(add(add(add(t[0],t[1]),t[2]),mul(2,t[3])),
               add(add(n,a.len()),mul(2,l.len())));
    assert_eq!(add(add(t[1],t[2]),t[3]),add(a.len(),l.len()));
    t
}
fn step([n,r,s,l]: C, t: C) -> bool {
    t == [add(n,1),r,s,l] || t == [n,add(r,1),s,l] ||
    t == [n,r,add(s,1),l] ||
    (r != 0 && t == [n,sub(r,1),s,add(l,1)]) ||
    (s != 0 && t == [n,r,sub(s,1),add(l,1)]) ||
    (l != 0 && (t == [n,add(r,1),s,sub(l,1)] ||
                t == [n,r,add(s,1),sub(l,1)])) ||
    (n != 0 && t == [sub(n,1),r,s,l])
}
fn check(x: C, y: C, expected: C) {
    assert_eq!(y,expected);
    assert!(step(x,y));
    for i in 0..4 {
        let mut bad = y;
        bad[i] = add(x[i],2);
        assert!(!step(x,bad));
    }
}

#[derive(Debug,Copy,Clone,PartialEq,Eq)]
enum Expr { Literal(N), Call(N,N,N,N) }
type Table = [[[[N;3];3];3];4];
fn table() -> Table {
    let given: Option<Vec<N>> = option_env!("DER144_GLUE_TABLE").map(|s|
        s.split(',').map(|v| v.trim().parse::<N>().expect("table entry")).collect());
    if let Some(ref z) = given { assert_eq!(z.len(),24); }
    let mut t = [[[[0;3];3];3];4];
    let mut k = 0;
    for n in 0..=3 { for u in 0..n { for v in 0..n {
        if u != v { for w in 0..3 {
            t[n][u][v][w] = given.as_ref().map_or_else(|| add(3,k), |z| z[k]);
            k = add(k,1);
        }}
    }}}
    assert_eq!(k,24);
    t
}
fn eval(t: &Table, e: Expr) -> N {
    match e { Expr::Literal(w) => w, Expr::Call(n,u,v,w) => t[n][u][v][w] }
}
fn identify(n: N,u: N,v: N,a: &[A<N>],l: &[P<N>])
    -> (N,Vec<A<Expr>>,Vec<P<Expr>>) {
    assert!(u < n && v < n && u != v);
    let f = |w| Expr::Call(n,u,v,w);
    (sub(n,1), a.iter().map(|&(q,i,j)| (q,f(i),f(j))).collect(),
     l.iter().map(|&(i,j)| (f(i),f(j))).collect())
}
fn check_ident(t: &Table,n: N,u: N,v: N,a: &[A<N>],l: &[P<N>],x: C) {
    let (m,b,k) = identify(n,u,v,a,l);
    let expected = [sub(n,1),x[1],x[2],x[3]];
    assert_eq!((b.len(),k.len()),(a.len(),l.len()));
    for (&(q,i,j), &(tag,left,right)) in a.iter().zip(&b) {
        assert_eq!((tag,left,right),(q,Expr::Call(n,u,v,i),Expr::Call(n,u,v,j)));
        assert_ne!(left,Expr::Literal(i));
        assert_eq!((eval(t,left),eval(t,right)),(t[n][u][v][i],t[n][u][v][j]));
    }
    for (&(i,j), &(left,right)) in l.iter().zip(&k) {
        assert_eq!((left,right),(Expr::Call(n,u,v,i),Expr::Call(n,u,v,j)));
        assert_ne!(right,Expr::Literal(j));
        assert_eq!((eval(t,left),eval(t,right)),(t[n][u][v][i],t[n][u][v][j]));
    }
    check(x,read(m,&b,&k),expected);
}

#[test]
fn checked_controls() {
    assert_eq!(del(1,&[1,0,1]),vec![0,1]);
    let x = [2,1,0,1];
    assert!(step(x,[2,0,0,2]));
    assert!(!step(x,[2,0,0,1])); // removed tag without recording pair
    assert!(!step(x,[2,1,0,2])); // pair without removal
    assert!(step(x,[2,1,1,0]));
    assert!(!step(x,[2,1,0,0])); // consumed pair without tag
    assert!(!step(x,[2,2,1,0])); // two tags for one pair
    let empty = [0;4];
    for n in 0..=1 { for r in 0..=1 { for s in 0..=1 { for l in 0..=1 {
        let t = [n,r,s,l];
        assert_eq!(step(empty,t), [[1,0,0,0],[0,1,0,0],[0,0,1,0]].contains(&t));
    }}}}
}
#[test]
fn checked_records() {
    let mut atoms = Vec::new();
    let mut pairs = Vec::new();
    for i in 0..3 { for j in 0..3 {
        pairs.push((i,j));
        for q in 0..2 { atoms.push((q,i,j)); }
    }}
    let aa = words(&atoms,3);
    let ll = words(&pairs,2);
    let t = table();
    assert_eq!((aa.len(),ll.len()),(6175,91));
    let mut hits = [0;5];
    for n in 0..=3 { for a in &aa { for l in &ll {
        let x = read(n,a,l);
        let [_,r,s,p] = x;
        check(x,read(add(n,1),a,l),[add(n,1),r,s,p]);
        hits[0] = add(hits[0],1);
        for &b in &atoms {
            if b.1 < n && b.2 < n {
                let mut y = x;
                let j = add(1,b.0);
                y[j] = add(y[j],1);
                check(x,read(n,&cons(b,a),l),y);
                hits[1] = add(hits[1],1);
            }
        }
        for (i,&b) in a.iter().enumerate() {
            if a[..i].contains(&b) { continue; }
            let mut y = x;
            let j = add(1,b.0);
            y[j] = sub(y[j],1);
            y[3] = add(p,1);
            check(x,read(n,&del(b,a),&cons((b.1,b.2),l)),y);
            hits[2] = add(hits[2],1);
        }
        for (i,&h) in l.iter().enumerate() {
            if l[..i].contains(&h) { continue; }
            for q in 0..2 {
                let mut y = x;
                let j = add(1,q);
                y[j] = add(y[j],1);
                y[3] = sub(p,1);
                check(x,read(n,&cons((q,h.0,h.1),a),&del(h,l)),y);
                hits[3] = add(hits[3],1);
            }
        }
        for u in 0..n { for v in 0..n {
            if u != v {
                check_ident(&t,n,u,v,a,l,x);
                hits[4] = add(hits[4],1);
            }
        }}
    }}}
    assert_eq!(hits,[2247700,15733900,6257160,8002800,4495400]);
    assert_eq!(hits.into_iter().fold(0,add),36736960);
}
