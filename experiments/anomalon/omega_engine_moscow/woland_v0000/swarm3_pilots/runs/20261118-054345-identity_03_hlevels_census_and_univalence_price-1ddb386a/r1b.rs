use std::collections::BTreeMap;

type N = usize;
type H = BTreeMap<N,N>;

fn add(a:N,b:N)->N { a.checked_add(b).expect("addition overflow") }
fn mul(a:N,b:N)->N { a.checked_mul(b).expect("product overflow") }
fn sub(a:N,b:N)->N { a.checked_sub(b).expect("negative difference") }
fn div(a:N,b:N)->N {
    assert_eq!(a.checked_rem(b),Some(0));
    a.checked_div(b).expect("division refused")
}
fn fact(n:N)->N { (1..=n).fold(1,mul) }
fn bump(h:&mut H,s:N) {
    assert!(s!=0);
    let p=h.entry(s).or_insert(0);
    *p=add(*p,1);
}
fn tuple(h:&H,g:N)->(N,N,N,N,N) {
    let mut total=0;
    let mut classes=0;
    for (&s,&v) in h {
        total=add(total,v);
        classes=add(classes,div(v,div(g,s)));
    }
    let rigid=*h.get(&1).unwrap_or(&0);
    (total,rigid,sub(total,rigid),classes,*h.keys().next_back().unwrap())
}
fn check(h:&H,g:N,t:N,c:N,lit:&[(N,N)]) {
    let want:H=lit.iter().copied().collect();
    assert_eq!(lit.len(),want.len());
    let rigid=*want.get(&1).unwrap_or(&0);
    let max=*want.keys().next_back().unwrap();
    assert_eq!(h,&want);
    assert_eq!(tuple(h,g),(t,rigid,sub(t,rigid),c,max));
}

// Enumerate products including the empty product.
fn product<F:FnMut(&[N])>(opts:&[Vec<N>],v:&mut Vec<N>,emit:&mut F) {
    if v.len()==opts.len() { emit(v); return }
    for &x in &opts[v.len()] {
        v.push(x);
        product(opts,v,emit);
        v.pop().unwrap();
    }
}
fn words(k:N,b:N)->Vec<Vec<N>> {
    let opts=vec![(0..b).collect::<Vec<N>>();k];
    let mut w=Vec::new();
    product(&opts,&mut Vec::new(),&mut |v| w.push(v.to_vec()));
    w
}
fn perms(n:N)->Vec<Vec<N>> {
    let w:Vec<_>=words(n,n).into_iter().filter(|v|
        (0..n).all(|j| !v[..j].contains(&v[j]))
    ).collect();
    assert_eq!(w.len(),fact(n));
    w
}
fn parts(n:N)->Vec<Vec<N>> {
    fn visit(n:N,k:N,v:&mut Vec<N>,out:&mut Vec<Vec<N>>) {
        if v.len()==n { out.push(v.clone()); return }
        for x in 0..=k {
            v.push(x);
            visit(n,k.max(add(x,1)),v,out);
            v.pop().unwrap();
        }
    }
    let mut out=Vec::new();
    visit(n,0,&mut Vec::new(),&mut out);
    out
}
fn pos(n:N,i:N,j:N)->N { add(mul(n,i),j) }

fn difference(n:N,m:N,proper:bool)->H {
    let mut h=H::new();
    let mut actions=Vec::new();
    let qs=perms(m);
    for p in perms(n) {
        let mut cell=Vec::new();
        for &i in &p { for &j in &p { cell.push(pos(n,i,j)); } }
        for q in &qs { actions.push((cell.clone(),q.clone())); }
    }
    let pp=parts(n);
    for z in words(m,2) {
        let pop=z.iter().copied().fold(0,add);
        if pop==0 || (proper && pop==m) { continue }
        for e in &pp {
            let mut opts=Vec::new();
            let mut same=Vec::new();
            for &i in e {
                for &j in e {
                    let inside=i==j;
                    same.push(inside);
                    opts.push((0..m).filter(|&b| (z[b]!=0)==inside)
                              .collect::<Vec<N>>());
                }
            }
            if opts.iter().any(Vec::is_empty) { continue }
            let group:Vec<_>=actions.iter().filter(|(cell,q)|
                (0..m).all(|b| z[b]==z[q[b]]) &&
                (0..same.len()).all(|i| same[i]==same[cell[i]])
            ).collect();
            product(&opts,&mut Vec::new(),&mut |d| {
                let mut s=0;
                for g in &group {
                    if (0..d.len()).all(|i| g.1[d[i]]==d[g.0[i]]) {
                        s=add(s,1);
                    }
                }
                bump(&mut h,s);
            });
        }
    }
    h
}

#[test]
fn difference_tables() {
    fn row(n:N,m:N,p:bool,t:N,c:N,lit:&[(N,N)]) {
        check(&difference(n,m,p),mul(fact(n),fact(m)),t,c,lit)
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

fn unary(n:N,m:N)->(H,H) {
    let ps=perms(n);
    let qs=perms(m);
    let obs=words(n,m);
    let mut full=H::new();
    let mut fixed=H::new();
    for a in words(n,n) {
        let comm:Vec<_>=ps.iter().filter(|p| (0..n).all(|x|
            p[a[x]]==a[p[x]]
        )).collect();
        for o in &obs {
            let mut s=0;
            let mut f=0;
            for p in &comm {
                if (0..n).all(|x| o[x]==o[p[x]]) { f=add(f,1); }
                for q in &qs {
                    if (0..n).all(|x| q[o[x]]==o[p[x]]) { s=add(s,1); }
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
    let mut sum=0;
    let mut row=|n:N,m:N,t:N,c:N,hh:&[(N,N)],d:N,ff:&[(N,N)]| {
        let (h,f)=unary(n,m);
        check(&h,mul(fact(n),fact(m)),t,c,hh);
        check(&f,fact(n),t,d,ff);
        sum=add(sum,tuple(&h,mul(fact(n),fact(m))).0);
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
    let a=&[(1,144),(2,84),(3,8),(4,12),(6,4),(8,3),(24,1)];
    row(4,1,256,19,a,19,a);
    row(4,2,4096,114,&[(1,3120),(2,840),(3,32),(4,60),(6,24),(8,18),(24,2)],
                 218,&[(1,3264),(2,720),(3,32),(4,48),(6,24),(8,6),(24,2)]);
    row(4,3,20736,190,&[(1,16272),(2,3744),(3,48),(4,504),(6,72),(8,72),
                         (12,12),(16,9),(48,3)],
                 1005,&[(1,18000),(2,2484),(3,72),(4,108),(6,60),(8,9),(24,3)]);
    assert_eq!(sum,26122);
}
#[test]
fn controls() {
    assert!(difference(1,1,true).is_empty());
    let (h,f)=unary(1,3);
    assert_ne!(h,f);
    // A nonsymmetric zero relation cannot occur.
    let bad=[true,true,false,true];
    assert!(!parts(2).iter().any(|p| (0..2).all(|i|
        (0..2).all(|j| bad[pos(2,i,j)]==(p[i]==p[j]))
    )));
}
