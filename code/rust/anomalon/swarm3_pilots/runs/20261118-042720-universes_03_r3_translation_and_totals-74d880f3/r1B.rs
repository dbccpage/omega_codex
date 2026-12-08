type N = usize;
type P = (N,N);
type A = (N,N,N);
type C = [N;4];

fn inc(a:N,b:N)->N { a.checked_add(b).expect("add overflow") }
fn sub(a:N,b:N)->N { a.checked_sub(b).expect("sub underflow") }
fn mul(a:N,b:N)->N { a.checked_mul(b).expect("mul overflow") }

fn walk(mut x:N, w:&[N])->N {
    let table = [[1,2],[3,3],[2,3],[3,3],[4,2]];
    for &a in w { x=table[x][a]; }
    x
}
fn words(k:N)->Vec<Vec<N>> {
    let mut all=vec![vec![]];
    let mut level=vec![vec![]];
    for _ in 0..k {
        let mut next=Vec::new();
        for w in level {
            for a in 0..2 {
                let mut z=w.clone(); z.push(a); next.push(z);
            }
        }
        all.extend(next.iter().cloned()); level=next;
    }
    all
}
fn append(x:&[N],w:&[N])->Vec<N> {
    let mut y=x.to_vec();
    for &e in w { y.push(e); }
    y
}
#[test]
fn translations() {
    let a=[0,1]; let b=[1,0,1];
    let mu=[0,1,1,2,0]; let core=[0,1,2,3,0];
    for x in 0..5 {
        for e in 0..2 {
            let y=walk(x,&[e]);
            assert!(mu[x]<=mu[y] && (mu[x]!=mu[y] || core[x]==core[y]));
        }
    }
    assert_eq!((a.len(),b.len()),(2,3));
    assert_eq!((core[walk(0,&a[..1])],core[walk(0,&b[..1])]),(1,2));
    assert_eq!(core[4],core[0]);
    assert_eq!((core[walk(4,&a)],core[walk(4,&b)]),(2,3));
    for x in [0,3] {
        for k in 0..=4 {
            let expected=if k==0 {x} else {3};
            assert_eq!(walk(x,&a.repeat(k)),expected);
            assert_eq!(walk(x,&b.repeat(k)),expected);
        }
    }
    let ws=words(4);
    assert_eq!(ws.len(),31);
    for x in &ws { for u in &ws { for v in &ws {
        assert_eq!(append(x,u)==append(x,v),u==v);
    }}}
    assert_ne!(append(&[],&[0]),append(&[0],&[0]));
}

// Stack storage includes room for successors outside the box.
#[derive(Copy,Clone)]
struct Row<T:Copy,const K:usize> { a:[T;K], k:N }
impl<T:Copy+Default+Eq,const K:usize> Row<T,K> {
    fn empty()->Self { Self{a:[T::default();K],k:0} }
    fn items(&self)->&[T] { &self.a[..self.k] }
    fn cons(mut self,x:T)->Self {
        let j=inc(self.k,1); assert!(j<=K);
        self.a.copy_within(0..self.k,1);
        self.a[0]=x; self.k=j; self
    }
    fn del(mut self,x:T)->Self {
        let i=self.items().iter().position(|&y|y==x).expect("missing");
        self.a.copy_within(inc(i,1)..self.k,i);
        self.k=sub(self.k,1); self
    }
    fn map(mut self, f:impl Fn(T)->T)->Self {
        for x in &mut self.a[..self.k] { *x=f(*x); } self
    }
}
fn rows<T:Copy+Default+Eq,const K:usize>(alpha:&[T],depth:N)->Vec<Row<T,K>> {
    let mut all=vec![Row::empty()];
    let mut layer=all.clone();
    for _ in 0..depth {
        let mut next=Vec::new();
        for w in layer { for &a in alpha { next.push(w.cons(a)); } }
        all.extend_from_slice(&next); layer=next;
    }
    all
}
#[derive(Copy,Clone)]
struct St { n:N, a:Row<A,4>, l:Row<P,3> }
fn read(x:St)->C {
    let mut t=[x.n,0,0,x.l.k];
    for &(q,_,_) in x.a.items() {
        let i=inc(1,q); t[i]=inc(t[i],1);
    }
    assert_eq!(inc(inc(inc(t[0],t[1]),t[2]),mul(2,t[3])),
               inc(inc(x.n,x.a.k),mul(2,x.l.k)));
    assert_eq!(inc(inc(t[1],t[2]),t[3]),inc(x.a.k,x.l.k));
    t
}
fn related([n,r,s,l]:C,t:C)->bool {
    t==[inc(n,1),r,s,l] || t==[n,inc(r,1),s,l] ||
    t==[n,r,inc(s,1),l] ||
    (r!=0 && t==[n,sub(r,1),s,inc(l,1)]) ||
    (s!=0 && t==[n,r,sub(s,1),inc(l,1)]) ||
    (l!=0 && (t==[n,inc(r,1),s,sub(l,1)] || t==[n,r,inc(s,1),sub(l,1)])) ||
    (n!=0 && t==[sub(n,1),r,s,l])
}
fn verify(src:C,y:St) {
    let mut t=read(y);
    assert!(related(src,t));
    t[0]=inc(src[0],2);
    assert!(!related(src,t));
}
fn ident(x:St,f:impl Fn(N)->N)->St {
    St{n:sub(x.n,1),a:x.a.map(|(q,i,j)|(q,f(i),f(j))),
       l:x.l.map(|(i,j)|(f(i),f(j)))}
}
#[test]
fn records() {
    let mut atoms=Vec::new(); let mut pairs=Vec::new();
    for i in 0..3 { for j in 0..3 {
        pairs.push((i,j)); for q in 0..2 {atoms.push((q,i,j));}
    }}
    let aa=rows::<A,4>(&atoms,3);
    let ll=rows::<P,3>(&pairs,2);
    assert_eq!((aa.len(),ll.len()),(6175,91));
    let mut hits=[0;5];
    for n in 0..=3 { for &a in &aa { for &l in &ll {
        let x=St{n,a,l}; let src=read(x);
        let mut see=|i:usize,y:St| { verify(src,y); hits[i]=inc(hits[i],1); };
        see(0,St{n:inc(n,1),..x});
        for &b in &atoms {
            if b.1<n && b.2<n {see(1,St{a:a.cons(b),..x});}
        }
        for &b in a.items() {
            see(2,St{a:a.del(b),l:l.cons((b.1,b.2)),..x});
        }
        for &p in l.items() { for q in 0..2 {
            see(3,St{a:a.cons((q,p.0,p.1)),l:l.del(p),..x});
        }}
        for u in 0..n { for v in 0..n { if u!=v {
            let symbolic=ident(x,|w|w);
            see(4,symbolic);
            // Merge v into u, then close the gap at v for valid indices.
            let compact=|w:N| {
                let j=if w==v {u} else {w};
                if j<n && v<j {sub(j,1)} else {j}
            };
            verify(src,ident(x,compact));
        }}}
    }}}
    assert_eq!(hits,[2247700,15733900,6610968,8447400,4495400]);
    assert!(related([1,0,0,0],[0,0,0,0]));
    assert!(!related([0,0,0,0],[0,0,0,0]));
}
