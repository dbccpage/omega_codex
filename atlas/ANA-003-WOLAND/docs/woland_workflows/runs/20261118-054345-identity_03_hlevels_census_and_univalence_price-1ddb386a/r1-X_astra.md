**Proposed verdict: UNKNOWN for `claim_v1`, with no narrowing.** The mathematical obstruction is to host-`Eq` surjectivity at a nonrigid presentation, not to v1. The files below are a candidate proof and census for the full claim. They have not been run here. In particular, there is neither a successful axiom audit nor evidence of a forbidden axiom in the revised file.

**Exact statement.** Compare bundled small `DiffObs` presentations using all `PresIso` records, with a witnessed 2-path comparing both forward maps pointwise. For every bundle \(A\), `IsSetPres A` holds iff its only automorphism is `refl`; this property is invariant under `WPath`. The one-point, one-readout bundle has this property, while the xor and off-image bundles do not. For every \(A,B\), identification by `WPath` is in two-sided, operation-preserving bijection with `PresIso A.obs B.obs`; at xor there are exactly the identity and negation paths. Identification by bundled host `Eq` maps injectively to `WPath` and is surjective **on loops at \(A\)** iff `IsSetPres A`. This last equivalence holds pointwise on every class; class-wide surjectivity therefore requires diagonal rigidity.

The finite part is the set of rows in `difference_tables` and `unary_tables` below. In each action, a row with literals \(T,C,H\) specifies the exact requested tuple
\[
   (T,\ H(1),\ T-H(1),\ C,\ \max\{s:H(s)>0\}),
\]
where \(H\) counts **labelled presentations**, and a missing coefficient is zero. The groups are \(S_n\times S_m\) for difference tables and for the first unary histogram, and \(S_n\times\{1\}\) for the second unary histogram. Only the \((4,3)\) difference row restricts `Zero` to a nonempty proper subset. For clarity, the proposed difference tuples beyond the eight parity rows are:

| Cell | Total | Set | Non-set | Classes | Max |
|---|---:|---:|---:|---:|---:|
| \((3,3)\) | 21,870 | 19,872 | 1,998 | 673 | 12 |
| \((4,1)\) | 1 | 0 | 1 | 1 | 24 |
| \((4,2)\) | 65,566 | 58,464 | 7,102 | 1,545 | 24 |
| \((4,3)\), proper zero | 246,195 | 213,264 | 32,931 | 1,998 | 48 |

**Proof.** A two-sided bijection's inverse is determined by its forward map: if \(g,g'\) invert \(f\), then \(g(y)=g(f(g'(y)))=g'(y)\). Function extensionality and proof irrelevance for the laws now give equality of bijection records. Applied to carrier and readout separately, this proves that a `WPath2` gives record equality. Conversely, substitution along record equality gives a `WPath2`. Comparing each loop with `refl` proves the rigidity equivalence. Conjugating a loop by a witnessed isomorphism and cancelling the two component bijections transports rigidity; using the inverse transports it back.

Both forward maps are unique for the unit bundle. For xor, there is a useful fixture-independent argument. **For any** `DiffObs Bool Bool`, two automorphisms with equal forward carrier maps must agree on the readout \(\delta(\mathrm{false},\mathrm{false})\), by delta transport. Two permutations of `Bool` agreeing at one point are equal. Thus the carrier map determines the whole automorphism, and there are at most two. Any specified nonidentity automorphism supplies the second one. For the off-image conclusion one need not assume a particular predicate on unused readouts: on `Unit` with four readouts, three values are unused. Rigidity would forbid a swap of any two of them having equivalent zero predicates. It is contradictory for three propositions to be pairwise inequivalent: if the first holds, the other two must both be false; if the second holds, the same argument applies; ruling out both makes the first two equivalent. This proves the negative without selecting truth values for arbitrary predicates.

The witnessed bijection has identity functions in both directions because `WPath` is **defined** to be `PresIso` with its operations. This is not univalence for an independently given path type. For host equality, every proof of \(A=A\) equals `rfl`, whose image is `refl`. Injectivity follows from proof irrelevance even for unequal endpoints. Surjectivity on loops is consequently equivalent to rigidity, and quantifying the diagonal result gives the stated class implication, not its converse for different endpoints.

For the difference census, a lawful table determines a unique equivalence partition by \(i\sim j\) iff `Zero(delta(i,j))`. Once that partition and zero subset are fixed, each ordered pair within a block independently takes a zero value, and each pair outside takes a nonzero value. Naming blocks in order of first occurrence enumerates each partition once. The Rust file also checks coverage **without using that partition generator for the expected size**: it counts reflexive symmetric binary relations by their upper triangles, tests transitivity, and, for a relation with \(w\) true entries, sums
\[
   \binom mz z^w(m-z)^{n^2-w}
\]
over the allowed zero sizes \(z\). Lawfulness, range checks, and duplicate refusal for the emitted labelled tables make equality with this independent size a coverage test on every cell. The negative controls test membership in the actual census output. As a separate check on the \((4,2)\) class count, a singleton zero set gives five partition shapes. For the all-zero subset, Burnside counting on binary \(4\times4\) tables, allowing readout complementation, gives \((65536+6144+1536+512+192)/48=1540\) classes, hence \(1545\) in all.

For unary presentations the two words range independently over all \(n^n m^n\) labelled inputs. The equations tested are \(p a(i)=a(p i)\) and \(q o(i)=o(p i)\); fixing the readout means \(q=1\), not deleting the observation equation. In each census the stabilizer order \(s\) gives orbit size \(g/s\) for group order \(g\). Hence \(C=\sum_s H(s)/(g/s)\), with exact divisions tested bin by bin. Both unary actions count the same 26,122 inputs.

```rust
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
```

**Lean correspondence.** The standalone file uses the two inverse laws of `Bij`, the three zero-relation laws of `DiffObs`, and the two forward transport laws of `PresIso`. The intended field correspondence with DER-130 is by those data and laws, not by identifying a record with its induced `mapPair`. For DER-701's named xor loop, the general specialization is `bool_two xorObs negIso negIso_ne_refl`; the local concrete specialization also constructs both loops. The DER-700 off-image specialization of `unitFour_not_set` requires only the stated types, not that its `Zero` is definitionally the local example's predicate. These give a transfer argument under the stated interfaces. They are not an import check against repository declarations.

```lean
namespace I3

structure Bij (X Y : Type) where
  fwd : X → Y
  bwd : Y → X
  fwd_bwd : ∀ y, fwd (bwd y) = y
  bwd_fwd : ∀ x, bwd (fwd x) = x

namespace Bij

def refl (X : Type) : Bij X X := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def symm (e : Bij X Y) : Bij Y X := ⟨e.bwd, e.fwd, e.bwd_fwd, e.fwd_bwd⟩

def trans (e : Bij X Y) (f : Bij Y Z) : Bij X Z where
  fwd x := f.fwd (e.fwd x)
  bwd z := e.bwd (f.bwd z)
  fwd_bwd z := (congrArg f.fwd (e.fwd_bwd (f.bwd z))).trans (f.fwd_bwd z)
  bwd_fwd x := (congrArg e.bwd (f.bwd_fwd (e.fwd x))).trans (e.bwd_fwd x)

theorem injF (e : Bij X Y) {x y : X} (h : e.fwd x = e.fwd y) : x = y :=
  (e.bwd_fwd x).symm.trans ((congrArg e.bwd h).trans (e.bwd_fwd y))

theorem extF {e f : Bij X Y} (h : e.fwd = f.fwd) : e = f := by
  cases e with
  | mk a b t s =>
    cases f with
    | mk c d u v =>
      change a = c at h
      subst c
      have k : b = d := funext fun y =>
        (congrArg b (u y)).symm.trans (s (d y))
      subst d
      rfl

end Bij

structure DiffObs (X R : Type) where
  delta : X → X → R
  Zero : R → Prop
  zero_refl : ∀ x, Zero (delta x x)
  zero_symm : ∀ x y, Zero (delta x y) → Zero (delta y x)
  zero_trans : ∀ x y z, Zero (delta x y) → Zero (delta y z) → Zero (delta x z)

structure PresIso (P : DiffObs X R) (Q : DiffObs Y S) where
  car : Bij X Y
  res : Bij R S
  delta_transport : ∀ x y, res.fwd (P.delta x y) = Q.delta (car.fwd x) (car.fwd y)
  zero_transport : ∀ r, P.Zero r ↔ Q.Zero (res.fwd r)

namespace PresIso

variable {X R Y S Z T : Type}
variable {P : DiffObs X R} {Q : DiffObs Y S} {U : DiffObs Z T}

def refl (D : DiffObs X R) : PresIso D D :=
  ⟨Bij.refl X, Bij.refl R, fun _ _ => rfl, fun _ => Iff.rfl⟩

def trans (k : PresIso P Q) (l : PresIso Q U) : PresIso P U where
  car := k.car.trans l.car
  res := k.res.trans l.res
  delta_transport x y :=
    (congrArg l.res.fwd (k.delta_transport x y)).trans
      (l.delta_transport (k.car.fwd x) (k.car.fwd y))
  zero_transport r := (k.zero_transport r).trans (l.zero_transport (k.res.fwd r))

def symm (k : PresIso P Q) : PresIso Q P where
  car := k.car.symm
  res := k.res.symm
  delta_transport x y := by
    change k.res.bwd (Q.delta x y) = P.delta (k.car.bwd x) (k.car.bwd y)
    have h := congrArg k.res.bwd (k.delta_transport (k.car.bwd x) (k.car.bwd y))
    simpa only [k.res.bwd_fwd, k.car.fwd_bwd] using h.symm
  zero_transport r := by
    change Q.Zero r ↔ P.Zero (k.res.bwd r)
    simpa only [k.res.fwd_bwd] using (k.zero_transport (k.res.bwd r)).symm

theorem extF {k l : PresIso P Q} (a : k.car.fwd = l.car.fwd)
    (b : k.res.fwd = l.res.fwd) : k = l := by
  have ec := Bij.extF a
  have er := Bij.extF b
  cases k with
  | mk c r t z =>
    cases l with
    | mk d s u w =>
      change c = d at ec
      change r = s at er
      subst d
      subst s
      rfl

end PresIso

structure Pres where
  X : Type
  R : Type
  obs : DiffObs X R

abbrev WPath (A B : Pres) := PresIso A.obs B.obs

structure WPath2 {A B : Pres} (k l : WPath A B) : Type where
  car_htpy : ∀ x, k.car.fwd x = l.car.fwd x
  res_htpy : ∀ r, k.res.fwd r = l.res.fwd r

theorem w2_eq {A B : Pres} {k l : WPath A B}
    (t : WPath2 (A := A) (B := B) k l) : k = l :=
  PresIso.extF (funext t.car_htpy) (funext t.res_htpy)

def eq_w2 {A B : Pres} {k l : WPath A B} (e : k = l) :
    WPath2 (A := A) (B := B) k l := by
  cases e
  exact ⟨fun _ => rfl, fun _ => rfl⟩

def IsPropPath (A B : Pres) : Prop :=
  ∀ k l : WPath A B, Nonempty (WPath2 (A := A) (B := B) k l)

def IsSetPres (A : Pres) : Prop := IsPropPath A A

theorem isSetPres_iff_aut_trivial (A : Pres) :
    IsSetPres A ↔ ∀ k : PresIso A.obs A.obs, k = PresIso.refl A.obs := by
  constructor
  · intro h k
    obtain ⟨t⟩ := h k (PresIso.refl A.obs)
    exact w2_eq (A := A) (B := A) t
  · intro h k l
    exact ⟨eq_w2 (A := A) (B := A) ((h k).trans (h l).symm)⟩

theorem along {A B : Pres} (p : WPath A B) (s : IsSetPres A) : IsSetPres B := by
  apply (isSetPres_iff_aut_trivial B).mpr
  intro l
  have e := (isSetPres_iff_aut_trivial A).mp s ((p.trans l).trans p.symm)
  apply PresIso.extF
  · funext y
    have h := congrArg (fun k : WPath A A => p.car.fwd (k.car.fwd (p.car.bwd y))) e
    change p.car.fwd (p.car.bwd (l.car.fwd (p.car.fwd (p.car.bwd y)))) =
      p.car.fwd (p.car.bwd y) at h
    simpa only [p.car.fwd_bwd] using h
  · funext y
    have h := congrArg (fun k : WPath A A => p.res.fwd (k.res.fwd (p.res.bwd y))) e
    change p.res.fwd (p.res.bwd (l.res.fwd (p.res.fwd (p.res.bwd y)))) =
      p.res.fwd (p.res.bwd y) at h
    simpa only [p.res.fwd_bwd] using h

theorem isSetPres_invariant {A B : Pres} (p : WPath A B) :
    IsSetPres A ↔ IsSetPres B :=
  ⟨along (A := A) (B := B) p, along (A := B) (B := A) p.symm⟩

def one : Pres :=
  ⟨Unit, Unit, ⟨fun _ _ => (), fun _ => True, fun _ => True.intro,
    fun _ _ h => h, fun _ _ _ h _ => h⟩⟩

theorem one_set : IsSetPres one := by
  apply (isSetPres_iff_aut_trivial one).mpr
  intro k
  apply PresIso.extF
  · funext x
    exact Subsingleton.elim (_ : Unit) _
  · funext r
    exact Subsingleton.elim (_ : Unit) _

theorem bool_forms (e : Bij Bool Bool) : e.fwd = id ∨ e.fwd = Bool.not := by
  cases a : e.fwd false with
  | false =>
    cases b : e.fwd true with
    | false =>
      have t : false = true := e.injF (a.trans b.symm)
      cases t
    | true =>
      left
      funext x
      cases x
      · exact a
      · exact b
  | true =>
    cases b : e.fwd true with
    | false =>
      right
      funext x
      cases x
      · exact a
      · exact b
    | true =>
      have t : false = true := e.injF (a.trans b.symm)
      cases t

theorem bool_agree (e f : Bij Bool Bool) (t : Bool) (h : e.fwd t = f.fwd t) :
    e.fwd = f.fwd := by
  rcases bool_forms e with u | u <;> rcases bool_forms f with v | v
  · exact u.trans v.symm
  · rw [u,v] at h
    cases t <;> cases h
  · rw [u,v] at h
    cases t <;> cases h
  · exact u.trans v.symm

theorem bool_car_det {P : DiffObs Bool Bool} {k l : PresIso P P}
    (h : k.car.fwd = l.car.fwd) : k = l := by
  apply PresIso.extF h
  apply bool_agree k.res l.res (P.delta false false)
  exact (k.delta_transport false false).trans
    ((congrArg (fun f : Bool → Bool => P.delta (f false) (f false)) h).trans
      (l.delta_transport false false).symm)

theorem bool_two (P : DiffObs Bool Bool) (n : PresIso P P)
    (hn : n ≠ PresIso.refl P) (k : PresIso P P) :
    k = PresIso.refl P ∨ k = n := by
  rcases bool_forms k.car with a | a
  · exact Or.inl (bool_car_det (l := PresIso.refl P) a)
  · rcases bool_forms n.car with b | b
    · exact False.elim (hn (bool_car_det (l := PresIso.refl P) b))
    · exact Or.inr (bool_car_det (a.trans b.symm))

def xd : Bool → Bool → Bool
  | false, y => y
  | true, false => true
  | true, true => false

def xorObs : DiffObs Bool Bool where
  delta := xd
  Zero r := r = false
  zero_refl x := by cases x <;> rfl
  zero_symm x y := by cases x <;> cases y <;> decide
  zero_trans x y z := by cases x <;> cases y <;> cases z <;> decide

def xorPres : Pres := ⟨Bool, Bool, xorObs⟩
def idPath (A : Pres) : WPath A A := PresIso.refl A.obs

def negIso : WPath xorPres xorPres where
  car := ⟨Bool.not, Bool.not, fun x => by cases x <;> rfl,
    fun x => by cases x <;> rfl⟩
  res := Bij.refl Bool
  delta_transport x y := by cases x <;> cases y <;> rfl
  zero_transport _ := Iff.rfl

theorem neg_ne_id : negIso ≠ idPath xorPres := by
  intro e
  have h := congrArg (fun k : WPath xorPres xorPres => k.car.fwd false) e
  change true = false at h
  cases h

theorem xor_complete (k : WPath xorPres xorPres) :
    k = PresIso.refl xorObs ∨ k = negIso :=
  bool_two xorObs negIso neg_ne_id k

theorem xor_not_set : ¬ IsSetPres xorPres :=
  fun s => neg_ne_id ((isSetPres_iff_aut_trivial xorPres).mp s negIso)

abbrev Four := Bool × Bool
def swapAt (a b x : Four) := if x = a then b else if x = b then a else x

theorem swap_twice (a b : Four) (ab : a ≠ b) (x : Four) :
    swapAt a b (swapAt a b x) = x := by
  have ba : b ≠ a := fun e => ab e.symm
  by_cases u : x = a
  · subst x
    simp [swapAt,ba]
  · by_cases v : x = b
    · subst x
      simp [swapAt,ba]
    · simp [swapAt,u,v]

theorem no_swap (P : DiffObs Unit Four) (s : IsSetPres ⟨Unit,Four,P⟩)
    (a b : Four) (ab : a ≠ b) (da : P.delta () () ≠ a) (db : P.delta () () ≠ b)
    (hz : P.Zero a ↔ P.Zero b) : False := by
  let k : PresIso P P := {
    car := Bij.refl Unit
    res := ⟨swapAt a b, swapAt a b, swap_twice a b ab, swap_twice a b ab⟩
    delta_transport := by
      intro x y
      cases x
      cases y
      change swapAt a b (P.delta () ()) = P.delta () ()
      simp [swapAt,da,db]
    zero_transport := by
      intro x
      change P.Zero x ↔ P.Zero (swapAt a b x)
      by_cases u : x = a
      · subst x
        simpa [swapAt] using hz
      · by_cases v : x = b
        · subst x
          simpa [swapAt,u] using hz.symm
        · simp [swapAt,u,v]
  }
  have e := (isSetPres_iff_aut_trivial ⟨Unit,Four,P⟩).mp s k
  have f := congrArg (fun w : PresIso P P => w.res.fwd a) e
  change swapAt a b a = a at f
  exact ab (by simpa [swapAt] using f.symm)

theorem no_three {p q r : Prop} (a : ¬ (p ↔ q))
    (b : ¬ (p ↔ r)) (c : ¬ (q ↔ r)) : False := by
  have np : ¬p := by
    intro hp
    have nq : ¬q := fun hq => a ⟨fun _ => hq, fun _ => hp⟩
    have nr : ¬r := fun hr => b ⟨fun _ => hr, fun _ => hp⟩
    exact c ⟨fun hq => (nq hq).elim, fun hr => (nr hr).elim⟩
  have nq : ¬q := by
    intro hq
    have nr : ¬r := fun hr => c ⟨fun _ => hr, fun _ => hq⟩
    exact b ⟨fun hp => (np hp).elim, fun hr => (nr hr).elim⟩
  exact a ⟨fun hp => (np hp).elim, fun hq => (nq hq).elim⟩

theorem unitFour_not_set (P : DiffObs Unit Four) : ¬ IsSetPres ⟨Unit,Four,P⟩ := by
  intro s
  have aux (d : Four) : ∃ a b c : Four,
      d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    obtain ⟨i,j⟩ := d
    refine ⟨(!i,j),(i,!j),(!i,!j),?_⟩
    cases i <;> cases j <;> decide
  obtain ⟨a,b,c,da,db,dc,ab,ac,bc⟩ := aux (P.delta () ())
  exact no_three (no_swap P s a b ab da db) (no_swap P s a c ac da dc)
                 (no_swap P s b c bc db dc)

def offImageObs : DiffObs Unit Four :=
  ⟨fun _ _ => (false,false), fun r => r = (false,false), fun _ => rfl,
   fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

theorem offImage_not_set : ¬ IsSetPres ⟨Unit,Bool × Bool,offImageObs⟩ :=
  unitFour_not_set offImageObs

def wBij (A B : Pres) : Bij (WPath A B) (PresIso A.obs B.obs) :=
  ⟨id, id, fun _ => rfl, fun _ => rfl⟩

theorem wBij_id (A : Pres) : (wBij A A).fwd (idPath A) = PresIso.refl A.obs := rfl

theorem wBij_trans {A B C : Pres} (k : WPath A B) (l : WPath B C) :
    (wBij A C).fwd (k.trans l) = ((wBij A B).fwd k).trans ((wBij B C).fwd l) := rfl

theorem wBij_symm {A B : Pres} (k : WPath A B) :
    (wBij B A).fwd k.symm = ((wBij A B).fwd k).symm := rfl

def bundledOfEq {A B : Pres} (h : A = B) : WPath A B := by
  cases h
  exact PresIso.refl A.obs

def HostEqUnivalentAt (A B : Pres) : Prop :=
  ∀ k : WPath A B, ∃ h : A = B, bundledOfEq h = k

def HostEqUnivalenceOnClass (C : Pres → Prop) : Prop :=
  ∀ A B, C A → C B → HostEqUnivalentAt A B

theorem bundled_rfl (A : Pres) :
    bundledOfEq (rfl : A = A) = PresIso.refl A.obs := rfl

theorem bundled_injective {A B : Pres} {p q : A = B}
    (_ : bundledOfEq p = bundledOfEq q) : p = q := rfl

theorem bundled_self {A : Pres} (p : A = A) :
    bundledOfEq p = PresIso.refl A.obs := by
  have e : p = (rfl : A = A) := rfl
  exact (congrArg (fun h : A = A => bundledOfEq h) e).trans (bundled_rfl A)

theorem host_self_iff (A : Pres) : HostEqUnivalentAt A A ↔ IsSetPres A := by
  constructor
  · intro h
    apply (isSetPres_iff_aut_trivial A).mpr
    intro k
    obtain ⟨p,e⟩ := h k
    exact e.symm.trans (bundled_self p)
  · intro s k
    exact ⟨rfl,(bundled_rfl A).trans (((isSetPres_iff_aut_trivial A).mp s k).symm)⟩

theorem xor_not_host : ¬ HostEqUnivalentAt xorPres xorPres :=
  fun h => xor_not_set ((host_self_iff xorPres).mp h)

theorem class_self_iff (C : Pres → Prop) :
    (∀ A, C A → HostEqUnivalentAt A A) ↔ (∀ A, C A → IsSetPres A) :=
  ⟨fun h A c => (host_self_iff A).mp (h A c),
   fun h A c => (host_self_iff A).mpr (h A c)⟩

theorem class_rigid {C : Pres → Prop} (h : HostEqUnivalenceOnClass C) :
    ∀ A, C A → IsSetPres A :=
  (class_self_iff C).mp fun A c => h A A c c

end I3
```

**Terms and retirement analysis.** The proposed OWE-350 disposition is `NEEDED DER-14302` **for the host-path demand on non-set presentations**. `WPath` needs zero extra terms beyond `S0_lean_core_host` for its bijection. Quotient equality keeps existence, not the particular automorphism. If host paths themselves must represent both xor loops, they cannot satisfy UIP there, and the host must also supply the path–isomorphism correspondence. Failure of UIP alone does not supply it. Postulating surjectivity for unchanged Lean `Eq` at xor would instead contradict `xor_not_host`.

**Evidence still needed.** Replay the Rust file on the stated finite rows, elaborate the Lean file in 4.33.0 core, and audit the selected declarations for at most `propext` and `Quot.sound`. Independently compare their statements, fixture specializations, and finite actions with v1. Neither the cited earlier results nor a future successful replay alone performs that comparison. No repository change or actual retirement is asserted.

**statement500:** Witnessed self-paths are proposition-like iff the only automorphism is identity. WPath retains every isomorphism, including exactly two xor loops. Host Eq maps injectively to WPath and covers its loops iff the bundle is rigid. The finite census counts labelled lawful difference tables and unary presentations by stabilizer order under the specified actions.

```json
{
  "verdict": "UNKNOWN",
  "claim_version": "v1",
  "narrowing": null,
  "scope": "All bundled small DiffObs presentations with WPath = PresIso and componentwise Type-valued WPath2; diagonal host-Eq criterion and necessary class condition. Labelled difference census for 1<=n,m<=3, (4,1), (4,2), and proper-zero (4,3). Labelled unary census for 1<=n<=4, 1<=m<=3 under full and readout-fixing permutation actions.",
  "counterexample": null,
  "lean_theorems": [
    "I3.Bij.extF",
    "I3.PresIso.extF",
    "I3.WPath",
    "I3.WPath2",
    "I3.IsPropPath",
    "I3.IsSetPres",
    "I3.w2_eq",
    "I3.eq_w2",
    "I3.isSetPres_iff_aut_trivial",
    "I3.along",
    "I3.isSetPres_invariant",
    "I3.one_set",
    "I3.bool_car_det",
    "I3.bool_two",
    "I3.neg_ne_id",
    "I3.xor_complete",
    "I3.xor_not_set",
    "I3.unitFour_not_set",
    "I3.offImage_not_set",
    "I3.wBij",
    "I3.wBij_id",
    "I3.wBij_trans",
    "I3.wBij_symm",
    "I3.bundledOfEq",
    "I3.HostEqUnivalentAt",
    "I3.HostEqUnivalenceOnClass",
    "I3.bundled_rfl",
    "I3.bundled_injective",
    "I3.bundled_self",
    "I3.host_self_iff",
    "I3.xor_not_host",
    "I3.class_self_iff",
    "I3.class_rigid"
  ],
  "terms": [
    "S0_lean_core_host; zero additional host terms for the chosen witnessed identification family",
    "Lean 4.33.0 core; selected axiom dependencies required to be within propext and Quot.sound",
    "Proposed OWE-350 disposition: NEEDED DER-14302 for host paths representing distinct automorphisms on non-set presentations; requires non-UIP there and a path-isomorphism correspondence, not an extra axiom of surjectivity for unchanged Lean Eq",
    "Labelled histograms; exact orbit counts for the specified finite groups and no extrapolation"
  ],
  "blockers": [
    "Revised Rust tests have not been executed.",
    "Revised Lean file has not been elaborated in Lean 4.33.0 or successfully audited for the selected axiom bound.",
    "Independent v1 correspondence review, including repository interfaces, fixture specializations, and finite census actions, remains outstanding."
  ],
  "statement500": "Witnessed self-paths are proposition-like iff the only automorphism is identity. WPath retains every isomorphism, including exactly two xor loops. Host Eq maps injectively to WPath and covers its loops iff the bundle is rigid. The finite census counts labelled lawful difference tables and unary presentations by stabilizer order under the specified actions."
}
```