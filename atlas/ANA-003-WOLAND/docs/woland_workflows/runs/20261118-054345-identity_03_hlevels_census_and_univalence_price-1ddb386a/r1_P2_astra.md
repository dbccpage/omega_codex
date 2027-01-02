I propose **ESTABLISHED for v1**, with the host price understood as a necessity, not as a consistent surjectivity axiom one can add to Lean's `Eq`.

**Exact statement.** Use all `PresIso` records as arrows, and compare them by pointwise equality on **both** forward maps. Then the loop type at \(A\) is proposition-like in the specified witnessed sense iff its only element is `refl`. This condition is invariant under every arrow. Identification by `WPath` gives the identity bijection onto the arrow type, with its three groupoid operations unchanged. Identification by bundled host equality surjects onto the loop type exactly at the rigid objects. The finite part of my statement is the pair of labelled-presentation censuses encoded by the literals in `difference_tables` and `unary_tables` below: in each row, total \(T\), class count \(C\), and histogram \(H\) specify the requested tuple exactly as
\[
 (T,\ H(1),\ T-H(1),\ C,\ \max(\operatorname{supp}H)),
\]
with missing coefficients zero. The last difference row restricts `Zero` to a nonempty proper subset; the other difference rows have no such restriction. Neither census extrapolates beyond its rows.

**Proof.** In a two-sided bijection, the inverse is determined by the forward map: apply the first inverse to the forward-after-inverse equation for the second. Function extensionality, then proof irrelevance for the laws, give record equality. Applying this twice gives the corresponding result for `PresIso`. Consequently a 2-path gives equality, and equality supplies a 2-path. Comparing all loops with `refl` now gives the rigidity criterion. For invariance, pull a loop back by conjugation, use rigidity, and apply the forward bijections to the resulting two component equations.

At the one-point/one-readout object both forward maps are unique. At the xor object the images of the two carrier points must differ. Each of their two possible orderings determines *all* readout images by delta transport at `(false,r)`; the resulting records are identity and carrier negation. At the one-point/four-readout object the three unused values obstruct rigidity. Indeed two unused values with equivalent zero predicates can be interchanged. Even without deciding the predicates, it is contradictory that all three pairs of predicates are inequivalent. The Lean proof gives the negative for **any** observation on those types.

The witnessed bijection does not extract data from an existence proposition: its two functions are identity functions. In contrast, every host equality proof from \(A\) to itself equals `rfl`, so its arrow is `refl`. This also explains why injectivity of the host map is not evidence of surjectivity. Objectwise application gives the class criterion for **self**-identifications; no converse about equality between *different* rigid bundles is needed.

For the difference census, a lawful table determines a unique partition by `Zero(delta(x,y))`. Conversely, for a partition and a zero subset, the allowed entries are independently the zero values inside blocks and the complementary values outside. The restricted-growth enumeration names each partition once, in order of first occurrence of its blocks. Thus it counts actual tables, without multiplying them by a number of block namings. A relabelling stabilizes a table exactly when it preserves the zero subset and intertwines every entry. For the unary census the two intertwining tests are commutation with `act` and transport of `observe`; restricting the readout permutation to identity gives the second action. In both censuses, a labelled object with stabilizer size \(s\) lies in an orbit of size \(g/s\), where \(g\) is the order of the chosen group. Thus each coefficient \(H(s)\) contributes exactly \(H(s)/(g/s)\) classes. The test checks divisibility per coefficient.

**Finite terms and replay file.** In particular the \((3,3),(4,1),(4,2)\), and proper-zero \((4,3)\) difference tuples are respectively \((21870,19872,1998,673,12)\), \((1,0,1,1,24)\), \((65566,58464,7102,1545,24)\), and \((246195,213264,32931,1998,48)\). In the unary test each `row` takes the full histogram first, then the readout-fixing histogram. The following are proposed replay files, not a report of having run a compiler here.

```rust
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
```

**Core terms.** The standalone namespace below uses small types for the two sorts of a bundle. `unitFour_not_set` makes the off-image negative independent of the particular zero predicate used in a fixture.

```lean
namespace I3

structure Bij (X Y : Type) where
  fwd : X → Y
  bwd : Y → X
  fwd_bwd : ∀ y, fwd (bwd y) = y
  bwd_fwd : ∀ x, bwd (fwd x) = x

def Bij.refl (X : Type) : Bij X X :=
  ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def Bij.symm (p : Bij X Y) : Bij Y X :=
  ⟨p.bwd, p.fwd, p.bwd_fwd, p.fwd_bwd⟩

def Bij.trans (p : Bij X Y) (q : Bij Y Z) : Bij X Z where
  fwd x := q.fwd (p.fwd x)
  bwd z := p.bwd (q.bwd z)
  fwd_bwd z :=
    (congrArg q.fwd (p.fwd_bwd (q.bwd z))).trans (q.fwd_bwd z)
  bwd_fwd x :=
    (congrArg p.bwd (q.bwd_fwd (p.fwd x))).trans (p.bwd_fwd x)

theorem Bij.eqOfFwd {p q : Bij X Y} (h : ∀ x, p.fwd x = q.fwd x) :
    p = q := by
  cases p with
  | mk f g t s =>
    cases q with
    | mk f' g' t' s' =>
      have ef : f = f' := funext h
      cases ef
      have eg : g = g' := funext fun y =>
        (congrArg g (t' y)).symm.trans (s (g' y))
      cases eg
      rfl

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

def symm (k : PresIso P Q) : PresIso Q P where
  car := k.car.symm
  res := k.res.symm
  delta_transport x y := by
    have e := congrArg k.res.bwd (k.delta_transport (k.car.bwd x) (k.car.bwd y))
    simpa only [Bij.symm, k.car.fwd_bwd, k.res.bwd_fwd] using e.symm
  zero_transport r := by
    simpa only [Bij.symm, k.res.fwd_bwd] using (k.zero_transport (k.res.bwd r)).symm

def trans (k : PresIso P Q) (l : PresIso Q U) : PresIso P U where
  car := k.car.trans l.car
  res := k.res.trans l.res
  delta_transport x y :=
    (congrArg l.res.fwd (k.delta_transport x y)).trans (l.delta_transport _ _)
  zero_transport r := (k.zero_transport r).trans (l.zero_transport _)

theorem eqOfFwds {k l : PresIso P Q}
    (c : ∀ x, k.car.fwd x = l.car.fwd x)
    (r : ∀ x, k.res.fwd x = l.res.fwd x) : k = l := by
  cases k with
  | mk a b t z =>
    cases l with
    | mk a' b' t' z' =>
      have ea : a = a' := Bij.eqOfFwd c
      have eb : b = b' := Bij.eqOfFwd r
      cases ea
      cases eb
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

def IsPropPath (A B : Pres) : Prop :=
  ∀ k l : WPath A B, Nonempty (WPath2 (A := A) (B := B) k l)

def IsSetPres (A : Pres) : Prop := IsPropPath A A

theorem isSetPres_iff_aut_trivial (A : Pres) :
    IsSetPres A ↔ ∀ k : PresIso A.obs A.obs, k = PresIso.refl A.obs := by
  constructor
  · intro h k
    obtain ⟨v⟩ := h k (PresIso.refl _)
    exact PresIso.eqOfFwds v.car_htpy v.res_htpy
  · intro h k l
    have e := (h k).trans (h l).symm
    cases e
    exact ⟨⟨fun _ => rfl, fun _ => rfl⟩⟩

private theorem along {A B : Pres} (k : WPath A B) (h : IsSetPres A) :
    IsSetPres B := by
  apply (isSetPres_iff_aut_trivial B).mpr
  intro l
  have e := (isSetPres_iff_aut_trivial A).mp h ((k.trans l).trans k.symm)
  apply PresIso.eqOfFwds
  · intro y
    have v := congrArg (fun w : PresIso A.obs A.obs =>
      k.car.fwd (w.car.fwd (k.car.bwd y))) e
    simpa only [PresIso.trans, PresIso.refl, PresIso.symm, Bij.trans, Bij.refl,
      Bij.symm, id_eq, k.car.fwd_bwd] using v
  · intro y
    have v := congrArg (fun w : PresIso A.obs A.obs =>
      k.res.fwd (w.res.fwd (k.res.bwd y))) e
    simpa only [PresIso.trans, PresIso.refl, PresIso.symm, Bij.trans, Bij.refl,
      Bij.symm, id_eq, k.res.fwd_bwd] using v

theorem isSetPres_invariant {A B : Pres} (k : WPath A B) :
    IsSetPres A ↔ IsSetPres B :=
  ⟨along (A := A) (B := B) k, along (A := B) (B := A) k.symm⟩

def one : Pres :=
  ⟨Unit, Unit, ⟨fun _ _ => (), fun _ => True, fun _ => trivial,
    fun _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩⟩

theorem one_set : IsSetPres one :=
  (isSetPres_iff_aut_trivial one).mpr fun _ =>
    PresIso.eqOfFwds (fun _ => Subsingleton.elim (_ : Unit) _)
                     (fun _ => Subsingleton.elim (_ : Unit) _)

def xd (x y : Bool) : Bool := if x then !y else y

def xorObs : DiffObs Bool Bool where
  delta := xd
  Zero r := r = false
  zero_refl x := by cases x <;> decide
  zero_symm x y := by cases x <;> cases y <;> decide
  zero_trans x y z := by cases x <;> cases y <;> cases z <;> decide

def xorPres : Pres := ⟨Bool, Bool, xorObs⟩
def idPath (A : Pres) : WPath A A := PresIso.refl _
def negIso : WPath xorPres xorPres where
  car := ⟨Bool.not, Bool.not, fun x => by cases x <;> rfl,
    fun x => by cases x <;> rfl⟩
  res := Bij.refl _
  delta_transport x y := by cases x <;> cases y <;> rfl
  zero_transport _ := Iff.rfl

theorem neg_ne_id : negIso ≠ idPath xorPres := by
  intro h
  have e := congrArg (fun k : WPath xorPres xorPres => k.car.fwd false) h
  change true = false at e
  cases e

theorem xor_complete (k : WPath xorPres xorPres) :
    k = PresIso.refl xorObs ∨ k = negIso := by
  have diff : k.car.fwd false ≠ k.car.fwd true := by
    intro h
    have e := congrArg k.car.bwd h
    rw [k.car.bwd_fwd, k.car.bwd_fwd] at e
    cases e
  cases a : k.car.fwd false <;> cases b : k.car.fwd true
  · exact False.elim (diff (a.trans b.symm))
  · left
    apply PresIso.eqOfFwds
    · intro x
      cases x
      · exact a
      · exact b
    · intro r
      cases r <;>
        simpa [xorPres, xorObs, xd, a, b, PresIso.refl, Bij.refl] using
          (k.delta_transport false _)
  · right
    apply PresIso.eqOfFwds
    · intro x
      cases x
      · exact a
      · exact b
    · intro r
      cases r
      · have e := k.delta_transport false false
        change k.res.fwd false = xd (k.car.fwd false) (k.car.fwd false) at e
        rw [a] at e
        exact e
      · have e := k.delta_transport false true
        change k.res.fwd true = xd (k.car.fwd false) (k.car.fwd true) at e
        rw [a,b] at e
        exact e
  · exact False.elim (diff (a.trans b.symm))

theorem xor_not_set : ¬ IsSetPres xorPres :=
  fun h => neg_ne_id ((isSetPres_iff_aut_trivial xorPres).mp h negIso)

private abbrev Four := Bool × Bool
private def sw (a b x : Four) := if x = a then b else if x = b then a else x

private theorem sw2 (a b : Four) (d : a ≠ b) (x : Four) :
    sw a b (sw a b x) = x := by
  by_cases u : x = a
  · subst x
    simp [sw,d,Ne.symm d]
  · by_cases v : x = b
    · subst x
      simp [sw,d,Ne.symm d]
    · simp [sw,u,v]

private theorem noSwap (P : DiffObs Unit Four) (s : IsSetPres ⟨Unit,Four,P⟩)
    (a b : Four) (ab : a ≠ b) (da : P.delta () () ≠ a) (db : P.delta () () ≠ b)
    (hz : P.Zero a ↔ P.Zero b) : False := by
  let k : PresIso P P := {
    car := Bij.refl Unit
    res := ⟨sw a b, sw a b, sw2 a b ab, sw2 a b ab⟩
    delta_transport := by
      intro x y
      cases x
      cases y
      change sw a b (P.delta () ()) = P.delta () ()
      simp [sw,da,db]
    zero_transport := by
      intro x
      change P.Zero x ↔ P.Zero (sw a b x)
      by_cases u : x = a
      · subst x
        simpa [sw] using hz
      · by_cases v : x = b
        · subst x
          simpa [sw,u] using hz.symm
        · simp [sw,u,v]
  }
  have e := (isSetPres_iff_aut_trivial ⟨Unit,Four,P⟩).mp s k
  have f := congrArg (fun w : PresIso P P => w.res.fwd a) e
  change sw a b a = a at f
  exact ab (by simpa [sw] using f.symm)

private theorem noThree {p q r : Prop} (a : ¬ (p ↔ q))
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

theorem unitFour_not_set (P : DiffObs Unit (Bool × Bool)) :
    ¬ IsSetPres ⟨Unit,Bool × Bool,P⟩ := by
  intro s
  have four (d : Four) : ∃ a b c : Four,
      d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    obtain ⟨i,j⟩ := d
    refine ⟨(!i,j),(i,!j),(!i,!j),?_⟩
    cases i <;> cases j <;> decide
  obtain ⟨a,b,c,da,db,dc,ab,ac,bc⟩ := four (P.delta () ())
  exact noThree (noSwap P s a b ab da db) (noSwap P s a c ac da dc)
                (noSwap P s b c bc db dc)

def offImageObs : DiffObs Unit (Bool × Bool) :=
  ⟨fun _ _ => (false,false), fun r => r = (false,false), fun _ => rfl,
   fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

theorem offImage_not_set : ¬ IsSetPres ⟨Unit,Bool × Bool,offImageObs⟩ :=
  unitFour_not_set _

def wBij (A B : Pres) : Bij (WPath A B) (PresIso A.obs B.obs) := Bij.refl _

theorem wBij_id (A : Pres) : (wBij A A).fwd (idPath A) = PresIso.refl A.obs := rfl

theorem wBij_trans {A B C : Pres} (k : WPath A B) (l : WPath B C) :
    (wBij A C).fwd (k.trans l) = ((wBij A B).fwd k).trans ((wBij B C).fwd l) := rfl

theorem wBij_symm {A B : Pres} (k : WPath A B) :
    (wBij B A).fwd k.symm = ((wBij A B).fwd k).symm := rfl

def bundledOfEq {A B : Pres} (h : A = B) : WPath A B := by
  cases h
  exact PresIso.refl _

def HostEqUnivalentAt (A B : Pres) : Prop :=
  ∀ k : WPath A B, ∃ h : A = B, bundledOfEq h = k

def HostEqUnivalenceOnClass (C : Pres → Prop) : Prop :=
  ∀ A B, C A → C B → HostEqUnivalentAt A B

theorem bundled_rfl (A : Pres) : bundledOfEq (rfl : A = A) = PresIso.refl A.obs := rfl

theorem bundled_injective {A B : Pres} (p q : A = B) :
    bundledOfEq p = bundledOfEq q → p = q := fun _ => rfl

theorem host_self_iff (A : Pres) : HostEqUnivalentAt A A ↔ IsSetPres A := by
  rw [isSetPres_iff_aut_trivial]
  constructor
  · intro h k
    obtain ⟨p,e⟩ := h k
    exact e.symm
  · intro h k
    exact ⟨rfl,(h k).symm⟩

theorem xor_not_host : ¬ HostEqUnivalentAt xorPres xorPres :=
  fun h => xor_not_set ((host_self_iff _).mp h)

theorem class_self_iff (C : Pres → Prop) :
    (∀ A, C A → HostEqUnivalentAt A A) ↔ (∀ A, C A → IsSetPres A) :=
  ⟨fun h A c => (host_self_iff A).mp (h A c),
   fun h A c => (host_self_iff A).mpr (h A c)⟩

theorem class_rigid {C : Pres → Prop} (h : HostEqUnivalenceOnClass C) :
    ∀ A, C A → IsSetPres A :=
  (class_self_iff C).mp fun A c => h A A c c

end I3
```

**OWE-350 retirement analysis.** On `S0_lean_core_host`, `WPath` costs no extra host identity term. If identifications must instead be host paths and must retain distinct automorphisms, a host identification family not subject to UIP there is **NEEDED DER-14302**. This necessity does not say that failure of UIP by itself constructs univalence. Keeping Lean's proof-irrelevant `Eq` unchanged and postulating the requested surjection at xor would imply `False`. Quotient equality, which only specifies existence of an arrow in the cited comparison, does not pay this price either.

**statement500:** Witnessed loops are proposition-like exactly at rigid bundles. WPath retains all presentation isomorphisms, including both xor loops. Host Eq retains only the identity loop, so surjectivity at a bundle is equivalent to rigidity. The finite tables count lawful difference observations and unary presentations under their specified permutation actions.

```json
{"verdict":"ESTABLISHED","claim_version":"v1","narrowing":null,"scope":"Bundled small DiffObs presentations in Lean core, WPath = PresIso and componentwise WPath2; host Eq on the same bundles. Labelled difference census for n,m=1..3, (4,1), (4,2), and proper-zero (4,3); unary census for n=1..4,m=1..3 with full and readout-fixing actions.","counterexample":null,"lean_theorems":["I3.Bij.eqOfFwd","I3.PresIso.eqOfFwds","I3.isSetPres_iff_aut_trivial","I3.isSetPres_invariant","I3.one_set","I3.neg_ne_id","I3.xor_complete","I3.xor_not_set","I3.unitFour_not_set","I3.offImage_not_set","I3.wBij","I3.wBij_id","I3.wBij_trans","I3.wBij_symm","I3.bundled_rfl","I3.bundled_injective","I3.host_self_iff","I3.xor_not_host","I3.class_self_iff","I3.class_rigid"],"terms":["S0_lean_core_host for witnessed identity","Two-sided carrier and readout bijections; both forward maps compared","Host identity not satisfying UIP at the nonrigid object is necessary if host paths must represent its distinct automorphisms","Partition-guided labelled tables and the stated finite permutation groups"],"blockers":[],"statement500":"Witnessed loops are proposition-like exactly at rigid bundles. WPath retains all presentation isomorphisms, including both xor loops. Host Eq retains only the identity loop, so surjectivity at a bundle is equivalent to rigidity. The finite tables count lawful difference observations and unary presentations under their specified permutation actions."}
```