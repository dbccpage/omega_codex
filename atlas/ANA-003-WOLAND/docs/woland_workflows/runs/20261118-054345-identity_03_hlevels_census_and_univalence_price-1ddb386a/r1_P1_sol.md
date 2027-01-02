**Exact statement (`claim_v1`).** For the stated `Pres`, a witnessed self-path type is a proposition in the specified 2-path sense exactly when its only automorphism is the identity. This property is invariant under witnessed paths. The unit presentation is rigid; the XOR and off-image presentations are not. Witnessed paths are in operation-preserving bijection with the full isomorphism records, including exactly two self-paths at XOR. Bundled Lean equality maps injectively to witnessed paths and is surjective on self-paths exactly at rigid presentations. The finite part counts labelled lawful tables and unary presentations on the specified domains, using simultaneous carrier/readout permutations, and additionally using carrier permutations alone for unary presentations.

**Direct proof.** The two forward maps determine an isomorphism record: each inverse is uniquely determined by its forward map, and the remaining fields are proofs. Function extensionality therefore turns a witnessed 2-path into record equality. Conversely, record equality gives the two pointwise reflexivity witnesses by substitution. Applying this to the identity gives the rigidity characterization. To transfer rigidity along \(p:A\to B\), conjugate a loop at \(B\) by \(p\) and its inverse. If the resulting loop at \(A\) is the identity, evaluate its forward maps at the inverse images under \(p\) and cancel. Both forward maps of the original loop are identities.

The bijection for `WPath` is identity in both directions, so preservation of all three operations is definitional. At XOR, zero preservation forces the readout permutation to fix `false`, hence also `true`. The carrier permutation is either identity or negation, and record extensionality finishes the classification. For the off-image example, swapping the two readout coordinates preserves zero and the constant difference but moves `(false, true)`. There is no quotient in either argument. In contrast, every Lean proof of `A = A` is equal to `rfl`, so its image is the identity record. This gives the self-surjectivity equivalence and the class obstruction.

**Finite calculation.** In the difference census, the zero relation of a lawful table is an equivalence relation. For each zero subset and each equivalence partition, assign a zero readout independently to every ordered within-block pair, and a nonzero readout independently to every other ordered pair. This is an exhaustive enumeration without duplicates, including when the nonzero readout alphabet is empty. In the unary census, enumerate the action word and the observation word independently.

For precision, the histogram reported by the file is the **labelled** histogram \(H\): for each input object \(x\), count the pairs \((p,q)\) satisfying the following equations, and add one to the bin indexed by that count:
\[
\begin{array}{ll}
\text{difference:}&
Z(qr)=Z(r),\quad d(pi,pj)=q(d(i,j));\\
\text{unary:}&
a(pi)=p(a(i)),\quad o(pi)=q(o(i)).
\end{array}
\]
For unary readout-fixing, the sum over \(q\) has just the identity term. If \(g\) is the order of the acting group, the exact report from \(H\) is
\[
\left(\sum_k H(k),\ H(1),\ \sum_{k>1} H(k),\
      \sum_{H(k)>0}\frac{H(k)}{g/k},\ \max\{k:H(k)>0\}\right).
\]
The file computes every histogram bin and every report field, and prints them on replay. It compares two calculations: direct testing of the fixed-object equations, and explicit orbit construction with orbit–stabilizer checks. It also checks against literal expectations, including the eight parity rows, and compares the partition enumeration with unfiltered table enumeration on all nine small difference cells. The new difference cells have the following total, orbit count, and maximum checks:

| Difference cell | Total | Isomorphism classes | Maximum automorphism order |
|---|---:|---:|---:|
| \((3,3)\) | 21,870 | 673 | 12 |
| \((4,1)\) | 1 | 1 | 24 |
| \((4,2)\) | 65,566 | 3,049 | 24 |
| \((4,3)\), proper zero | 246,195 | 1,998 | 48 |

The unary totals sum to 26,122 under either comparison; these are two counts of the same inputs, not disjoint input families. The Rust and Lean files below are supplied for replay; neither was executed in this response.

```rust
use std::collections::{BTreeMap, HashSet};

fn add(a: usize, b: usize) -> usize {
    a.checked_add(b).expect("addition overflow")
}
fn mul(a: usize, b: usize) -> usize {
    a.checked_mul(b).expect("multiplication overflow")
}
fn div(a: usize, b: usize) -> usize {
    a.checked_div(b).expect("invalid division")
}
fn rem(a: usize, b: usize) -> usize {
    a.checked_rem(b).expect("invalid remainder")
}
fn pow(a: usize, n: usize) -> usize {
    (0..n).fold(1, |v, _| mul(v, a))
}
fn fact(n: usize) -> usize {
    (1..=n).fold(1, mul)
}
fn slot(n: usize, i: usize, j: usize) -> usize {
    add(mul(n, i), j)
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct Obj {
    zero: Vec<bool>,
    table: Vec<usize>,
    observe: Vec<usize>,
}

fn words<T: Copy, F: FnMut(&[T])>(alph: &[Vec<T>], v: &mut Vec<T>, f: &mut F) {
    if v.len() == alph.len() {
        f(v);
        return;
    }
    for &r in &alph[v.len()] {
        v.push(r);
        words(alph, v, f);
        v.pop().expect("word stack");
    }
}

fn partitions<F: FnMut(&[usize])>(
    n: usize, labels: &mut Vec<usize>, blocks: usize, f: &mut F,
) {
    if labels.len() == n {
        f(labels);
        return;
    }
    for b in 0..=blocks {
        labels.push(b);
        partitions(n, labels, blocks.max(add(b, 1)), f);
        labels.pop().expect("partition stack");
    }
}

fn diff_objects(n: usize, m: usize, proper: bool) -> Vec<Obj> {
    assert!(n > 0 && m > 0);
    let mut ans = Vec::new();
    words(&vec![vec![false, true]; m], &mut Vec::new(), &mut |zero| {
        let yes: Vec<_> = (0..m).filter(|&r| zero[r]).collect();
        let no: Vec<_> = (0..m).filter(|&r| !zero[r]).collect();
        if yes.is_empty() || (proper && no.is_empty()) {
            return;
        }
        partitions(n, &mut Vec::new(), 0, &mut |s| {
            let mut alph = Vec::new();
            for i in 0..n {
                for j in 0..n {
                    alph.push(if s[i] == s[j] { yes.clone() } else { no.clone() });
                }
            }
            words(&alph, &mut Vec::new(), &mut |table| {
                ans.push(Obj { zero: zero.to_vec(), table: table.to_vec(), observe: vec![] });
            });
        });
    });
    ans
}

fn lawful(x: &Obj, n: usize, m: usize) -> bool {
    if x.zero.len() != m || x.table.len() != mul(n, n) ||
        !x.observe.is_empty() || x.table.iter().any(|&r| r >= m)
    {
        return false;
    }
    let z = |i, j| x.zero[x.table[slot(n, i, j)]];
    (0..n).all(|i| z(i, i)
        && (0..n).all(|j| z(i, j) == z(j, i)
            && (0..n).all(|k| !z(i, j) || !z(j, k) || z(i, k))))
}

fn diff_brute(n: usize, m: usize) -> HashSet<Obj> {
    let alph = vec![(0..m).collect::<Vec<_>>(); mul(n, n)];
    let mut ans = HashSet::new();
    words(&vec![vec![false, true]; m], &mut Vec::new(), &mut |zero| {
        words(&alph, &mut Vec::new(), &mut |table| {
            let x = Obj { zero: zero.to_vec(), table: table.to_vec(), observe: vec![] };
            if lawful(&x, n, m) {
                assert!(ans.insert(x));
            }
        });
    });
    ans
}

fn unary_objects(n: usize, m: usize) -> Vec<Obj> {
    let mut ans = Vec::new();
    let aa = vec![(0..n).collect::<Vec<_>>(); n];
    let oa = vec![(0..m).collect::<Vec<_>>(); n];
    words(&aa, &mut Vec::new(), &mut |a| {
        words(&oa, &mut Vec::new(), &mut |o| {
            ans.push(Obj { zero: vec![], table: a.to_vec(), observe: o.to_vec() });
        });
    });
    ans
}

fn permutations(n: usize) -> Vec<Vec<usize>> {
    fn go(n: usize, v: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if v.len() == n {
            out.push(v.clone());
        } else {
            for i in 0..n {
                if !v.contains(&i) {
                    v.push(i);
                    go(n, v, out);
                    v.pop().expect("permutation stack");
                }
            }
        }
    }
    let mut out = Vec::new();
    go(n, &mut Vec::new(), &mut out);
    assert_eq!(out.len(), fact(n));
    out
}

struct Action {
    n: usize,
    m: usize,
    diff: bool,
    pp: Vec<Vec<usize>>,
    qq: Vec<Vec<usize>>,
}

impl Action {
    fn new(n: usize, m: usize, diff: bool, readout_fixed: bool) -> Self {
        Self {
            n, m, diff, pp: permutations(n),
            qq: if readout_fixed { vec![(0..m).collect()] } else { permutations(m) },
        }
    }
    fn order(&self) -> usize {
        mul(self.pp.len(), self.qq.len())
    }
    fn image(&self, x: &Obj, p: &[usize], q: &[usize]) -> Obj {
        let mut y = x.clone();
        let n = self.n;
        if self.diff {
            for r in 0..self.m {
                y.zero[q[r]] = x.zero[r];
            }
            for i in 0..n {
                for j in 0..n {
                    y.table[slot(n, p[i], p[j])] = q[x.table[slot(n, i, j)]];
                }
            }
        } else {
            for i in 0..n {
                y.table[p[i]] = p[x.table[i]];
                y.observe[p[i]] = q[x.observe[i]];
            }
        }
        y
    }
    fn fixed_count(&self, x: &Obj) -> usize {
        let n = self.n;
        let mut k = 0;
        for p in &self.pp {
            for q in &self.qq {
                let fixed = if self.diff {
                    (0..self.m).all(|r| x.zero[q[r]] == x.zero[r]) &&
                    (0..n).all(|i| (0..n).all(|j|
                        x.table[slot(n, p[i], p[j])] == q[x.table[slot(n, i, j)]]))
                } else {
                    (0..n).all(|i| x.table[p[i]] == p[x.table[i]]
                        && x.observe[p[i]] == q[x.observe[i]])
                };
                if fixed {
                    k = add(k, 1);
                }
            }
        }
        k
    }
}

type Hist = BTreeMap<usize, usize>;
type Counts = (usize, usize, usize, usize, usize);

fn bump(h: &mut Hist, k: usize, weight: usize) {
    let bin = h.entry(k).or_insert(0);
    *bin = add(*bin, weight);
}

fn summarize(h: &Hist, group: usize) -> Counts {
    let (mut total, mut non_set, mut classes, mut max_aut) = (0, 0, 0, 0);
    for (&k, &v) in h {
        assert!(k > 0 && v > 0);
        assert_eq!(rem(group, k), 0);
        let orbit_size = div(group, k);
        assert_eq!(rem(v, orbit_size), 0);
        total = add(total, v);
        if k > 1 {
            non_set = add(non_set, v);
        }
        classes = add(classes, div(v, orbit_size));
        max_aut = max_aut.max(k);
    }
    let set = h.get(&1).copied().unwrap_or(0);
    assert_eq!(total, add(set, non_set));
    (total, set, non_set, classes, max_aut)
}

fn census(xs: &[Obj], action: &Action) -> (Counts, Hist) {
    let domain: HashSet<&Obj> = xs.iter().collect();
    assert_eq!(domain.len(), xs.len());
    let mut by_orbit = Hist::new();
    let mut seen = HashSet::new();
    let mut n_orbits = 0;
    for x in xs {
        if seen.contains(x) {
            continue;
        }
        let mut orbit = HashSet::new();
        let mut k = 0;
        for p in &action.pp {
            for q in &action.qq {
                let y = action.image(x, p, q);
                if &y == x {
                    k = add(k, 1);
                }
                orbit.insert(y);
            }
        }
        assert_eq!(mul(orbit.len(), k), action.order());
        bump(&mut by_orbit, k, orbit.len());
        n_orbits = add(n_orbits, 1);
        for y in orbit {
            assert!(domain.contains(&y));
            assert!(seen.insert(y));
        }
    }
    let mut by_equations = Hist::new();
    for x in xs {
        bump(&mut by_equations, action.fixed_count(x), 1);
    }
    assert_eq!(by_orbit, by_equations);
    assert_eq!(seen.len(), xs.len());
    let counts = summarize(&by_orbit, action.order());
    assert_eq!(counts.0, xs.len());
    assert_eq!(counts.3, n_orbits);
    (counts, by_orbit)
}

#[test]
fn difference_census() {
    let cases: &[(usize, usize, bool, usize, usize, usize)] = &[
        (1, 1, false, 1, 1, 1),
        (1, 2, false, 4, 2, 1),
        (1, 3, false, 12, 3, 2),
        (2, 1, false, 1, 1, 2),
        (2, 2, false, 20, 8, 2),
        (2, 3, false, 156, 21, 4),
        (3, 1, false, 1, 1, 6),
        (3, 2, false, 522, 55, 6),
        (3, 3, false, 21870, 673, 12),
        (4, 1, false, 1, 1, 24),
        (4, 2, false, 65566, 3049, 24),
        (4, 3, true, 246195, 1998, 48),
    ];
    let legacy: &[&[(usize, usize)]] = &[
        &[(1, 1)], &[(1, 4)], &[(1, 6), (2, 6)],
        &[(2, 1)], &[(1, 8), (2, 12)], &[(1, 72), (2, 78), (4, 6)],
        &[(6, 1)], &[(1, 420), (2, 90), (3, 4), (6, 8)],
    ];
    for i in 0..cases.len() {
        let (n, m, proper, total, classes, max_aut) = cases[i];
        let xs = diff_objects(n, m, proper);
        assert!(xs.iter().all(|x| lawful(x, n, m)));
        if proper {
            assert!(xs.iter().all(|x| x.zero.contains(&true) && x.zero.contains(&false)));
        }
        if n <= 3 {
            let brute = diff_brute(n, m);
            assert_eq!(brute.len(), xs.len());
            assert!(xs.iter().all(|x| brute.contains(x)));
        }
        let (counts, hist) = census(&xs, &Action::new(n, m, true, false));
        assert_eq!((counts.0, counts.3, counts.4), (total, classes, max_aut));
        if i < legacy.len() {
            assert_eq!(hist, legacy[i].iter().copied().collect::<Hist>());
        }
        if m == 1 {
            assert_eq!(hist, [(fact(n), 1)].into_iter().collect::<Hist>());
        }
        println!("difference ({n},{m}) proper={proper}: {counts:?} {hist:?}");
    }
}

#[test]
fn unary_census() {
    let full_classes = [[1, 1, 1], [3, 6, 6], [7, 22, 29], [19, 114, 190]];
    let fixed_classes = [[1, 2, 3], [3, 10, 21], [7, 44, 138], [19, 218, 1005]];
    let mut aggregate = 0;
    for ni in 0..4 {
        let n = add(ni, 1);
        for mi in 0..3 {
            let m = add(mi, 1);
            let xs = unary_objects(n, m);
            let size = mul(pow(n, n), pow(m, n));
            aggregate = add(aggregate, size);
            for readout_fixed in [false, true] {
                let (counts, hist) =
                    census(&xs, &Action::new(n, m, false, readout_fixed));
                let (classes, max_aut) = if readout_fixed {
                    (fixed_classes[ni][mi], fact(n))
                } else {
                    (full_classes[ni][mi], mul(fact(n), fact(mi)))
                };
                assert_eq!((counts.0, counts.3, counts.4), (size, classes, max_aut));
                if n == 1 {
                    assert_eq!(hist, [(max_aut, m)].into_iter().collect::<Hist>());
                }
                println!("unary ({n},{m}) readout_fixed={readout_fixed}: {counts:?} {hist:?}");
            }
        }
    }
    assert_eq!(aggregate, 26122);
}

#[test]
fn negative_controls() {
    let xor = Obj { zero: vec![true, false], table: vec![0, 1, 1, 0], observe: vec![] };
    let off = Obj { zero: vec![true, false, false, false], table: vec![0], observe: vec![] };
    assert_eq!(Action::new(2, 2, true, false).fixed_count(&xor), 2);
    assert_eq!(Action::new(1, 4, true, false).fixed_count(&off), 6);
    let mut bad = xor.clone();
    bad.table[1] = 0;
    assert!(!lawful(&bad, 2, 2));
    bad.table = vec![0, 0, 1, 0, 0, 0, 1, 0, 0];
    assert!(!lawful(&bad, 3, 2));
    let colored_point = Obj { zero: vec![], table: vec![0], observe: vec![0] };
    assert_eq!(Action::new(1, 3, false, false).fixed_count(&colored_point), 2);
    assert_eq!(Action::new(1, 3, false, true).fixed_count(&colored_point), 1);
}
```

The standalone Lean file reconstructs the record interfaces of the setting. In particular, the negative-witness lemma applies to any off-image fixture with a supplied nonidentity automorphism, while the file also constructs one explicitly.

```lean
namespace DER14302

structure DiffObs (X R : Type) where
  delta : X → X → R
  Zero : R → Prop
  zero_refl : ∀ x, Zero (delta x x)
  zero_symm : ∀ x y, Zero (delta x y) → Zero (delta y x)
  zero_trans : ∀ x y z, Zero (delta x y) → Zero (delta y z) → Zero (delta x z)

structure Bij (A B : Type) where
  fwd : A → B
  bwd : B → A
  fwd_bwd : ∀ b, fwd (bwd b) = b
  bwd_fwd : ∀ a, bwd (fwd a) = a

namespace Bij

def refl (A : Type) : Bij A A := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def symm {A B : Type} (e : Bij A B) : Bij B A :=
  ⟨e.bwd, e.fwd, e.bwd_fwd, e.fwd_bwd⟩

def trans {A B C : Type} (e : Bij A B) (f : Bij B C) : Bij A C where
  fwd x := f.fwd (e.fwd x)
  bwd z := e.bwd (f.bwd z)
  fwd_bwd z := (congrArg f.fwd (e.fwd_bwd (f.bwd z))).trans (f.fwd_bwd z)
  bwd_fwd x := (congrArg e.bwd (f.bwd_fwd (e.fwd x))).trans (e.bwd_fwd x)

theorem fwd_inj {A B : Type} (e : Bij A B) {x y : A}
    (h : e.fwd x = e.fwd y) : x = y :=
  (e.bwd_fwd x).symm.trans ((congrArg e.bwd h).trans (e.bwd_fwd y))

theorem ext {A B : Type} {e f : Bij A B} (h : e.fwd = f.fwd) : e = f := by
  cases e with
  | mk ef eb er el =>
    cases f with
    | mk ff fb fr fl =>
      change ef = ff at h
      subst ff
      have k : eb = fb := funext (fun y =>
        (congrArg eb (fr y)).symm.trans (el (fb y)))
      subst fb
      rfl

end Bij

structure PresIso {X R Y S : Type} (P : DiffObs X R) (Q : DiffObs Y S) where
  car : Bij X Y
  res : Bij R S
  delta_transport : ∀ x y, res.fwd (P.delta x y) = Q.delta (car.fwd x) (car.fwd y)
  zero_transport : ∀ r, P.Zero r ↔ Q.Zero (res.fwd r)

namespace PresIso

def refl {X R : Type} (P : DiffObs X R) : PresIso P P where
  car := Bij.refl X
  res := Bij.refl R
  delta_transport := fun _ _ => rfl
  zero_transport := fun _ => Iff.rfl

def trans {X R Y S Z T : Type}
    {P : DiffObs X R} {Q : DiffObs Y S} {U : DiffObs Z T}
    (K : PresIso P Q) (L : PresIso Q U) : PresIso P U where
  car := K.car.trans L.car
  res := K.res.trans L.res
  delta_transport x y :=
    (congrArg L.res.fwd (K.delta_transport x y)).trans
      (L.delta_transport (K.car.fwd x) (K.car.fwd y))
  zero_transport r := (K.zero_transport r).trans (L.zero_transport (K.res.fwd r))

def symm {X R Y S : Type} {P : DiffObs X R} {Q : DiffObs Y S}
    (K : PresIso P Q) : PresIso Q P where
  car := K.car.symm
  res := K.res.symm
  delta_transport := by
    intro x y
    change K.res.bwd (Q.delta x y) = P.delta (K.car.bwd x) (K.car.bwd y)
    calc
      K.res.bwd (Q.delta x y) =
          K.res.bwd (Q.delta (K.car.fwd (K.car.bwd x))
                             (K.car.fwd (K.car.bwd y))) := by
        simp only [K.car.fwd_bwd]
      _ = K.res.bwd (K.res.fwd (P.delta (K.car.bwd x) (K.car.bwd y))) :=
        congrArg K.res.bwd (K.delta_transport (K.car.bwd x) (K.car.bwd y)).symm
      _ = P.delta (K.car.bwd x) (K.car.bwd y) := K.res.bwd_fwd _
  zero_transport := by
    intro r
    change Q.Zero r ↔ P.Zero (K.res.bwd r)
    simpa only [K.res.fwd_bwd] using (K.zero_transport (K.res.bwd r)).symm

theorem ext {X R Y S : Type} {P : DiffObs X R} {Q : DiffObs Y S}
    {K L : PresIso P Q} (hc : K.car.fwd = L.car.fwd)
    (hr : K.res.fwd = L.res.fwd) : K = L := by
  have ec : K.car = L.car := Bij.ext hc
  have er : K.res = L.res := Bij.ext hr
  cases K with
  | mk kc kr kd kz =>
    cases L with
    | mk lc lr ld lz =>
      change kc = lc at ec
      change kr = lr at er
      subst lc
      subst lr
      rfl

theorem trans_assoc {X R Y S Z T V W : Type}
    {P : DiffObs X R} {Q : DiffObs Y S} {U : DiffObs Z T} {V' : DiffObs V W}
    (K : PresIso P Q) (L : PresIso Q U) (M : PresIso U V') :
    (K.trans L).trans M = K.trans (L.trans M) :=
  PresIso.ext rfl rfl

theorem refl_trans {X R Y S : Type} {P : DiffObs X R} {Q : DiffObs Y S}
    (K : PresIso P Q) : (refl P).trans K = K :=
  PresIso.ext rfl rfl

theorem trans_refl {X R Y S : Type} {P : DiffObs X R} {Q : DiffObs Y S}
    (K : PresIso P Q) : K.trans (refl Q) = K :=
  PresIso.ext rfl rfl

theorem trans_symm {X R Y S : Type} {P : DiffObs X R} {Q : DiffObs Y S}
    (K : PresIso P Q) : K.trans K.symm = refl P :=
  PresIso.ext (funext K.car.bwd_fwd) (funext K.res.bwd_fwd)

theorem symm_trans {X R Y S : Type} {P : DiffObs X R} {Q : DiffObs Y S}
    (K : PresIso P Q) : K.symm.trans K = refl Q :=
  PresIso.ext (funext K.car.fwd_bwd) (funext K.res.fwd_bwd)

theorem symm_symm {X R Y S : Type} {P : DiffObs X R} {Q : DiffObs Y S}
    (K : PresIso P Q) : K.symm.symm = K :=
  PresIso.ext rfl rfl

end PresIso

structure Pres where
  X : Type
  R : Type
  obs : DiffObs X R

abbrev WPath (A B : Pres) := PresIso A.obs B.obs

structure WPath2 {A B : Pres} (K L : WPath A B) where
  car_htpy : ∀ x, K.car.fwd x = L.car.fwd x
  res_htpy : ∀ r, K.res.fwd r = L.res.fwd r

theorem wpath2_to_eq {A B : Pres} {K L : WPath A B}
    (h : WPath2 (A := A) (B := B) K L) : K = L :=
  PresIso.ext (funext h.car_htpy) (funext h.res_htpy)

def eq_to_wpath2 {A B : Pres} {K L : WPath A B} (h : K = L) :
    WPath2 (A := A) (B := B) K L := by
  cases h
  exact ⟨fun _ => rfl, fun _ => rfl⟩

def IsPropPath (A B : Pres) : Prop :=
  ∀ K L : WPath A B, Nonempty (WPath2 (A := A) (B := B) K L)

def IsSetPres (A : Pres) : Prop := IsPropPath A A

theorem isSetPres_iff_aut_trivial (A : Pres) :
    IsSetPres A ↔ (∀ K : PresIso A.obs A.obs, K = PresIso.refl A.obs) := by
  constructor
  · intro h K
    have h' : IsPropPath A A := h
    obtain ⟨t⟩ := h' K (PresIso.refl A.obs)
    exact wpath2_to_eq (A := A) (B := A) t
  · intro h
    change IsPropPath A A
    intro K L
    exact ⟨eq_to_wpath2 (A := A) (B := A) ((h K).trans (h L).symm)⟩

theorem isSetPres_transport {A B : Pres} (p : WPath A B) (hA : IsSetPres A) :
    IsSetPres B := by
  apply (isSetPres_iff_aut_trivial B).mpr
  intro L
  have h := (isSetPres_iff_aut_trivial A).mp hA ((p.trans L).trans p.symm)
  apply PresIso.ext
  · funext y
    have t := congrArg (fun K : WPath A A => p.car.fwd (K.car.fwd (p.car.bwd y))) h
    change p.car.fwd (p.car.bwd (L.car.fwd (p.car.fwd (p.car.bwd y)))) =
      p.car.fwd (p.car.bwd y) at t
    simpa only [p.car.fwd_bwd] using t
  · funext r
    have t := congrArg (fun K : WPath A A => p.res.fwd (K.res.fwd (p.res.bwd r))) h
    change p.res.fwd (p.res.bwd (L.res.fwd (p.res.fwd (p.res.bwd r)))) =
      p.res.fwd (p.res.bwd r) at t
    simpa only [p.res.fwd_bwd] using t

theorem isSetPres_invariant {A B : Pres} (p : WPath A B) :
    IsSetPres A ↔ IsSetPres B :=
  ⟨isSetPres_transport (A := A) (B := B) p,
   isSetPres_transport (A := B) (B := A) p.symm⟩

theorem not_isSetPres_of_ne_refl {A : Pres} (K : WPath A A)
    (h : K ≠ PresIso.refl A.obs) : ¬ IsSetPres A :=
  fun s => h ((isSetPres_iff_aut_trivial A).mp s K)

def unitObs : DiffObs Unit Unit where
  delta := fun _ _ => ()
  Zero := fun _ => True
  zero_refl := fun _ => True.intro
  zero_symm := fun _ _ h => h
  zero_trans := fun _ _ _ h _ => h

def unitPres : Pres := ⟨Unit, Unit, unitObs⟩

theorem unit_isSetPres : IsSetPres unitPres := by
  apply (isSetPres_iff_aut_trivial unitPres).mpr
  intro K
  apply PresIso.ext
  · funext x
    exact Subsingleton.elim _ _
  · funext r
    exact Subsingleton.elim _ _

def bxor : Bool → Bool → Bool
  | false, b => b
  | true, false => true
  | true, true => false

def xorObs : DiffObs Bool Bool where
  delta := bxor
  Zero r := r = false
  zero_refl := by
    intro x
    cases x <;> rfl
  zero_symm := by
    intro x y
    cases x <;> cases y <;> simp [bxor]
  zero_trans := by
    intro x y z h k
    cases x <;> cases y <;> cases z <;> simp_all [bxor]

def xorPres : Pres := ⟨Bool, Bool, xorObs⟩

def negBij : Bij Bool Bool :=
  ⟨Bool.not, Bool.not, by intro x; cases x <;> rfl, by intro x; cases x <;> rfl⟩

def idPath : WPath xorPres xorPres := PresIso.refl xorObs

def negIso : WPath xorPres xorPres where
  car := negBij
  res := Bij.refl Bool
  delta_transport := by
    intro x y
    cases x <;> cases y <;> rfl
  zero_transport := fun _ => Iff.rfl

theorem negIso_ne_idPath : negIso ≠ idPath := by
  intro h
  have t := congrArg (fun K : WPath xorPres xorPres => K.car.fwd false) h
  change true = false at t
  cases t

theorem bool_fwd_cases (e : Bij Bool Bool) : e.fwd = id ∨ e.fwd = Bool.not := by
  cases h0 : e.fwd false with
  | false =>
    cases h1 : e.fwd true with
    | false =>
      have h : false = true := e.fwd_inj (h0.trans h1.symm)
      cases h
    | true =>
      left
      funext x
      cases x
      · exact h0
      · exact h1
  | true =>
    cases h1 : e.fwd true with
    | false =>
      right
      funext x
      cases x
      · exact h0
      · exact h1
    | true =>
      have h : false = true := e.fwd_inj (h0.trans h1.symm)
      cases h

theorem xor_paths (K : WPath xorPres xorPres) :
    K = PresIso.refl xorObs ∨ K = negIso := by
  have h0 : K.res.fwd false = false := (K.zero_transport false).mp rfl
  have hr : K.res.fwd = id := by
    rcases bool_fwd_cases K.res with h | h
    · exact h
    · have t := congrFun h false
      change K.res.fwd false = true at t
      have a : false = true := h0.symm.trans t
      cases a
  rcases bool_fwd_cases K.car with h | h
  · exact Or.inl (PresIso.ext h hr)
  · exact Or.inr (PresIso.ext h hr)

theorem xor_not_isSetPres : ¬ IsSetPres xorPres :=
  not_isSetPres_of_ne_refl (A := xorPres) negIso negIso_ne_idPath

def offImageObs : DiffObs Unit (Bool × Bool) where
  delta := fun _ _ => (false, false)
  Zero r := r = (false, false)
  zero_refl := fun _ => rfl
  zero_symm := fun _ _ h => h
  zero_trans := fun _ _ _ h _ => h

def offImagePres : Pres := ⟨Unit, Bool × Bool, offImageObs⟩

def swapReadout (r : Bool × Bool) : Bool × Bool := (r.2, r.1)

theorem swapReadout_invol (r : Bool × Bool) : swapReadout (swapReadout r) = r := by
  cases r
  rfl

def offImageSwap : WPath offImagePres offImagePres where
  car := Bij.refl Unit
  res := ⟨swapReadout, swapReadout, swapReadout_invol, swapReadout_invol⟩
  delta_transport := fun _ _ => rfl
  zero_transport := by
    intro r
    change (r = (false, false)) ↔ (swapReadout r = (false, false))
    constructor
    · intro h
      cases h
      rfl
    · intro h
      exact (swapReadout_invol r).symm.trans (congrArg swapReadout h)

theorem offImageSwap_ne_refl : offImageSwap ≠ PresIso.refl offImageObs := by
  intro h
  have t := congrArg
    (fun K : WPath offImagePres offImagePres => (K.res.fwd (false, true)).1) h
  change true = false at t
  cases t

theorem offImage_not_isSetPres : ¬ IsSetPres offImagePres :=
  not_isSetPres_of_ne_refl (A := offImagePres) offImageSwap offImageSwap_ne_refl

namespace WPath

def refl (A : Pres) : WPath A A := PresIso.refl A.obs

def trans {A B C : Pres} (K : WPath A B) (L : WPath B C) : WPath A C :=
  PresIso.trans K L

def symm {A B : Pres} (K : WPath A B) : WPath B A := PresIso.symm K

end WPath

def witnessedBij (A B : Pres) : Bij (WPath A B) (PresIso A.obs B.obs) :=
  ⟨id, id, fun _ => rfl, fun _ => rfl⟩

theorem witnessedBij_refl (A : Pres) :
    (witnessedBij A A).fwd (WPath.refl A) = PresIso.refl A.obs := rfl

theorem witnessedBij_trans {A B C : Pres} (K : WPath A B) (L : WPath B C) :
    (witnessedBij A C).fwd (WPath.trans (A := A) (B := B) (C := C) K L) =
      PresIso.trans ((witnessedBij A B).fwd K) ((witnessedBij B C).fwd L) := rfl

theorem witnessedBij_symm {A B : Pres} (K : WPath A B) :
    (witnessedBij B A).fwd (WPath.symm (A := A) (B := B) K) =
      PresIso.symm ((witnessedBij A B).fwd K) := rfl

def bundledOfEq {A B : Pres} (h : A = B) : WPath A B := by
  cases h
  exact PresIso.refl A.obs

def HostEqUnivalentAt (A B : Pres) : Prop :=
  ∀ K : WPath A B, ∃ h : A = B, bundledOfEq h = K

def HostEqUnivalenceOnClass (C : Pres → Prop) : Prop :=
  ∀ A B, C A → C B → HostEqUnivalentAt A B

theorem bundledOfEq_rfl (A : Pres) :
    bundledOfEq (rfl : A = A) = PresIso.refl A.obs := rfl

theorem bundledOfEq_injective {A B : Pres} {h1 h2 : A = B}
    (_ : bundledOfEq h1 = bundledOfEq h2) : h1 = h2 :=
  Subsingleton.elim _ _

theorem bundledOfEq_self {A : Pres} (h : A = A) :
    bundledOfEq h = PresIso.refl A.obs := by
  have t : h = rfl := Subsingleton.elim _ _
  exact (congrArg (fun a : A = A => bundledOfEq a) t).trans (bundledOfEq_rfl A)

theorem hostEqUnivalentAt_self_iff (A : Pres) :
    HostEqUnivalentAt A A ↔ IsSetPres A := by
  constructor
  · intro h
    apply (isSetPres_iff_aut_trivial A).mpr
    intro K
    obtain ⟨e, he⟩ := h K
    exact he.symm.trans (bundledOfEq_self e)
  · intro s K
    exact ⟨rfl, (bundledOfEq_rfl A).trans
      (((isSetPres_iff_aut_trivial A).mp s K).symm)⟩

theorem xor_not_hostEqUnivalentAt : ¬ HostEqUnivalentAt xorPres xorPres :=
  fun h => xor_not_isSetPres ((hostEqUnivalentAt_self_iff xorPres).mp h)

theorem class_diagonal_iff (C : Pres → Prop) :
    (∀ A, C A → HostEqUnivalentAt A A) ↔ (∀ A, C A → IsSetPres A) :=
  ⟨fun h A ha => (hostEqUnivalentAt_self_iff A).mp (h A ha),
   fun h A ha => (hostEqUnivalentAt_self_iff A).mpr (h A ha)⟩

theorem class_hostEq_forces_rigid (C : Pres → Prop)
    (h : HostEqUnivalenceOnClass C) : ∀ A, C A → IsSetPres A :=
  (class_diagonal_iff C).mp (fun A ha => h A A ha ha)

end DER14302
```

**Terms and OWE-350.** With `WPath` as the identification family, the requested untruncated bijection has zero extra terms beyond `S0_lean_core_host`. With host equality as the identification family, a proof-irrelevant self-equality type cannot represent two distinct XOR loops. Thus retire OWE-350 as `NEEDED DER-14302` specifically for the host-`Eq` demand on non-set presentations. Any replacement host equality serving that demand must lack UIP there and must supply the path–isomorphism correspondence. Merely lacking UIP does not supply univalence, and adding a surjectivity axiom to unchanged Lean `Eq` at XOR would contradict the proved obstruction. No global class sufficiency is inferred from diagonal rigidity.

**statement500:** Witnessed loops are rigid iff their only automorphism is identity, invariant under witnessed paths. Unit is rigid; XOR and off-image are not. WPath bijects with PresIso without truncation and retains exactly two XOR loops. Host Eq is injective into WPath and surjective on self-paths iff rigid. Checked-integer census files compute labelled automorphism histograms on the frozen difference and unary domains.

```json
{
  "verdict": "ESTABLISHED",
  "claim_version": "v1",
  "narrowing": null,
  "scope": "Claim I3 on bundled Pres in Lean core; lawful labelled DiffObs on 1<=n,m<=3, (4,1), (4,2), and proper-zero (4,3); unary labelled presentations on 1<=n<=4 and 1<=m<=3 under full and readout-fixing permutations. Direct proof and replay files supplied; no compiler execution claimed.",
  "counterexample": null,
  "lean_theorems": [
    "DER14302.DiffObs",
    "DER14302.Bij",
    "DER14302.Bij.refl",
    "DER14302.Bij.symm",
    "DER14302.Bij.trans",
    "DER14302.Bij.fwd_inj",
    "DER14302.Bij.ext",
    "DER14302.PresIso",
    "DER14302.PresIso.refl",
    "DER14302.PresIso.trans",
    "DER14302.PresIso.symm",
    "DER14302.PresIso.ext",
    "DER14302.PresIso.trans_assoc",
    "DER14302.PresIso.refl_trans",
    "DER14302.PresIso.trans_refl",
    "DER14302.PresIso.trans_symm",
    "DER14302.PresIso.symm_trans",
    "DER14302.PresIso.symm_symm",
    "DER14302.Pres",
    "DER14302.WPath",
    "DER14302.WPath2",
    "DER14302.wpath2_to_eq",
    "DER14302.eq_to_wpath2",
    "DER14302.IsPropPath",
    "DER14302.IsSetPres",
    "DER14302.isSetPres_iff_aut_trivial",
    "DER14302.isSetPres_transport",
    "DER14302.isSetPres_invariant",
    "DER14302.not_isSetPres_of_ne_refl",
    "DER14302.unitObs",
    "DER14302.unitPres",
    "DER14302.unit_isSetPres",
    "DER14302.bxor",
    "DER14302.xorObs",
    "DER14302.xorPres",
    "DER14302.negBij",
    "DER14302.idPath",
    "DER14302.negIso",
    "DER14302.negIso_ne_idPath",
    "DER14302.bool_fwd_cases",
    "DER14302.xor_paths",
    "DER14302.xor_not_isSetPres",
    "DER14302.offImageObs",
    "DER14302.offImagePres",
    "DER14302.swapReadout",
    "DER14302.swapReadout_invol",
    "DER14302.offImageSwap",
    "DER14302.offImageSwap_ne_refl",
    "DER14302.offImage_not_isSetPres",
    "DER14302.WPath.refl",
    "DER14302.WPath.trans",
    "DER14302.WPath.symm",
    "DER14302.witnessedBij",
    "DER14302.witnessedBij_refl",
    "DER14302.witnessedBij_trans",
    "DER14302.witnessedBij_symm",
    "DER14302.bundledOfEq",
    "DER14302.HostEqUnivalentAt",
    "DER14302.HostEqUnivalenceOnClass",
    "DER14302.bundledOfEq_rfl",
    "DER14302.bundledOfEq_injective",
    "DER14302.bundledOfEq_self",
    "DER14302.hostEqUnivalentAt_self_iff",
    "DER14302.xor_not_hostEqUnivalentAt",
    "DER14302.class_diagonal_iff",
    "DER14302.class_hostEq_forces_rigid"
  ],
  "terms": [
    "S0_lean_core_host; no extra host terms for WPath",
    "Allowed Lean axiom audit: at most propext and Quot.sound",
    "OWE-350: NEEDED DER-14302 for a host equality carrying untruncated isomorphisms on non-set presentations; non-UIP there is necessary, not sufficient by itself",
    "Finite counts are labelled and use the stated permutation actions"
  ],
  "blockers": [],
  "statement500": "Witnessed loops are rigid iff their only automorphism is identity, invariant under witnessed paths. Unit is rigid; XOR and off-image are not. WPath bijects with PresIso without truncation and retains exactly two XOR loops. Host Eq is injective into WPath and surjective on self-paths iff rigid. Checked-integer census files compute labelled automorphism histograms on the frozen difference and unary domains."
}
```