**Proposed verdict: REFUTED for `claim_v1`.** The specified `swap01Bij` is not affine on \(\mathbb Z/5\). Three input values suffice to disprove that conjunct. Independently, the stated \(S_5\) census has the wrong count of noncommuting pairs.

**Exact finite statement tested.** REL2 is a conjunction: it requires the walk, gauge, rooted-flatness, shadow, and tally identities on the stated graphs; the two specified turn witnesses and the independent-end relabelling identity; and the specified finite censuses. In particular, with \(D=\mathbb Z/5\), \(s=(0\ 1)\) fixing \(2,3,4\), and \(S=\operatorname{Bij}(D,D)\), it requires
\[
\bigl(\exists a,b\in D\;\forall x\in D,\ s(x)=ax+b\bigr)
\quad\land\quad
\#\{(K,L)\in S^2:KL\ne LK\}=13{,}200.
\]
This is a necessary statement of v1, not a replacement claim.

**Proof.** Suppose \(s(x)=ax+b\). Then \(s(0)=1\) gives \(b=1\), and \(s(1)=0\) gives \(a=4\). But \(4\cdot 2+1=4\bmod 5\), whereas \(s(2)=2\). This rules out even the class allowing arbitrary slopes, not just invertible slopes.

For the census, each conjugacy class contributes exactly \(120\) ordered commuting pairs: its size times the centralizer size of a representative is \(120\). There are seven cycle types, given by the partitions \(5,41,32,311,221,2111,11111\). Hence there are \(840\) commuting pairs and **\(14{,}400-840=13{,}560\)** noncommuting pairs. A commutator is nonidentity exactly for a noncommuting pair.

Neither contradiction concerns the abelian-shadow cancellation. In an additive abelian target the four images sum to \(h(K)+h(L)-h(K)-h(L)=0\), including for the group of order two. Also, in first-step-first composition order the specified two transpositions do give the claimed 3-cycle. It is the *affine classification* of the first transposition and the *multiplicity* in the census that fail.

**Replay scope.** The Rust file gives exhaustive tests with fixed expected outputs. For the 576-pair turn test its 24 labels are ordered orthogonal signed coordinate axes modulo simultaneous negation, represented with the first axis positive; labels need not denote distinct matrices. The cost test uses unit coefficient in \(\mathbb Z/5\) and distinguishes exact cost equality from mixed-difference equality. The Lean file selects the small counterexample and related five-point identities. No compiler or test execution is claimed here.

```rust
use std::collections::BTreeSet;

type P = [usize; 5];
const ID: P = [0, 1, 2, 3, 4];
const S: P = [1, 0, 2, 3, 4];
const W: P = [0, 2, 1, 3, 4];

fn inc(n: &mut usize) {
    *n = (*n).checked_add(1).expect("count overflow");
}

fn plus(x: usize, y: usize) -> usize {
    x.checked_add(y).unwrap().checked_rem(5).unwrap()
}
fn minus(x: usize, y: usize) -> usize {
    x.checked_add(5).unwrap().checked_sub(y).unwrap().checked_rem(5).unwrap()
}
fn times(x: usize, y: usize) -> usize {
    x.checked_mul(y).unwrap().checked_rem(5).unwrap()
}

fn perms() -> Vec<P> {
    fn rec(i: usize, p: &mut P, out: &mut Vec<P>) {
        if i == p.len() {
            out.push(*p);
            return;
        }
        for j in i..p.len() {
            p.swap(i, j);
            rec(i.checked_add(1).unwrap(), p, out);
            p.swap(i, j);
        }
    }
    let mut out = Vec::new();
    let mut p = ID;
    rec(0, &mut p, &mut out);
    out
}

fn then(p: P, q: P) -> P {
    p.map(|x| q[x])
}
fn inv(p: P) -> P {
    let mut q = ID;
    for (i, x) in p.into_iter().enumerate() {
        q[x] = i;
    }
    q
}
fn comm(p: P, q: P) -> P {
    then(then(p, q), then(inv(p), inv(q)))
}
fn even(p: P) -> bool {
    let mut ans = true;
    for i in ID {
        for j in ID {
            if i < j && p[i] > p[j] {
                ans = !ans;
            }
        }
    }
    ans
}

#[test]
fn three_inputs() {
    let mut fits_two = Vec::new();
    for a in ID {
        for b in ID {
            let f = |x| plus(times(a, x), b);
            if f(0) == S[0] && f(1) == S[1] {
                fits_two.push((a, b));
                assert_eq!(f(2), 4);
                assert_ne!(f(2), S[2]);
            }
        }
    }
    assert_eq!(fits_two, vec![(4, 1)]);
}

#[test]
fn s5_census() {
    let ps = perms();
    assert_eq!(ps.len(), 120);
    assert_eq!(ps.iter().copied().collect::<BTreeSet<_>>().len(), 120);
    let a5: BTreeSet<_> = ps.iter().copied().filter(|p| even(*p)).collect();
    assert_eq!(a5.len(), 60);
    let mut image = BTreeSet::new();
    let (mut total, mut trivial, mut nontrivial) = (0, 0, 0);
    for &p in &ps {
        for &q in &ps {
            inc(&mut total);
            let c = comm(p, q);
            assert_eq!(c == ID, then(p, q) == then(q, p));
            assert!(even(c));
            image.insert(c);
            if c == ID {
                inc(&mut trivial);
            } else {
                inc(&mut nontrivial);
            }
        }
    }
    assert_eq!((total, trivial, nontrivial), (14400, 840, 13560));
    assert_eq!(image, a5);
    assert_eq!(comm(S, W), [1, 2, 0, 3, 4]);
    assert!(!even(S));
}

#[test]
fn relabellings() {
    let ps = perms();
    let mut aff = BTreeSet::new();
    for a in 1..5 {
        for b in ID {
            aff.insert(ID.map(|x| plus(times(a, x), b)));
        }
    }
    assert_eq!(aff.len(), 20);
    assert!(aff.contains(&ID));
    assert!(!aff.contains(&S));
    assert!(!aff.contains(&W));
    let mut coset = BTreeSet::new();
    for &a in &aff {
        for &b in &aff {
            coset.insert(then(then(a, W), b));
        }
    }
    assert_eq!(coset.len(), 100);
    assert!(coset.is_disjoint(&aff));

    let (mut exact, mut shared, mut mixed, mut shared_mixed) = (0, 0, 0, 0);
    for &s in &ps {
        for &t in &ps {
            let v = then(t, W);
            let eq = ID.iter().all(|&x| ID.iter().all(|&u|
                times(s[x], v[u]) == times(x, u)));
            let eq_mixed = ID.iter().all(|&x| ID.iter().all(|&u|
                times(minus(s[x], s[0]), minus(v[u], v[0])) == times(x, u)));
            if eq {
                inc(&mut exact);
                if s == t { inc(&mut shared); }
            }
            if eq_mixed {
                inc(&mut mixed);
                if s == t { inc(&mut shared_mixed); }
            }
            if s == ID && t == W { assert!(eq); }
        }
    }
    assert_eq!((exact, shared, mixed, shared_mixed), (4, 0, 100, 0));
}

// A signed coordinate map is stored by its images of the positive axes.
type R = [i8; 4];
const AX: R = [1, 2, 3, 4];

fn turn(i: usize, j: usize, sign: i8) -> R {
    assert!(i != j && (sign == 1 || sign == -1));
    let mut r = AX;
    r[i] = AX[j].checked_mul(sign).unwrap();
    r[j] = AX[i].checked_mul(sign).unwrap().checked_neg().unwrap();
    r
}
fn follow(r: R, s: R) -> R {
    r.map(|v| {
        let k = usize::try_from(v.checked_abs().unwrap()).unwrap()
            .checked_sub(1).unwrap();
        if v < 0 { s[k].checked_neg().unwrap() } else { s[k] }
    })
}

#[test]
fn turn_labels() {
    let mut labels = Vec::new();
    for i in 0..4 {
        for j in 0..4 {
            if i != j {
                for sign in [1i8, -1i8] {
                    let r = turn(i, j, sign);
                    let back = turn(i, j, sign.checked_neg().unwrap());
                    assert_eq!(follow(r, back), AX);
                    labels.push((r, back));
                }
            }
        }
    }
    assert_eq!(labels.len(), 24);
    let (mut total, mut trivial, mut nontrivial) = (0, 0, 0);
    for &(r, ri) in &labels {
        for &(s, si) in &labels {
            inc(&mut total);
            let c = follow(follow(r, s), follow(ri, si));
            assert_eq!(c == AX, follow(r, s) == follow(s, r));
            if c == AX { inc(&mut trivial); } else { inc(&mut nontrivial); }
        }
    }
    assert_eq!((total, trivial, nontrivial), (576, 192, 384));
    let c = follow(follow(turn(0, 1, 1), turn(0, 2, 1)),
                   follow(turn(0, 1, -1), turn(0, 2, -1)));
    assert_eq!(c[1], -1);
    assert_ne!(c[1], AX[1]);
}
```

```lean
namespace DER14701

def swap01 (x : Fin 5) : Fin 5 :=
  if x = 0 then 1 else if x = 1 then 0 else x

def witness (x : Fin 5) : Fin 5 :=
  if x = 1 then 2 else if x = 2 then 1 else x

def Affine5 (f : Fin 5 → Fin 5) : Prop :=
  ∃ a b : Fin 5, ∀ x : Fin 5, f x = a * x + b

theorem swap01_involution : ∀ x : Fin 5, swap01 (swap01 x) = x := by
  decide

theorem three_point_obstruction :
    ∀ a b : Fin 5, ¬ (swap01 0 = a * 0 + b ∧
                       swap01 1 = a * 1 + b ∧
                       swap01 2 = a * 2 + b) := by
  decide

theorem swap01_not_affine : ¬ Affine5 swap01 := by
  intro h
  obtain ⟨a, b, hf⟩ := h
  exact three_point_obstruction a b ⟨hf 0, hf 1, hf 2⟩

theorem witness_involution : ∀ x : Fin 5, witness (witness x) = x := by
  decide

def commValue (x : Fin 5) : Fin 5 :=
  witness (swap01 (witness (swap01 x)))

theorem comm_table :
    commValue 0 = 1 ∧ commValue 1 = 2 ∧ commValue 2 = 0 ∧
    commValue 3 = 3 ∧ commValue 4 = 4 := by
  decide

theorem independent_pullback {Y : Type} (cost : Fin 5 → Fin 5 → Y)
    (x u : Fin 5) : cost x (witness (witness u)) = cost x u :=
  congrArg (cost x) (witness_involution u)

end DER14701
```

**Terms.** The affine test uses the stated transposition in the stated \(\mathbb Z/5\) coordinates. The pair census counts ordered pairs with multiplicity, not distinct commutator values. Either contradiction suffices; no conclusion about rooted flatness or a status change for `OWE-10707` is needed for the refutation.

**statement500:** On Z/5, matching swap01 at 0 and 1 requires the affine map 4x+1, which fails at 2. In S5, seven cycle types give 840 commuting ordered pairs, hence 13,560 nonidentity commutators counted with multiplicity, not 13,200. Both facts contradict REL2 v1.

```json
{
  "verdict": "REFUTED",
  "claim_version": "v1",
  "narrowing": null,
  "scope": "REL2 v1 as a conjunction; the specified Fin 5 affine assertion and ordered S5 pair count each fail.",
  "counterexample": "swap01 = [1,0,2,3,4]: its first two values require a=4 and b=1 modulo 5, but 4*2+1 is 4 modulo 5 and swap01(2)=2.",
  "lean_theorems": [
    "DER14701.swap01_involution",
    "DER14701.three_point_obstruction",
    "DER14701.swap01_not_affine",
    "DER14701.witness_involution",
    "DER14701.comm_table",
    "DER14701.independent_pullback"
  ],
  "terms": [
    "Affine means x maps to a*x+b in Z/5.",
    "swap01 exchanges 0 and 1 and fixes 2, 3, 4.",
    "The S5 census uses all 14400 ordered pairs with multiplicity."
  ],
  "blockers": [],
  "statement500": "On Z/5, matching swap01 at 0 and 1 requires the affine map 4x+1, which fails at 2. In S5, seven cycle types give 840 commuting ordered pairs, hence 13,560 nonidentity commutators counted with multiplicity, not 13,200. Both facts contradict REL2 v1."
}
```