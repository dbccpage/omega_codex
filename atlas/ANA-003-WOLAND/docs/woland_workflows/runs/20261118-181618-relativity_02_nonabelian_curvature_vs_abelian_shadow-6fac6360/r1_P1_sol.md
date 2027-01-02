**Exact finite statement and proposed verdict.** `claim_v1` includes the conjunction that `swap01`, the transposition of \(0\) and \(1\) on \(\mathbb Z/5\), is affine and that exactly \(13{,}200\) ordered pairs in \(S_5^2\) have nonidentity commutator. Both conjuncts are false. The proposed verdict on the frozen claim is **REFUTED**, without narrowing. The commutator example and the shared-versus-independent relabelling separation survive.

## Direct proof

**The two failures.** If `swap01(x) = ax+b` modulo \(5\), its values at \(0\) and \(1\) give \(b=1\) and \(a=4\). Its value at \(2\) would then be \(4\), but it fixes \(2\). Likewise, `z5Witness` has values \(0,2,1\) at \(0,1,2\); the first two force the affine candidate \(2x\), which gives \(4\) at \(2\).

The seven cycle types in \(S_5\) are \(1^5,2\,1^3,2^2\,1,3\,1^2,3\,2,4\,1,5\). For any one conjugacy class, the number of commuting ordered pairs whose first entry is in that class is
\[
|\operatorname{Cl}(g)|\,|C_{S_5}(g)|=120:
\]
the conjugation map onto the class has fibers of size \(|C_{S_5}(g)|\). Thus exactly \(840\) pairs commute and \(14{,}400-840=13{,}560\) do not. These are counts of ordered input pairs, not of distinct commutator values.

**Walk transport and the surviving curvature statements.** Use signed walks, with transport by the inverse bijection on a reversed link. Appending walks concatenates the ordered products; reversing a walk reverses the product and inverts each factor. In the transformed product all interior gauges cancel, leaving \(g(u)^{-1}\operatorname{\,trans\,}T\operatorname{\,trans\,}g(v)\) for a walk from \(u\) to \(v\), with `trans` applying its first argument first. In particular, a closed transport is conjugated at its basepoint. For rooted flatness, choose a root-to-\(v\) transport \(P_v\) for every vertex. If all root-based closed walks transport by identity, then the walk to \(u\), across \(e:u\to v\), and back from \(v\) gives \(P_u\operatorname{\,trans\,}F(e)\operatorname{\,trans\,}P_v^{-1}=1\). So \(g(v)=P_v^{-1}\) makes every transformed link transport identity. Conversely, such a gauge makes every closed transport identity, hence so was the original transport.

An additive or xor homomorphism sends the identity to zero by cancellation, and sends an inverse to the additive inverse of the image. Its value on a closed walk is the signed sum, or xor, of the induced link labels. Thus it kills every commutator, irrespective of the particular permutations or turns. Independently, the signed traversal tally of \(e_0 e_1 e_0^{-1} e_1^{-1}\) is the zero cochain pointwise, so it represents `zeroClass` in `H1Class`.

On \(\mathbb Z/5\), the indicated commutator sends \(0\to1\to2\to0\) and fixes \(3,4\). Every \(S_5\) commutator is even by the parity homomorphism. For the coordinate quarter-turn convention \(T_{ab}(a)=b,\ T_{ab}(b)=-a\), the four successive images of \(e_1\) in the specified \(V4\) commutator are \(-e_0,-e_2,-e_2,-e_0\). The opposite convention for both turns gives \(e_0\) as the final image instead; either way the transport is nonidentity. In the Rust census the first axis is positive and the second is signed, giving 24 indexed turns, two copies of each of the 12 distinct maps. Two turns commute precisely when their coordinate planes coincide or are disjoint. For planes sharing one axis, start at the axis belonging only to the first plane: the two orders send it to different coordinate axes. Each indexed turn therefore has \(4+4=8\) commuting partners, giving \(192\) commuting and \(384\) noncommuting pairs.

**Relabelling.** Write \(p=\texttt{z5Witness}\). Independent relabelling by \((\mathrm{id},p^{-1})\) takes \(kx\,p(u)\) to \(kxu\) exactly. For a shared permutation \(\sigma\), subtract the two onsite contributions using the mixed difference anchored at \((0,0)\). The result is
\[
k\bigl(\sigma(x)-\sigma(0)\bigr)
  \bigl(p(\sigma(u))-p(\sigma(0))\bigr).
\]
If this equals \(k'xu\) for nonzero \(k,k'\) in \(\mathbb Z/5\), first set \(u=1\) and then set \(x=1\). Both factors must be nonzero scalar multiples of their arguments. This makes both \(\sigma\) and \(p\circ\sigma\) affine, contradicting non-affinity of \(p\). Thus sharing is necessary **against the stated rival that permits independent endpoint relabellings**. With independent relabellings and \(k'=k\), there are \(4\cdot5\cdot5=100\) successful pairs modulo onsite terms: choose reciprocal slopes and two arbitrary intercepts. Without onsite terms only the four zero-intercept choices work.

The affine subgroup \(A\) of \(S_5\) has order 20. It is the normalizer of the translation subgroup \(P\) of order 5: normalizing the unit translation gives \(\sigma(x+1)=\sigma(x)+a\) for a unit \(a\). There are six subgroups of order 5. The action of \(P\) on the other five is transitive: fixing one would make \(P\) centralize it, since its automorphism group has order 4, and the centralizer of a 5-cycle is its own cyclic subgroup. Consequently \(A\cap pAp^{-1}\) has order 4, so \(ApA\) has size 100 and is precisely the complement of \(A\).

## Replay artifacts

The Rust file checks the stated finite counts, including the corrected \(S_5\) count, and the relabelling controls. The Lean file selects the finite non-affinity refutation and three supporting facts; it does not claim a repository-level formalization of the walk or Stage 5 interfaces. Neither file was executed here.

```rust
use std::collections::BTreeSet;

type P5 = [usize; 5];
type P4 = [i32; 4];

const I5: P5 = [0, 1, 2, 3, 4];
const P: P5 = [0, 2, 1, 3, 4];
const S: P5 = [1, 0, 2, 3, 4];
const I4: P4 = [1, 2, 3, 4];

fn add(a: usize, b: usize) -> usize {
    a.checked_add(b).expect("count overflow")
}

fn neg(a: i32) -> i32 {
    a.checked_neg().expect("sign overflow")
}

fn permutations() -> Vec<P5> {
    fn visit(i: usize, p: &mut P5, used: &mut [bool; 5], out: &mut Vec<P5>) {
        if i == p.len() {
            out.push(*p);
            return;
        }
        for j in 0..used.len() {
            if !used[j] {
                used[j] = true;
                p[i] = j;
                visit(add(i, 1), p, used, out);
                used[j] = false;
            }
        }
    }
    let mut out = Vec::new();
    visit(0, &mut [0; 5], &mut [false; 5], &mut out);
    out
}

fn then5(a: P5, b: P5) -> P5 {
    a.map(|v| b[v])
}

fn inv5(a: P5) -> P5 {
    let mut b = [0; 5];
    for (i, v) in a.into_iter().enumerate() {
        b[v] = i;
    }
    b
}

fn comm5(a: P5, b: P5) -> P5 {
    then5(then5(then5(a, b), inv5(a)), inv5(b))
}

fn odd(p: P5) -> bool {
    let mut parity = false;
    for i in 0..p.len() {
        for j in add(i, 1)..p.len() {
            if p[i] > p[j] {
                parity = !parity;
            }
        }
    }
    parity
}

#[test]
fn checked_s5_census() {
    let all = permutations();
    let unique: BTreeSet<_> = all.iter().copied().collect();
    assert_eq!(all.len(), 120);
    assert_eq!(unique.len(), 120);
    let even: BTreeSet<_> = all.iter().copied().filter(|&p| !odd(p)).collect();
    assert_eq!(even.len(), 60);
    assert!(odd(S) && odd(P));
    assert_eq!(comm5(S, P), [1, 2, 0, 3, 4]);
    assert_eq!(comm5(P, P), I5);
    let mut values = BTreeSet::new();
    let (mut total, mut commuting, mut noncommuting) = (0, 0, 0);
    for &a in &all {
        for &b in &all {
            total = add(total, 1);
            let c = comm5(a, b);
            assert!(!odd(c));
            assert_eq!(c == I5, then5(a, b) == then5(b, a));
            values.insert(c);
            if c == I5 {
                commuting = add(commuting, 1);
            } else {
                noncommuting = add(noncommuting, 1);
            }
        }
    }
    assert_eq!((total, commuting, noncommuting), (14_400, 840, 13_560));
    assert_ne!(noncommuting, 13_200);
    assert_eq!(values, even);
}

fn axis(v: i32) -> usize {
    let a = v.checked_abs().expect("axis magnitude overflow");
    usize::try_from(a).expect("axis conversion failed")
        .checked_sub(1).expect("zero axis")
}

fn apply4(p: P4, v: i32) -> i32 {
    let image = p[axis(v)];
    if v < 0 { neg(image) } else { image }
}

fn fold(a: i32, b: i32) -> P4 {
    let mut p = I4;
    assert!(a > 0 && axis(a) != axis(b));
    p[axis(a)] = b;
    p[axis(b)] = if b > 0 { neg(a) } else { a };
    p
}

fn then4(a: P4, b: P4) -> P4 {
    a.map(|v| apply4(b, v))
}

fn inv4(a: P4) -> P4 {
    let mut b = [0; 4];
    for (i, v) in a.into_iter().enumerate() {
        let basis = I4[i];
        b[axis(v)] = if v > 0 { basis } else { neg(basis) };
    }
    b
}

fn comm4(a: P4, b: P4) -> P4 {
    then4(then4(then4(a, b), inv4(a)), inv4(b))
}

fn signed_tally(walk: &[(usize, i32)]) -> [i32; 2] {
    let mut tally = [0_i32; 2];
    for &(link, direction) in walk {
        assert!(direction == 1 || direction == neg(1));
        tally[link] = tally[link].checked_add(direction).expect("tally overflow");
    }
    tally
}

#[test]
fn checked_fold_census() {
    let mut turns = Vec::new();
    for a in I4 {
        for b in I4 {
            if a != b {
                let plane = (a.min(b), a.max(b));
                turns.push((plane, fold(a, b)));
                turns.push((plane, fold(a, neg(b))));
            }
        }
    }
    let distinct: BTreeSet<_> = turns.iter().map(|&(_, t)| t).collect();
    assert_eq!(turns.len(), 24);
    assert_eq!(distinct.len(), 12);
    for t in distinct {
        assert_eq!(turns.iter().filter(|entry| entry.1 == t).count(), 2);
    }
    let (mut total, mut commuting, mut noncommuting) = (0, 0, 0);
    for &(ab, a) in &turns {
        assert_eq!(then4(a, inv4(a)), I4);
        for &(cd, b) in &turns {
            total = add(total, 1);
            let disjoint =
                ab.0 != cd.0 && ab.0 != cd.1 && ab.1 != cd.0 && ab.1 != cd.1;
            let c = comm4(a, b);
            assert_eq!(c == I4, ab == cd || disjoint);
            if c == I4 {
                commuting = add(commuting, 1);
            } else {
                noncommuting = add(noncommuting, 1);
            }
        }
    }
    assert_eq!((total, commuting, noncommuting), (576, 192, 384));
    assert_eq!(apply4(comm4(fold(1, 2), fold(1, 3)), 2), neg(1));
    assert_eq!(comm4(fold(1, 2), fold(3, 4)), I4);
    let w = [(0, 1), (1, 1), (0, neg(1)), (1, neg(1))];
    assert_eq!(signed_tally(&w), [0, 0]);
    assert_eq!(signed_tally(&w[..3]), [0, 1]);
}

fn mod5(a: usize) -> usize {
    a.checked_rem(5).expect("invalid modulus")
}
fn add5(a: usize, b: usize) -> usize {
    mod5(add(a, b))
}
fn sub5(a: usize, b: usize) -> usize {
    mod5(add(a, 5).checked_sub(b).expect("subtraction underflow"))
}
fn mul5(a: usize, b: usize) -> usize {
    mod5(a.checked_mul(b).expect("multiplication overflow"))
}

fn affine(p: P5) -> bool {
    let b = p[0];
    let a = sub5(p[1], b);
    a != 0 && (0..5).all(|x| p[x] == add5(mul5(a, x), b))
}

fn cost_eq(k: usize, q: usize, p: P5, s: P5, t: P5, anchored: bool) -> bool {
    (0..5).all(|x| (0..5).all(|u| {
        let (mut left, mut right) = (s[x], p[t[u]]);
        if anchored {
            left = sub5(left, s[0]);
            right = sub5(right, p[t[0]]);
        }
        mul5(k, mul5(left, right)) == mul5(q, mul5(x, u))
    }))
}

#[test]
fn checked_z5_relabelling_and_double_cosets() {
    let all = permutations();
    let a: BTreeSet<_> = all.iter().copied().filter(|&r| affine(r)).collect();
    assert_eq!(a.len(), 20);
    assert!(a.contains(&I5));
    assert!(!a.contains(&P) && !a.contains(&S));

    let mut apa = BTreeSet::new();
    let mut aia = BTreeSet::new();
    let mut conjugate = BTreeSet::new();
    for &s in &a {
        conjugate.insert(then5(then5(inv5(P), s), P));
        for &t in &a {
            apa.insert(then5(then5(s, P), t));
            aia.insert(then5(then5(s, I5), t));
        }
    }
    assert_eq!(aia, a);
    assert_eq!(a.intersection(&conjugate).count(), 4);
    assert_eq!(apa.len(), 100);
    assert!(apa.is_disjoint(&a));
    assert_eq!(a.union(&apa).count(), all.len());

    assert_eq!(inv5(P), P);
    assert!(cost_eq(1, 1, P, I5, P, false));
    assert!(!cost_eq(1, 1, P, I5, I5, true));
    assert!(cost_eq(0, 0, P, I5, I5, true));
    assert!(cost_eq(1, 1, I5, I5, I5, true));

    let (mut literal, mut anchored, mut any_unit) = (0, 0, 0);
    for &s in &all {
        assert!(!(1..5).any(|q| cost_eq(1, q, P, s, s, true)));
        for &t in &all {
            if cost_eq(1, 1, P, s, t, false) {
                literal = add(literal, 1);
            }
            if cost_eq(1, 1, P, s, t, true) {
                anchored = add(anchored, 1);
            }
            if (1..5).any(|q| cost_eq(1, q, P, s, t, true)) {
                any_unit = add(any_unit, 1);
            }
        }
    }
    assert_eq!((literal, anchored, any_unit), (4, 100, 400));
}
```

```lean
namespace DER14701

structure Bij (X : Type) where
  f : X → X
  inv : X → X
  leftInv : ∀ x, inv (f x) = x
  rightInv : ∀ x, f (inv x) = x

def Bij.symm {X : Type} (K : Bij X) : Bij X :=
  ⟨K.inv, K.f, K.rightInv, K.leftInv⟩

def Bij.trans {X : Type} (K L : Bij X) : Bij X where
  f := fun x => L.f (K.f x)
  inv := fun x => K.inv (L.inv x)
  leftInv := by
    intro x
    change K.inv (L.inv (L.f (K.f x))) = x
    rw [L.leftInv, K.leftInv]
  rightInv := by
    intro x
    change L.f (K.f (K.inv (L.inv x))) = x
    rw [K.rightInv, L.rightInv]

def commutatorBij {X : Type} (K L : Bij X) : Bij X :=
  K.trans (L.trans (K.symm.trans L.symm))

def swap01 (x : Fin 5) : Fin 5 :=
  if x = 0 then 1 else if x = 1 then 0 else x

def z5Witness (x : Fin 5) : Fin 5 :=
  if x = 1 then 2 else if x = 2 then 1 else x

private theorem fiveCases (x : Fin 5) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  rcases x with ⟨v, hv⟩
  cases v with
  | zero => exact Or.inl rfl
  | succ v =>
    cases v with
    | zero => exact Or.inr (Or.inl rfl)
    | succ v =>
      cases v with
      | zero => exact Or.inr (Or.inr (Or.inl rfl))
      | succ v =>
        cases v with
        | zero => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | succ v =>
          cases v with
          | zero => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          | succ v => omega

private theorem swap01Inv (x : Fin 5) : swap01 (swap01 x) = x := by
  rcases fiveCases x with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem witnessInv (x : Fin 5) : z5Witness (z5Witness x) = x := by
  rcases fiveCases x with rfl | rfl | rfl | rfl | rfl <;> decide

def swap01Bij : Bij (Fin 5) := ⟨swap01, swap01, swap01Inv, swap01Inv⟩

def z5WitnessBij : Bij (Fin 5) :=
  ⟨z5Witness, z5Witness, witnessInv, witnessInv⟩

def Affine5 (p : Fin 5 → Fin 5) : Prop :=
  ∃ a b : Fin 5, ∀ x : Fin 5, p x = a * x + b

theorem swap01_not_affine : ¬ Affine5 swap01Bij.f := by
  rintro ⟨a, b, h⟩
  rcases fiveCases a with rfl | rfl | rfl | rfl | rfl
  all_goals rcases fiveCases b with rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | (have bad := h 0; revert bad; decide)
    | (have bad := h 1; revert bad; decide)
    | (have bad := h 2; revert bad; decide)

theorem z5Witness_not_affine : ¬ Affine5 z5WitnessBij.f := by
  rintro ⟨a, b, h⟩
  rcases fiveCases a with rfl | rfl | rfl | rfl | rfl
  all_goals rcases fiveCases b with rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | (have bad := h 0; revert bad; decide)
    | (have bad := h 1; revert bad; decide)
    | (have bad := h 2; revert bad; decide)

theorem commutator_cycle :
    let C := commutatorBij swap01Bij z5WitnessBij
    C.f 0 = 1 ∧ C.f 1 = 2 ∧ C.f 2 = 0 ∧ C.f 3 = 3 ∧ C.f 4 = 4 := by
  decide

theorem independent_end_relabel_trivializes_z5Witness (k x u : Fin 5) :
    k * x * z5WitnessBij.f (z5WitnessBij.inv u) = k * x * u := by
  rw [z5WitnessBij.rightInv]

end DER14701
```

**Terms.** The affine comparison is over \(\mathbb Z/5\). The shared relabelling separation uses nonzero bilinear coefficients and permits onsite potentials and constants; the mixed difference removes them. The flatness argument uses signed walks and root reachability. The fold census counts indexed turns, not 24 distinct maps. The necessity result concerns the stated relaxation of ruler presentation terms; it does not establish or retire the frozen conjunction.

**statement500.** The frozen claim is false: swap01 is not affine over Z/5, and S5 has 840 commuting ordered pairs and 13,560 noncommuting pairs, not 13,200. The stated commutator is still a nonidentity 3-cycle invisible to every abelian shadow. Independent endpoint relabelling removes the Z/5 witness; shared relabelling cannot do so at nonzero coupling, even modulo onsite terms.

```json
{
  "verdict": "REFUTED",
  "claim_version": "v1",
  "narrowing": null,
  "scope": "Frozen DER-14701 REL2 and its finite census; refuted on the stated Z/5 and S5 domains.",
  "counterexample": "swap01 = [1,0,2,3,4]: the values at 0 and 1 force the affine candidate 4x+1 modulo 5, which sends 2 to 4 instead of 2. Independently, the seven conjugacy classes of S5 yield 840 commuting ordered pairs and 13,560 noncommuting ordered pairs.",
  "lean_theorems": [
    "DER14701.swap01_not_affine",
    "DER14701.z5Witness_not_affine",
    "DER14701.commutator_cycle",
    "DER14701.independent_end_relabel_trivializes_z5Witness"
  ],
  "terms": [
    "Affine relabellings are over Z/5.",
    "Shared endpoint relabelling is compared with independent endpoint relabelling at nonzero coupling, modulo onsite potentials and constants.",
    "Walk transport is on signed walks with inverse transport on reversed links.",
    "The 24-turn census uses positive first axes and signed second axes, counting each distinct turn twice."
  ],
  "blockers": [],
  "statement500": "The frozen claim is false: swap01 is not affine over Z/5, and S5 has 840 commuting ordered pairs and 13,560 noncommuting pairs, not 13,200. The stated commutator is still a nonidentity 3-cycle invisible to every abelian shadow. Independent endpoint relabelling removes the Z/5 witness; shared relabelling cannot do so at nonzero coupling, even modulo onsite terms."
}
```