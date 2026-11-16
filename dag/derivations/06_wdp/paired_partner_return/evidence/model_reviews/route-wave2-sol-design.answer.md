## 1. Core claims and precise hypotheses

Let \(X\) be any type or set, with supplied functions \(A,B:X\to X\). Write
\[
T=B\circ A.
\]
Assume
\[
A^2=\mathrm{id},\qquad B^2=\mathrm{id},
\]
and, where explicitly required,
\[
\forall x,\ A x\ne x,\qquad \forall x,\ Bx\ne x.
\]

No finiteness, enumeration, decidable equality, or choice is needed for the main structural results.

### Exact equivalences

Under the involution hypotheses:
\[
\boxed{T=\mathrm{id}\iff A=B},
\qquad
\boxed{T^2=\mathrm{id}\iff A\circ B=B\circ A}.
\]

The corresponding pointwise statements also hold:
\[
\boxed{Tx=x\iff Ax=Bx},
\]
\[
\boxed{T^2x=x\iff A(Bx)=B(Ax)}.
\]

The first equivalence actually needs only \(B^2=\mathrm{id}\). Neither fixed-point-free hypothesis is needed for these equivalences.

A useful distinction: \(T^4x=x\) is a condition on one point, not the global assertion \(T^4=\mathrm{id}\).

---

## 2. A constructive theorem chain

Define
\[
\operatorname{Four}(T,x)
\quad:\!\iff\quad
T^4x=x\ \land\ T^2x\ne x.
\]

### Lemma A — inverse and reflection identities

From the two involution hypotheses:
\[
T^{-1}=A\circ B,\qquad B=T\circ A,
\]
and
\[
ATA=T^{-1},\qquad TAT=A.
\]

In particular, for every natural \(k\),
\[
T^kAT^k=A.
\]

These identities are the reusable algebraic core.

### Lemma B — exact four-cycle criterion

For **any** function \(T:X\to X\),
\[
\operatorname{Four}(T,x)
\]
holds exactly when \(T^4x=x\) and
\[
x,\ Tx,\ T^2x,\ T^3x
\]
are pairwise distinct.

Thus the supplied two conditions really do express a cycle of length four. Global bijectivity of \(T\) is unnecessary for this lemma.

### Lemma C — a collision forces an \(A\)- or \(B\)-fixed point

Assume only that \(A,B\) are involutions. If
\[
T^i x=A(T^j x)
\]
for natural \(i,j\), then some forward iterate of \(x\) is fixed by \(A\) or by \(B\).

A constructive proof uses parity:

1. Applying \(T^j\) and the reflection identity gives
   \[
   Ax=T^{i+j}x.
   \]
2. If \(i+j=2q\), then \(A\) fixes \(T^q x\).
3. If \(i+j=2q+1\), then \(B\) fixes \(T^{q+1}x\).

Cancellation is legitimate because \(T\) has the explicitly supplied inverse \(A\circ B\).

Consequently, when both partners are fixed-point-free,
\[
\boxed{\forall x,i,j,\quad T^i x\ne A(T^j x).}
\]

This is stronger than the proposed finite-cycle disjointness: the forward orbit and its \(A\)-image are disjoint even without periodicity.

### Theorem D — eight distinct points

Suppose both partners are fixed-point-free and \(\operatorname{Four}(T,x)\). Then
\[
x,\ Tx,\ T^2x,\ T^3x,\quad
Ax,\ A(Tx),\ A(T^2x),\ A(T^3x)
\]
are eight distinct points.

Proof dependencies:

- the first four are distinct by Lemma B;
- the last four are distinct because \(A\) is injective;
- the two groups are disjoint by Lemma C.

Equivalently, the explicit map
\[
E:\operatorname{Fin}(4)\times\{\mathrm{false},\mathrm{true}\}\hookrightarrow X
\]
given by
\[
E(i,\mathrm{false})=T^i x,\qquad
E(i,\mathrm{true})=A(T^i x)
\]
is injective.

Hence:
\[
\boxed{|X|\ge 8}
\]
for finite \(X\). For arbitrary \(X\), the embedding is the appropriate stronger formulation.

### Optional reusable extension — finite matching classification

For finite \(X\), the union of the two perfect matchings is a disjoint union of alternating components of size \(2m\). Treat a common matching edge as a two-vertex component with two differently coloured edges.

On each such component, \(T\) has **two cycles of length \(m\)**.

Therefore:

- \(T=\mathrm{id}\) iff every component has size \(2\);
- \(T^2=\mathrm{id}\) iff every component has size \(2\) or \(4\);
- an exact four-cycle of \(T\) corresponds to an eight-vertex component;
- for every \(m\), the number of length-\(m\) cycles of \(T\) is even.

This provides useful independent invariants for finite testing.

---

## 3. Attainment and weak-assumption countermodels

### Attained eight-point model

On \(X=\{0,\ldots,7\}\), take
\[
A=(0\ 4)(1\ 5)(2\ 6)(3\ 7),
\]
\[
B=(0\ 7)(1\ 4)(2\ 5)(3\ 6).
\]

Then
\[
T=B\circ A=(0\ 1\ 2\ 3)(4\ 7\ 6\ 5).
\]

Both partners are fixed-point-free involutions, and every point has exact \(T\)-period four. Thus the lower bound \(8\) is sharp.

More generally, replace \(4\) by \(n\), use two copies of \(\mathbb Z/n\mathbb Z\), and define
\[
A(i,0)=(i,1),\qquad A(i,1)=(i,0),
\]
\[
B(i,0)=(i-1,1),\qquad B(i,1)=(i+1,0).
\]
Then \(T\) rotates the two copies in opposite directions.

### Weak-assumption countermodel: drop one fixed-point-free condition

On \(\mathbb Z/4\mathbb Z\), let
\[
A(i)=-i,\qquad B(i)=1-i.
\]
Both are involutions, and \(B\) is fixed-point-free, but \(A\) fixes \(0,2\). Nevertheless,
\[
T(i)=i+1.
\]

So there is a four-cycle on only four points. Its \(A\)-image is the same orbit, exactly as the collision lemma permits.

Swapping \(A\) and \(B\) shows that the other fixed-point-free hypothesis cannot simply be dropped either.

Other useful assumption checks:

- **Drop one involution hypothesis:** on \(\mathbb Z/4\mathbb Z\), take \(A(i)=i+1\), \(B(i)=i+2\). Both are fixed-point-free, but \(A\) is not an involution; \(T(i)=i+3\) has period four.
- **Drop \(T^2x\ne x\):** on two points, take \(A=B\) equal to the transposition. Then \(T=\mathrm{id}\) and \(T^4x=x\), with no four-cycle.

---

## 4. Keep dynamics, observation, and selection separate

### A. Dynamical existence

The internal condition is
\[
\exists x,\ \operatorname{Four}(T,x).
\]

It supplies an exact four-cycle and, under the partner assumptions, the eight-point embedding. Merely having at least eight carrier points does not ensure such a cycle: \(A=B\) can hold on arbitrarily large even carriers.

### B. Observation

Let \(o:X\to Y\) be an independently supplied observation map.

An internal four-cycle need not be visibly cyclic: \(o\) could be constant.

There are different observation requirements:

1. **Four distinguishable phases:** exactly the requirement that \(o\) be injective on
   \[
   \{x,Tx,T^2x,T^3x\}.
   \]

2. **An observed stream of least period four:** weaker than four distinguishable phases. Assuming decidable equality on \(Y\), this holds exactly when
   \[
   \exists i<4,\quad o(T^{i+2}x)\ne o(T^i x).
   \]
   The stream is already four-periodic, so this tests failure of two-periodicity.

3. **An autonomous observed transition:** this additionally requires that equal observations have equal next observations, at least on the orbit:
   \[
   o(u)=o(v)\Longrightarrow o(Tu)=o(Tv).
   \]
   It does not follow merely from observing a periodic stream.

For example, observations \(0,0,0,1\) repeated have least period four, but do not define a deterministic next-state function on the two observed labels.

### C. Selection

A supplied witness \(x\) gives the eight-point embedding constructively.

If an executable selected witness is required, prefer data of type
```lean
{x : X // Four T x}
```
rather than only the proposition
```lean
∃ x, Four T x
```

In Lean, an arbitrary `Exists` proof cannot simply be eliminated into computational data. Options are:

- supply the witness as data;
- use an explicit finite enumeration and decidable equality to search;
- use classical, noncomputable choice.

The cardinality theorem itself does **not** require choosing a witness into computational data: an existential witness can be used while proving another proposition.

Also, existence does not imply a symmetry-invariant canonical seed. Any enumeration-based selection should be documented as using extra structure.

---

## 5. Lean-shaped API

The following is an API sketch rather than a claimed elaborated Lean file. It deliberately isolates assumptions and avoids dependence on a minimal-period library.

```lean
variable {X : Type u}

def wave (A B : X → X) : X → X := B ∘ A

def Four (T : X → X) (x : X) : Prop :=
  (T^[4]) x = x ∧ (T^[2]) x ≠ x

def orbit4 (T : X → X) (x : X) (i : Fin 4) : X :=
  (T^[i.val]) x

def pack4 (A T : X → X) (x : X) :
    Fin 4 × Bool → X :=
  fun p =>
    if p.2 then A (orbit4 T x p.1)
    else orbit4 T x p.1
```

Core signatures:

```lean
theorem wave_fix_iff
    {A B : X → X}
    (hB : Function.Involutive B) (x : X) :
    wave A B x = x ↔ A x = B x

theorem wave_eq_id_iff
    {A B : X → X}
    (hB : Function.Involutive B) :
    wave A B = id ↔ A = B

theorem wave_sq_fix_iff
    {A B : X → X}
    (hA : Function.Involutive A)
    (hB : Function.Involutive B) (x : X) :
    ((wave A B)^[2]) x = x ↔ A (B x) = B (A x)

theorem wave_sq_eq_id_iff
    {A B : X → X}
    (hA : Function.Involutive A)
    (hB : Function.Involutive B) :
    (wave A B)^[2] = id ↔ Function.Commute A B

theorem orbit4_injective
    {T : X → X} {x : X}
    (hx : Four T x) :
    Function.Injective (orbit4 T x)

theorem collision_forces_fixed
    {A B : X → X}
    (hA : Function.Involutive A)
    (hB : Function.Involutive B)
    {x : X} {i j : Nat}
    (h : ((wave A B)^[i]) x =
         A (((wave A B)^[j]) x)) :
    (∃ k, A (((wave A B)^[k]) x) =
           ((wave A B)^[k]) x) ∨
    (∃ k, B (((wave A B)^[k]) x) =
           ((wave A B)^[k]) x)

theorem pack4_injective
    {A B : X → X}
    (hA : Function.Involutive A)
    (hB : Function.Involutive B)
    (freeA : ∀ x, A x ≠ x)
    (freeB : ∀ x, B x ≠ x)
    {x : X} (hx : Four (wave A B) x) :
    Function.Injective (pack4 A (wave A B) x)

theorem eight_le_card
    [Fintype X]
    {A B : X → X}
    (hA : Function.Involutive A)
    (hB : Function.Involutive B)
    (freeA : ∀ x, A x ≠ x)
    (freeB : ∀ x, B x ≠ x)
    {x : X} (hx : Four (wave A B) x) :
    8 ≤ Fintype.card X
```

A computational selection interface can be separate:

```lean
def findFour [Fintype X] [DecidableEq X]
    (A B : X → X) :
    Option {x : X // Four (wave A B) x}

theorem findFour_complete
    [Fintype X] [DecidableEq X]
    (A B : X → X) :
    (findFour A B).isSome = true ↔
      ∃ x, Four (wave A B) x
```

Suggested proof order: elementary involution cancellation → inverse/reflection identities → collision lemma → four-orbit injectivity → eight-point embedding → finite cardinality. Observation and selection should be separate modules.

---

## 6. Small independent exact Rust oracle

This exhaustively enumerates **ordered pairs of labelled perfect matchings** through eight vertices. It checks both global equivalences, orbit pairing, even cycle multiplicities, the four-cycle criterion, and the sharp lower bound.

It also checks the explicit attained and weak models. It uses exact integer operations, no random sampling, and no dependencies.

```rust
// rustc --edition=2021 oracle.rs && ./oracle

fn involution(a: &[usize]) -> bool {
    a.iter().all(|&v| v < a.len())
        && (0..a.len()).all(|i| a[a[i]] == i)
}

fn free(a: &[usize]) -> bool {
    (0..a.len()).all(|i| a[i] != i)
}

fn step(a: &[usize], b: &[usize]) -> Vec<usize> {
    (0..a.len()).map(|i| b[a[i]]).collect()
}

fn four(t: &[usize], x: usize) -> bool {
    let t2 = t[t[x]];
    t[t[t2]] == x && t2 != x
}

fn matchings(n: usize) -> Vec<Vec<usize>> {
    fn go(a: &mut [usize], out: &mut Vec<Vec<usize>>) {
        let Some(i) = a.iter().position(|&v| v == usize::MAX) else {
            out.push(a.to_vec());
            return;
        };

        for j in i + 1..a.len() {
            if a[j] == usize::MAX {
                a[i] = j;
                a[j] = i;
                go(a, out);
                a[i] = usize::MAX;
                a[j] = usize::MAX;
            }
        }
    }

    let mut out = Vec::new();
    go(&mut vec![usize::MAX; n], &mut out);
    out
}

fn main() {
    // Attained model.
    let a8 = [4, 5, 6, 7, 0, 1, 2, 3];
    let b8 = [7, 4, 5, 6, 1, 2, 3, 0];
    assert!(involution(&a8) && free(&a8));
    assert!(involution(&b8) && free(&b8));
    assert!(four(&step(&a8, &b8), 0));

    // Weak model: A has fixed points, B does not.
    let aw = [0, 3, 2, 1];
    let bw = [1, 0, 3, 2];
    assert!(involution(&aw) && !free(&aw));
    assert!(involution(&bw) && free(&bw));
    assert!(four(&step(&aw, &bw), 0));

    let expected_pairs = [1usize, 1, 9, 225, 11025];
    let mut smallest = None;

    for (k, n) in [0usize, 2, 4, 6, 8].into_iter().enumerate() {
        let ms = matchings(n);
        for a in &ms {
            assert!(involution(a) && free(a));
        }

        let mut pairs = 0usize;
        let mut period4_pairs = 0usize;

        for a in &ms {
            for b in &ms {
                pairs += 1;
                let t = step(a, b);

                let identity = (0..n).all(|x| t[x] == x);
                let square_identity = (0..n).all(|x| t[t[x]] == x);
                let commute = (0..n).all(|x| a[b[x]] == b[a[x]]);

                assert_eq!(identity, a == b);
                assert_eq!(square_identity, commute);

                let mut used = vec![false; n];
                let mut cycle_counts = vec![0usize; n + 1];
                let mut hit4 = false;

                for x in 0..n {
                    if used[x] {
                        continue;
                    }

                    let mut cycle = Vec::new();
                    let mut v = x;
                    while !used[v] {
                        used[v] = true;
                        cycle.push(v);
                        v = t[v];
                    }
                    assert_eq!(v, x);
                    cycle_counts[cycle.len()] += 1;

                    // The cycle and its A-image are disjoint.
                    for &u in &cycle {
                        assert!(!cycle.contains(&a[u]));

                        let h = four(&t, u);
                        assert_eq!(h, cycle.len() == 4);
                        if h {
                            assert!(n >= 8);
                            hit4 = true;
                        }
                    }
                }

                assert!(cycle_counts.iter().all(|&c| c % 2 == 0));

                if hit4 {
                    period4_pairs += 1;
                    if smallest.is_none() {
                        smallest = Some(n);
                    }
                }
            }
        }

        assert_eq!(pairs, expected_pairs[k]);
        assert_eq!(period4_pairs, if n == 8 { 5040 } else { 0 });
        println!(
            "n={n}: ordered_pairs={pairs}, period4_pairs={period4_pairs}"
        );
    }

    assert_eq!(smallest, Some(8));
}
```

Expected ordered-pair counts are \(1,1,9,225,11025\); among the eight-point pairs, \(5040\) have a four-cycle. These are finite regression checks, not substitutes for the general proof.

## Scope and uncertainty

I interpreted “weak-assumption countermodel” as weakening the partner hypotheses; the additional example dropping \(T^2x\ne x\) covers another natural reading.

The mathematical chain above establishes the claimed bound and equivalences. I have not executed the Rust program or elaborated a Lean development here; the Lean material is intentionally signature-level, and the Rust counts are stated as expected, not reported run results.