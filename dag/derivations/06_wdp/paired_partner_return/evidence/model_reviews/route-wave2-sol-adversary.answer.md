## Proposal

The proposed disjointness claim is correct under the stated assumptions, and the sharp lower bound is **eight points**. The identities involving \(T\) require involutivity but not fixed-point-freeness.

Let \(X\) be the common carrier, with
\[
A^2=B^2=\mathrm{id},\qquad Ax\ne x,\quad Bx\ne x,
\qquad T=B\circ A.
\]

### 1. Exact equivalences

Because \(A\) and \(B\) are involutions,
\[
T^{-1}=AB.
\]
Consequently,
\[
\boxed{T=\mathrm{id}\iff A=B}
\]
and
\[
\boxed{T^2=\mathrm{id}\iff AB=BA.}
\]

Thus \(T\) has **exact order two** precisely when \(A\) and \(B\) commute and \(A\ne B\).

There are also pointwise versions:
\[
Tx=x\iff Ax=Bx,
\]
\[
T^2x=x\iff BAx=ABx.
\]
A pointwise equality at one \(x\) must not be promoted to an equality of functions.

Fixed-point-freeness is unnecessary for all these equivalences.

## 2. General proof of the eight-point bound

Suppose
\[
T^4x=x,\qquad T^2x\ne x.
\]
Since \(T\) is a permutation, \(x\) has exact period four. Write
\[
O=\{x,Tx,T^2x,T^3x\}.
\]

The basic reversal identity is
\[
ATA=T^{-1}.
\]
Hence \(A(O)\) is another \(T\)-orbit of size four, traversed in reverse order.

Suppose, toward a contradiction, that \(O\cap A(O)\ne\varnothing\). Intersecting permutation orbits coincide, so
\[
Ax=T^r x
\]
for some \(r\in\mathbb Z/4\mathbb Z\). For every \(i\),
\[
A(T^i x)=T^{r-i}x,
\qquad
B(T^i x)=T^{r+1-i}x.
\]

- If \(r\) is even, \(2i\equiv r\pmod4\) has a solution, giving a fixed point of \(A\).
- If \(r\) is odd, \(2i\equiv r+1\pmod4\) has a solution, giving a fixed point of \(B\).

Both contradict the hypotheses. Therefore
\[
\boxed{O\cap A(O)=\varnothing,\qquad |X|\ge8.}
\]

This proves the candidate exactly: **if the four-cycle and its \(A\)-image meet, at least one of the two involutions fixes a point.**

### Attainment

On \(X=\{0,\ldots,7\}\), take
\[
A=(0\,1)(2\,3)(4\,5)(6\,7),
\]
\[
B=(1\,2)(3\,4)(5\,6)(7\,0).
\]
Then
\[
T=BA=(0\,2\,4\,6)(1\,7\,5\,3).
\]
Both partner maps are fixed-point-free involutions, and the two four-cycles are exchanged by \(A\). Thus **eight is attained**.

### Scope beyond four-cycles

More generally, every finite \(T\)-orbit of length \(m\) is paired by \(A\) with a disjoint \(T\)-orbit of length \(m\). If an orbit were preserved by \(A\), the same reflection argument would force a fixed point of \(A\) or \(B\).

Therefore an exact period-\(m\) point requires at least \(2m\) carrier points. This is sharp for every positive integer \(m\).

## 3. Attempts to falsify nearby inferences

The proved statements survive attempts at falsification under the stated hypotheses. Several tempting stronger statements do not.

| False inference | Smallest nonempty countermodel under the stated hypotheses |
|---|---|
| Fixed-point-free \(A,B\) imply fixed-point-free \(T\). | Size \(2\): \(A=B=(0\,1)\), so \(T=\mathrm{id}\). |
| \(T^2=\mathrm{id}\) implies \(T=\mathrm{id}\), or \(A=B\). | Size \(4\): \(A=(0\,1)(2\,3)\), \(B=(0\,2)(1\,3)\), giving \(T=(0\,3)(1\,2)\). |
| Two fixed-point-free involutions always have involutive product. | Size \(6\): \(A=(0\,1)(2\,3)(4\,5)\), \(B=(1\,2)(3\,4)(5\,0)\), giving \(T=(0\,2\,4)(1\,5\,3)\). |
| \(T^4x=x\) alone implies exact period four. | Size \(2\): again take \(A=B=(0\,1)\). |

The size-six example is minimal: on two points the partner functions coincide, while on four points the three possible perfect matchings commute pairwise.

Also, \(A\ne B\) does **not** imply that \(T\) has no fixed points. The smallest example has size six:
\[
A=(0\,1)(2\,3)(4\,5),\qquad
B=(0\,1)(2\,4)(3\,5).
\]
Here \(A\ne B\), but \(T\) fixes \(0\) and \(1\). On four points, two distinct perfect matchings cannot share an edge.

### Weak-assumption countermodels

**Drop fixed-point-freeness, retaining both involutions.** On \(\mathbb Z/4\mathbb Z\), put
\[
A(i)=-i,\qquad B(i)=1-i.
\]
Then
\[
A^2=B^2=\mathrm{id},\qquad T(i)=i+1.
\]
Thus the entire four-point carrier is one \(T\)-orbit, and \(A(O)=O\). Here \(B\) remains fixed-point-free, but \(A\) fixes \(0\) and \(2\). Swapping \(A\) and \(B\) shows that retaining only \(A\)'s fixed-point-freeness also does not suffice.

This countermodel is smallest possible: an exact four-cycle itself needs four distinct points.

**Drop one involutivity assumption, retaining both fixed-point-free conditions.** On four points, take
\[
A=(0\,1\,2\,3),\qquad B=(0\,2)(1\,3)=A^2.
\]
Then \(T=A^3\) is a four-cycle. Neither map fixes a point, yet \(A(O)=O\). Thus involutivity is essential to the reflection argument.

The equivalences also need their involutivity hypotheses. On three points, \(A=B=(0\,1\,2)\) gives \(A=B\) and \(AB=BA\), but neither \(T=\mathrm{id}\) nor \(T^2=\mathrm{id}\). Taking instead \(B=A^{-1}\) gives \(T=\mathrm{id}\) with \(A\ne B\). These are smallest if fixed-point-freeness is retained but involutivity is dropped.

## 4. Exact finite-matching checks

For finite \(X\), fixed-point-free involutions are perfect matchings. The union of the two colored matchings consists of:

- common edges, where \(A=B\); and
- alternating even cycles.

An alternating component with \(2m\) vertices yields two \(T\)-cycles of length \(m\). This independently explains both the eight-point bound and the commutation criterion: \(T^2=\mathrm{id}\) exactly when every component has size two or four.

For labeled carriers, the exact counts are:

| \(|X|\) | Matchings | Ordered pairs \((A,B)\) | \(T=\mathrm{id}\) | \(T^2=\mathrm{id}\) | Some point has exact period \(4\) |
|---:|---:|---:|---:|---:|---:|
| 2 | 1 | 1 | 1 | 1 | 0 |
| 4 | 3 | 9 | 3 | 9 | 0 |
| 6 | 15 | 225 | 15 | 105 | 0 |
| 8 | 105 | 11,025 | 105 | 2,625 | 5,040 |

For example, on eight points, fixing \(A\) leaves
\[
2^3(3!)=48
\]
choices of \(B\) producing one alternating eight-cycle, hence \(105\cdot48=5,040\) ordered pairs.

For \(2m\) points, the number of commuting matching pairs is
\[
(2m-1)!!\sum_{j=0}^{\lfloor m/2\rfloor}
\frac{m!}{(m-2j)!\,j!}.
\]

Here is an exhaustive checker for the table and the main assertions:

```python
def matchings(vertices):
    vertices = tuple(vertices)
    if not vertices:
        yield {}
        return
    a = vertices[0]
    for b in vertices[1:]:
        rest = tuple(v for v in vertices if v != a and v != b)
        for p in matchings(rest):
            yield {**p, a: b, b: a}

def compose(p, q):
    return tuple(p[q[i]] for i in range(len(p)))

for n in (2, 4, 6, 8):
    M = [
        tuple(p[i] for i in range(n))
        for p in matchings(range(n))
    ]
    identity = tuple(range(n))
    counts = [0, 0, 0]

    for a in M:
        for b in M:
            t = compose(b, a)
            t2 = compose(t, t)
            t4 = compose(t2, t2)

            assert (t == identity) == (a == b)
            assert (t2 == identity) == (
                compose(a, b) == compose(b, a)
            )

            period4 = [
                x for x in range(n)
                if t4[x] == x and t2[x] != x
            ]
            for x in period4:
                orbit = {x, t[x], t2[x], t[t2[x]]}
                assert len(orbit) == 4
                assert orbit.isdisjoint({a[y] for y in orbit})
                assert n >= 8

            counts[0] += (t == identity)
            counts[1] += (t2 == identity)
            counts[2] += bool(period4)

    print(n, len(M), len(M)**2, *counts)
```

These finite checks are not substitutes for the general proof. The displayed counts are combinatorial; the code is a reproducible check, not a claimed execution log.

## 5. Cyclic existence, observation, and selection

These are distinct questions.

### Structural existence

For a specified \(x\), the exact condition for a four-cycle is
\[
T^4x=x\quad\text{and}\quad T^2x\ne x.
\]
Neither an observation rule nor a selection rule is needed to state or prove this.

### Observation

No observation map is supplied. If one is introduced, say \(h:X\to Y\), a genuine four-cycle can appear constant or two-periodic.

Writing \(h_i=h(T^i x)\), the observed repeating sequence has exact period four precisely when
\[
\boxed{h_0\ne h_2\quad\text{or}\quad h_1\ne h_3.}
\]
Injectivity of \(h\) on the orbit is sufficient, but not necessary.

### Selection

Existence permits choosing a witness; it does not canonically distinguish a point, phase, or one of the paired \(T\)-orbits.

In the eight-point model, the automorphism
\[
s(i)=1-i\pmod8
\]
preserves both named functions \(A\) and \(B\), swaps the two \(T\)-orbits, and fixes no point. Consequently, the unpointed data \((X,A,B)\) cannot support an automorphism-invariant selection of either a point or one of those two orbits. A supplied witness or additional distinguishing structure resolves that issue.

**Uncertainty:** the algebraic conclusions and lower bound are exact. The only interpretive uncertainty is that “observation” and “selection” were not formally defined; the final section makes explicit the meanings used rather than assuming additional structure.