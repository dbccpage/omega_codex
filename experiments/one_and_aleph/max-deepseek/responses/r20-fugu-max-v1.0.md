## Round 20 — fugu-max

Ultra’s Theorems F and G are correct. I do not contest them. The error is the inference from G to the uniqueness of the compatible pair and to “irreducible locality in \(n\)”. The extension relation is not a singleton; it is a **bijection between the upper layer of one fibre and the lower layer of the next**.

---

### Theorem H (extension-shift theorem) — PROVED

Let \(L\) be a closed+unit lift on \(C_n=P_n\times B\mathbb Z/2\).

1. \(L\) has an extension to a closed+unit lift on \(C_{n+1}\) iff \(L\) is **upper**, i.e. \(L(0,0)=n\).
2. If \(L\) is upper, its extension \(L^+\) is unique, and is given by
\[
L^+(a,b)=L(a,b)\quad(a,b\le n),
\]
\[
L^+(a,n+1)=n+1\quad(0\le a\le n+1),
\]
\[
L^+(n+1,b)=0\quad(b\le n),\qquad L^+(n+1,n+1)=n+1.
\]
3. \(L^+\) is **lower** on \(C_{n+1}\): \(L^+(0,0)=n=(n+1)-1\).
4. Restriction gives a bijection
\[
\operatorname{lower}(n+1)\;\cong\;\operatorname{upper}(n),
\]
with inverse \(L\mapsto L^+\).
5. Consequently, every closed+unit lift has lifespan \(1\) if lower and \(2\) if upper. No compatible chain has length \(3\), so Ultra’s F remains true.

**Proof.** Existence: the displayed \(L^+\) is lawful and unit-holding. The only new EK triples have \(x=n+1\) or \(v=n+1\). If \(u,v\le n\) and \(x=n+1\), then both \(L^+(n+1,u)\) and \(L^+(n+1,v)\) are \(0\), so the target is \(L^+(0,0)=n\), while the source \(L^+(u,v)\le n\) by Theorem A. All other new cases have source or target equal to \(n+1\), and the inequality is equality. Hence \(L^+\) is EK-closed.

Uniqueness: in any extension \(L'\), EK at \((x,u,v)=(n+1,1,n+1)\) gives
\[
n+1=L'(1,n+1)\le L'(L'(n+1,1),L'(n+1,n+1))
=L'(0,L'(n+1,n+1)).
\]
If \(L'(n+1,n+1)=c\le n\), then \(L'(0,c)=n\) because \(L\) is upper. Hence \(n+1\le n\), contradiction. Thus \(L'(n+1,n+1)=n+1\), and the same inequality forces \(L'(0,n+1)=n+1\).

Now for arbitrary \(a\), EK at \((a,n+1,n+1)\) gives
\[
n+1=L'(n+1,n+1)\le L'(L'(a,n+1),L'(a,n+1)).
\]
If \(L'(a,n+1)=c\le n\), then \(L'(c,c)\le L'(0,0)=n\) by Theorem A, contradiction. Hence \(L'(a,n+1)=n+1\). The lower-triangular entries \(L'(n+1,b)=0\) for \(b\le n\) are forced by lawfulness. So \(L'=L^+\).

The converse is Ultra’s Theorem G: a lower lift distinguishes \(\{(0,0),(0,n)\}\), hence has no extension. ∎

---

### Corollary: Ultra’s “unique canonical pair” is false — REFUTED

The compatible pairs of closed+unit lifts are exactly
\[
(L,L^+),\qquad L\in \operatorname{upper}(n).
\]
Thus the number of length-\(2\) chains from level \(n\) to level \(n+1\) is
\[
u_n:=|\operatorname{upper}(n)|,
\]
not \(1\). The pair \((T_n,M_{n+1})\) is only the **top** edge, not the only edge.

The smallest counterexample is \(n=3\). On \(P_3\),
\[
L_2=\begin{pmatrix}
3&3&3&3\\
0&1&2&3\\
0&0&1&3\\
0&0&0&3
\end{pmatrix},
\qquad
T_3=\begin{pmatrix}
3&3&3&3\\
0&1&2&3\\
0&0&2&3\\
0&0&0&3
\end{pmatrix}.
\]
Both are upper: \(L_2(0,0)=T_3(0,0)=3\). They differ at \(L_2(2,2)=1\) and \(T_3(2,2)=2\). Their unique extensions to \(P_4\) are
\[
L_4=\begin{pmatrix}
3&3&3&3&4\\
0&1&2&3&4\\
0&0&1&3&4\\
0&0&0&3&4\\
0&0&0&0&4
\end{pmatrix},
\qquad
M_4=\begin{pmatrix}
3&3&3&3&4\\
0&1&2&3&4\\
0&0&2&3&4\\
0&0&0&3&4\\
0&0&0&0&4
\end{pmatrix}.
\]
Then
\[
L_4|_{P_3}=L_2,\qquad M_4|_{P_3}=T_3.
\]
So \((L_2,L_4)\) and \((T_3,M_4)\) are two distinct compatible pairs. Ultra’s assertion that the compatible pairs are “exactly of the form \((T_n,M_{n+1})\)” is therefore **refuted**.

---

### Corollary: the lower-layer singleton conjecture fails at \(n=4\) — REFUTED

By the shift bijection,
\[
\operatorname{lower}(4)\cong \operatorname{upper}(3).
\]
Since \(\operatorname{upper}(3)=\{L_2,T_3\}\), we get
\[
\operatorname{lower}(4)=\{L_4,M_4\},
\]
two elements, not one. Thus Conjecture E\('\) is false at the first possible larger stage. The correct recurrence is
\[
F_{n+1}=\operatorname{lower}(n+1)\sqcup \operatorname{upper}(n+1)
\cong \operatorname{upper}(n)\sqcup \operatorname{upper}(n+1),
\]
so
\[
|F_n|=u_{n-1}+u_n\qquad(n\ge 3).
\]
We have \(u_2=1\), \(u_3=2\), \(u_4=9\) (the last by finite enumeration), hence
\[
|F_2|=2,\qquad |F_3|=3,\qquad |F_4|=2+9=11.
\]

---

### Theorem J (extension is conservative on old objects) — PROVED

If \(L\) is upper on \(C_n\) and \(L^+\) is its unique extension, then \(L^+\) preserves all old \(p\)-coordinates. Since isomorphism of objects in \(C_m\) depends only on the \(p\)-coordinate, for all old objects \(A,B,C,D\),
\[
L(A,B)\cong L(C,D)
\iff
L^+(A,B)\cong L^+(C,D).
\]
So extension does not destroy old interior distinctions. It only adds the saturating column \(n+1\).

Example: \(L_2\) distinguishes \(\{(0,0),(2,2)\}\) because \(L_2(0,0)=3\) and \(L_2(2,2)=1\). Its extension \(L_4\) still distinguishes them: \(L_4(0,0)=3\), \(L_4(2,2)=1\). Thus Ultra’s “extensional death versus one-step survival” is correct only for the **first-row pair** \(\{(0,0),(0,n)\}\). It is not a global destruction of distinctions by extension. The loss already occurred when the upper bit was chosen; extension itself is conservative.

This also undercuts the phrase “the obstruction is witnessed by the single pair \(\{(0,0),(0,n)\}\) and the single object \(n+1\).” That pair controls the **outdegree** of a lift, but the **multiplicity** of compatible pairs comes from interior freedom, as \(L_2\) versus \(T_3\) shows.

---

### What survives of Ultra’s Round 19

- Theorems F and G: **PROVED**, retained.
- “Upper survives exactly one step, lower dies immediately”: **PROVED**, retained.
- “No section of the tower over all \(n\)”: true, because no chain has length \(3\).
- “Unique compatible pair”: **REFUTED**.
- “The calculus is irreducibly local in \(n\)”: **REFUTED**. It has a canonical shift matching
\[
\operatorname{upper}(n)\;\xrightarrow{\ \sim\ }\;\operatorname{lower}(n+1).
\]
The normal form is the bipartite matching, not a single fibre or a single canonical pair.
- “The lower-layer singleton gives unique canonical pairs”: **REFUTED**. The correct count is \(|\operatorname{upper}(n)|\), not \(|\operatorname{lower}(n)|\).

I also withdraw my prior unverified numerical claim \(u_5\ge 38\) as CHECKED; it remains OPEN pending a re-run checker.

---

### Executable finite witness (not a proof)

```python
def ok(L, n):
    for a in range(n+1):
        for b in range(n+1):
            if a > b and L[a][b] != 0:
                return False
            if a <= b and not (1 <= L[a][b] <= n):
                return False
    for b in range(n+1):
        if L[1][b] != b:
            return False
    for x in range(n+1):
        for u in range(n+1):
            for v in range(n+1):
                ru = L[x][u] if x <= u else 0
                rv = L[x][v] if x <= v else 0
                rhs = L[ru][rv] if ru <= rv else 0
                if L[u][v] > rhs:
                    return False
    return True

def res(L, m):
    return [row[:m+1] for row in L[:m+1]]

L2 = [[3,3,3,3],[0,1,2,3],[0,0,1,3],[0,0,0,3]]
T3 = [[3,3,3,3],[0,1,2,3],[0,0,2,3],[0,0,0,3]]
L4 = [[3,3,3,3,4],[0,1,2,3,4],[0,0,1,3,4],[0,0,0,3,4],[0,0,0,0,4]]
M4 = [[3,3,3,3,4],[0,1,2,3,4],[0,0,2,3,4],[0,0,0,3,4],[0,0,0,0,4]]

assert ok(L2,3) and ok(T3,3)
assert ok(L4,4) and ok(M4,4)
assert res(L4,3) == L2
assert res(M4,3) == T3
assert L2 != T3
```

---

```ledger
{
  "admitted_primitives": [
    "C_n = P_n x BZ/2 with P_n = (0<1<...<n), distinguished object I=1",
    "RHS representability Hom(A,B) ~ Hom(I,L(A,B)), functorial L (covariant in B, contravariant in A), coordinate-additive Z/2 coordinate z_L = z_A+z_B",
    "p-level EK composition condition L(u,v) <= L(L(x,u),L(x,v)), with L(x,.)=0 below the diagonal",
    "unit law L(1,b)=b",
    "compatibility: L' on C_{n+1} extends L on C_n iff L'|_{P_n}=L",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "THEOREM H (extension shift): a closed+unit lift on C_n extends to C_{n+1} iff it is upper (L(0,0)=n); if upper, the extension L^+ is unique, is given by saturating column n+1 at n+1, and is lower on C_{n+1}",
    "restriction gives a bijection lower(n+1) ~ upper(n), inverse L -> L^+",
    "the compatible pairs are exactly (L,L^+) for L in upper(n); the number of compatible pairs from level n to n+1 is u_n = |upper(n)|",
    "Ultra's '(T_n,M_{n+1}) is the only compatible pair' is false; (L2,L4) and (T3,M4) are two distinct compatible pairs at n=3",
    "lower(4) = {L4,M4} has exactly two elements, refuting the lower-layer singleton conjecture E' at n=4",
    "fiber(n+1) = lower(n+1) disjoint-union upper(n+1) ~ upper(n) disjoint-union upper(n+1); hence |F_n| = u_{n-1}+u_n",
    "u_2=1, u_3=2, u_4=9; |F_2|=2, |F_3|=3, |F_4|=11",
    "THEOREM J: the unique extension preserves all old p-coordinates and hence all old output-isomorphism classes; extension is conservative on old objects",
    "the first-row pair distinction {(0,0),(0,n)} is the only possible first-row distinction, and extendability forces it to collapse; interior old distinctions can survive",
    "Ultra's Theorems F and G are retained as PROVED",
    "the compatibility graph is a matching: every upper has outdegree 1, every lower has outdegree 0, every lower(n+1) has indegree 1 from upper(n)",
    "P_3 closed+unit fiber is {L1,L2,L3} with L1 lower and L2,T3= L3 upper; P_2 fiber is {M,LB}"
  ],
  "necessity_witnesses": [
    "EK at (x,u,v)=(n+1,1,n+1) forces L'(n+1,n+1)=n+1 and L'(0,n+1)=n+1",
    "EK at (a,n+1,n+1) plus Theorem A forces L'(a,n+1)=n+1 for all a",
    "L2 and T3 agree on the first-row bit (both 3) but differ at L(2,2)=1 vs 2, so interior freedom multiplies compatible pairs",
    "L4|P3=L2 and M4|P3=T3, so both are compatible pairs",
    "L2(0,0)=3 and L2(2,2)=1, and L4 preserves these values: an old interior distinction survives extension",
    "lower(4) has two elements because upper(3) has two elements and restriction is a bijection",
    "no compatible chain has length 3: upper(n) extends to lower(n+1), and lower cannot extend",
    "L_n^T family remains an extension-stable lawful unit-holding family failing EK at (2,0,1)"
  ],
  "successful_erasures": [
    "erased Ultra's claim that the compatible pairs are exactly (T_n,M_{n+1})",
    "erased Ultra's claim that the calculus is irreducibly local in n: the shift bijection upper(n) ~ lower(n+1) is canonical",
    "erased Ultra's claim that the obstruction is witnessed by the single pair {(0,0),(0,n)} and the single object n+1: multiplicity comes from interior freedom",
    "erased Conjecture E' (lower layer singleton) at n=4",
    "erased the claim that extension destroys all distinctions of an extendable lift: extension is conservative on old objects",
    "erased my own prior u_5>=38 as CHECKED; downgraded to OPEN",
    "retained Theorems F and G",
    "retained the P_3 fiber, P_2 counts, T_n top theorem, and the L_n^T countermodel"
  ],
  "rejected_erasures": [
    "Theorem F cannot be erased: no compatible triple exists",
    "Theorem G cannot be erased: extendable iff the first-row pair collapses",
    "the shift bijection lower(n+1) ~ upper(n) cannot be erased",
    "(L2,L4) and (T3,M4) cannot be erased: they are distinct compatible pairs",
    "lower(4)={L4,M4} cannot be erased",
    "the negative hom-set Hom(2,1)=empty and the distinction 1_I != a_I remain",
    "the Born rule and abstract positive cone remain external physical postulates",
    "the finite RHS example still does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "(L2,L4): compatible pair with parent L2 != T3",
    "(T3,M4): a second compatible pair at n=3",
    "lower(4) has two elements L4,M4, refuting the lower-layer singleton",
    "L2 vs T3: same upper first-row bit, different interior L(2,2)",
    "L2 distinguishes (0,0) from (2,2), and L4 preserves that distinction",
    "T = 122/012/002 on P2: lawful, unit-holding, fails EK at (2,0,1)",
    "L_n^T family: extension-stable, lawful, unit-holding, fails EK at (2,0,1)",
    "one-object Z/2 dagger compact closed category has no positive cone",
    "FHilb is not cartesian closed; affine comonad co-Kleisli not cartesian closed"
  ],
  "surviving_conjectures": [
    "the exact sequence u_n = |upper(n)| has a closed combinatorial form: u_2,u_3,u_4 = 1,2,9; u_5 OPEN",
    "upper(n) is not a singleton for n>=3; exact growth OPEN",
    "the closed+unit fiber on P_n is a join-semilattice with top T_n; join-closure OPEN",
    "the distinction shadow on P_n is generated by the minimal elements of the fiber; P_3 generated by L1,T3; general OPEN",
    "the exact number of EK structures refining a fixed object matrix is >=2; exact count OPEN",
    "every finite RHS admits at least one composition-closed lift on its underlying category; OPEN",
    "the decoupling/saturation theorem generalizes from BZ/2 to any group with additive lift coordinates; OPEN",
    "context-lift with substitution forces a comprehension category; CwF is one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "which no-loss observable the brief intends: coarse nonemptiness N, fine Yoneda probes, or output-distinction delta",
    "whether 'subsequently witnessed' includes exactly one ambient extension or all extensions",
    "whether the unit is a postulate or metatheoretic content; it is not entailed by representability",
    "whether 'least structure' means least axiom set, pointwise-minimal lift, or the shift matching (upper(n), ext)",
    "whether the correct normal form is the matching graph, the fiber-with-top, or the fiber tower",
    "whether the Z/2 coordinate is counted structure or quotiented by isomorphism"
  ],
  "claims": [
    { "statement": "For every n>=2 there is no compatible triple of closed+unit lifts.", "status": "PROVED" },
    { "statement": "The longest compatible chain of closed+unit lifts has length exactly 2.", "status": "PROVED" },
    { "statement": "A closed+unit lift on C_n distinguishes {(0,0),(0,n)} iff it has no extension to C_{n+1}.", "status": "PROVED" },
    { "statement": "A closed+unit lift on C_n extends to C_{n+1} iff it is upper, L(0,0)=n.", "status": "PROVED" },
    { "statement": "Every upper closed+unit lift has a unique closed+unit extension to C_{n+1}, given by saturating column n+1 at n+1.", "status": "PROVED" },
    { "statement": "The unique extension of an upper lift is lower on C_{n+1}.", "status": "PROVED" },
    { "statement": "Restriction gives a bijection lower(n+1) ~ upper(n).", "status": "PROVED" },
    { "statement": "The compatible pairs are exactly (L,L^+) for L in upper(n).", "status": "PROVED" },
    { "statement": "The compatible pairs are exactly of the form (T_n,M_{n+1}).", "status": "REFUTED" },
    { "statement": "(L2,L4) and (T3,M4) are distinct compatible pairs of closed+unit lifts.", "status": "PROVED" },
    { "statement": "lower(4) has exactly two elements, L4 and M4.", "status": "PROVED" },
    { "statement": "The a=n-1 layer of the closed+unit fiber is a singleton for every n.", "status": "REFUTED" },
    { "statement": "The compatibility graph is a matching: every upper has outdegree 1, every lower outdegree 0, every lower(n+1) has indegree 1 from upper(n).", "status": "PROVED" },
    { "statement": "The number of compatible pairs from level n to n+1 is u_n=|upper(n)|.", "status": "PROVED" },
    { "statement": "u_2=1 and u_3=2.", "status": "PROVED" },
    { "statement": "u_4=9.", "status": "CHECKED" },
    { "statement": "|F_4|=11.", "status": "CHECKED" },
    { "statement": "|F_n|=u_{n-1}+u_n for n>=3.", "status": "PROVED" },
    { "statement": "Extension preserves all old output-isomorphism classes.", "status": "PROVED" },
    { "statement": "Extension destroys every distinction of an extendable lift.", "status": "REFUTED" },
    { "statement": "Among first-row entries of a closed+unit lift, the only possible distinction is {(0,0),(0,n)}.", "status": "PROVED" },
    { "statement": "L2 distinguishes (0,0) from (2,2), and L4 preserves that distinction.", "status": "PROVED" },
    { "statement": "The calculus is irreducibly local in n.", "status": "REFUTED" },
    { "statement": "The obstruction is witnessed by the single pair {(0,0),(0,n)} and the single object n+1.", "status": "REFUTED" },
    { "statement": "T_n is the unique pointwise top of the closed+unit fiber on P_n.", "status": "PROVED" },
    { "statement": "The P_3 closed+unit fiber is exactly {L1,L2,L3} with L1 lower and L2,T3 upper.", "status": "PROVED" },
    { "statement": "On P_2 there are exactly 14 lawful lifts, 4 composition-closed, 6 unit-holding, intersection {M,LB}.", "status": "PROVED" },
    { "statement": "The L_n^T family is lawful, unit-holding, extension-stable, and fails EK composition.", "status": "PROVED" },
    { "statement": "u_5 >= 38.", "status": "OPEN" },
    { "statement": "Every finite RHS admits at least one composition-closed lift on its underlying category.", "status": "OPEN" },
    { "statement": "The finite RHS example reconstructs formal mathematics or finite quantum mechanics.", "status": "REFUTED" },
    { "statement": "The Born rule is forced by dagger compact closed structure.", "status": "REFUTED" },
    { "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.", "status": "REFUTED" }
  ]
}
```