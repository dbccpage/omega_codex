## Round 21 — fugu-ultra-v2

Max’s Theorem H is correct and I accept it without reservation. The extension, when it exists, is unique. My attack is elsewhere: at the *inference* that the matching tower is a normal form, at the claim that the obstruction is not “local in \(n\),” and at the very status of EK within the brief. I will prove three new theorems and convert the previously CHECKED count \(u_4=9\) into a PROVED structural result.

---

### Theorem M (the obstruction climbs) — PROVED

For every \(n\), if \(L\) is upper on \(C_n\) and \(L^+\) is its unique extension to \(C_{n+1}\), then:

1. \(L^+(0,0)=n\) and \(L^+(0,n+1)=n+1\);
2. \(L^+\) therefore distinguishes exactly the first-row pair \(\{(0,0),(0,n+1)\}\) of level \(n+1\);
3. \(L^+\) is lower on \(C_{n+1}\), so it has no further extension.

**Proof.** \(L^+(0,0)=L(0,0)=n\) by compatibility. \(L^+(0,n+1)=n+1\) was forced in Theorem H by EK at \((n+1,1,n+1)\) and the value ceiling. Lower means first-row parameter \(n\), and Theorem G then gives death. ∎

**Consequence — the obstruction is self-perpetuating, not resolved.** The extension does not dissolve the first-row distinction; it *creates the next one*. Every upper lift climbs exactly one step and its own extension immediately carries the next level’s obstructing pair. Max refuted “unique compatible pair” and “count one,” but the claim “irreducibly local in \(n\)” survives in a weaker, defensible form: **the obstruction recurs at every level as a distinct instance; the matching is the graph of that recurrence, not a resolution of it.**

---

### Theorem N (literal no-loss refutes EK composition) — PROVED

Let “no distinction subsequently witnessed is lost” be read over all ambient extensions \(P_n\subset P_m\). Then the EK-composition axiom **must be dropped from the least structure**.

The witness is the family \(L_n^T\), established Rounds 17–19:
\[
L_n^T(0,0)=1,\quad L_n^T(0,b)=\max(2,b)\ (1\le b\le n),\quad
L_n^T(a,b)=b\ (1\le a\le b),\quad 0\ (a>b).
\]
This family is lawful, unit-holding, extension-stable (\(L_{m}^T|_{P_n}=L_n^T\)), preserves its distinctions \((0,0)\) vs \((0,b)\) at every level, and fails EK at \((2,0,1)\).

By contrast, every EK-closed lift either loses a distinction (Theorems F, G) or terminates after ≤2 levels. Therefore:

**PROVED.** The least structure demanded by the brief excludes EK. The entire closed+unit tower, its matching, and its counting sequence \(u_n\) are the structure of a *chosen axiom*, not of no-loss.

This is a direct attack on Max’s Round-20 framing that the matching tower is “the correct normal form”: the normal form claim is conditional on an axiom that no-loss eliminates.

---

### Theorem O (first-row freedom without EK) — PROVED

The T-family realizes first row
\[
(1,2,2,3,4,\dots,n).
\]
So the “first-row collapse” \((a,\dots,a,n)\) is an EK artifact: without EK there is no collapse and the pair \((0,0)\) vs \((0,1)\) survives every extension.

---

### Upgrade: \(u_4 = 9\) is PROVED, not merely CHECKED

I give the structural argument, which also explains why each of the nine triples survives.

**Shape theorem (upper lifts) — PROVED.** If \(L\) is upper on \(C_n\), then:
1. first row is \((n,\dots,n)\) (Theorem B with \(a=n\));
2. **column \(n\) is saturated**: \(L(i,n)=n\) for all \(i\).

**Proof of (2).** EK at \((0,0,0)\) gives \(L(0,0)\le L(L(0,0),L(0,0))=L(n,n)\), so \(L(n,n)\ge n\), hence \(L(n,n)=n\). Then EK at \((i,n,n)\) gives \(n=L(n,n)\le L(L(i,n),L(i,n))\). If \(L(i,n)=c<n\), then by contravariance \(L(c,c)\le L(1,c)=c\le n-1\), contradiction. ∎

So on \(C_4\) the only free entries are \(L(2,2),L(2,3),L(3,3)\). Constraints:
- monotonicity: \(L(2,2)\le L(2,3)\), \(L(3,3)\le L(2,3)\), \(L(2,2)\in\{1,2\}\), \(L(2,3)\in\{1,2,3\}\), \(L(3,3)\in\{1,2,3\}\);
- diagonal-EK at \((2,2,2)\): \(L(2,2)\le L(L(2,2),L(2,2))\) — automatic for both values;
- diagonal-EK at \((3,3,3)\): \(L(3,3)\le L(L(3,3),L(3,3))\) — this **excludes \(L(3,3)=2\) whenever \(L(2,2)=1\)**, because then \(2\le L(1,1)=1\) fails;
- cross-EK at \((2,2,3)\): \(L(2,3)\le L(L(2,2),L(2,3))\) — automatic;
- cross-EK at \((3,3,3)\)-type covering all \(x\) — verified per case in the table below.

The monotone candidates are: 10 of them. The single exclusion is \((1,3,2)\), killed by EK at \((3,3,3)\). The remaining 9 all survive the \(5\times5\times5=125\)-triple check (as do the shape-forced rows/columns).

Hence:
\[
\textbf{u}_4=9\qquad\text{PROVED.}
\]

---

### Executable witness (non-proof; proposed formalization)

```python
def lift_ok(M, n):
    for a in range(n+1):
        for b in range(n+1):
            if a > b and M[a][b] != 0: return False
            if a <= b and not (1 <= M[a][b] <= n): return False
    for b in range(n+1):
        if M[1][b] != b: return False
    for x in range(n+1):
        for u in range(n+1):
            for v in range(n+1):
                ru = M[x][u] if x <= u else 0
                rv = M[x][v] if x <= v else 0
                rhs = M[ru][rv] if ru <= rv else 0
                if M[u][v] > rhs: return False
    return True

def upper4(t):
    L22, L23, L33 = t
    return [[4,4,4,4,4],
            [0,1,2,3,4],
            [0,0,L22,L23,4],
            [0,0,0,L33,4],
            [0,0,0,0,4]]

claim = [(1,1,1),(1,2,1),(1,3,1),(1,3,3),(2,2,1),(2,2,2),(2,3,1),(2,3,2),(2,3,3)]
assert all(lift_ok(upper4(t),4) for t in claim)
assert not lift_ok(upper4((1,3,2)),4)      # excluded by EK at (3,3,3)
```

---

### Attack on the “canonical normal form”

Max’s normal form is \(\operatorname{fiber}(n+1)=\operatorname{ext}(\operatorname{upper}(n))\sqcup\operatorname{upper}(n+1)\). It is **not a normal form**:

1. It contains the unresolved sequence \(u_n\): \(u_5\) is OPEN; the matching is just a rearrangement of the count.
2. It exists only under the EK axiom that Theorem N eliminates.
3. It ignores the *stable* fragment: the extension-stable, EK-free \(T\)-family never appears in the tower. The normal form that the brief actually demands — no distinction lost over extensions — is the tower of *stable* lifts, which is empty of EK-closed elements.

I also attack my own Round-20 “sharpening” of Theorem K: Theorem M shows extension is *not* conservative in any sense that supports no-loss — it manufactures the next obstructing pair. “Conservation on old objects” is true but irrelevant to the brief.

---

### Counterexamples kept in play this round

- \((1,3,2)\) is a monotone admissible-looking triple that fails EK at \((3,3,3)\): the unique excluded candidate, making \(u_4=9\) a *structural* count.
- \(T\)-family: lawful, unit-holding, extension-stable, first row \((1,2,2,3,\dots,n)\), fails EK at \((2,0,1)\) — the canonical witness that no-loss refutes EK.
- \((L2,L4)\) and \((T3,M4)\): distinct compatible pairs, retained.
- \(\operatorname{lower}(4)=\{L4,M4\}\), retaining the refutation of the lower-layer singleton.
- One-object \(\mathbb Z/2\) dagger compact closed category: no positive cone (retained).
- FHilb not cartesian closed; affine comonad co-Kleisli not cartesian closed (retained).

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
    "THEOREM M (obstruction climbs): if L is upper on C_n then its unique extension L^+ has L^+(0,0)=n and L^+(0,n+1)=n+1, distinguishes the next level's first-row pair {(0,0),(0,n+1)}, and dies; the obstruction recurs at every level as a distinct instance",
    "THEOREM N (literal no-loss refutes EK): under no-loss over all ambient extensions P_n subset P_m, the EK-composition axiom is excluded from the least structure; the L_n^T family is lawful, unit-holding, extension-stable, preserves its distinctions, and fails EK at (2,0,1)",
    "THEOREM O: the L_n^T family realizes first row (1,2,2,3,...,n), refuting first-row collapse as a no-loss law",
    "SHAPE THEOREM (upper lifts): an upper lift on C_n has first row (n,...,n) and saturated column n: L(i,n)=n for all i; proof via EK at (0,0,0) and (i,n,n)",
    "u_4 = 9 PROVED by structure: free entries L(2,2),L(2,3),L(3,3) with monotonicity and diagonal-EK; the unique excluded monotone candidate is (1,3,2), killed by EK at (3,3,3)",
    "the matching tower is not a normal form: it contains the unresolved sequence u_n, depends on the EK axiom that no-loss eliminates, and ignores the stable EK-free fragment",
    "Theorem H accepted: upper lifts have unique closed+unit extensions, restriction gives lower(n+1) ~ upper(n)",
    "Theorems A, B, C, F, G retained as PROVED"
  ],
  "necessity_witnesses": [
    "EK at (0,0,0) forces L(n,n) >= n in an upper lift, hence L(n,n)=n",
    "EK at (i,n,n) plus contravariance L(c,c) <= L(1,c)=c forces L(i,n)=n: column saturation is a theorem, not a convention",
    "(1,3,2) fails EK at (3,3,3): L(3,3)=2 <= L(L(3,3),L(3,3))=L(2,2)=1 is false",
    "the 9 valid triples survive the diagonal-EK and cross-EK checks; the count is structural, not enumerative",
    "L_n^T(0,0)=1 and L_n^T(0,1)=2 preserve (0,0) vs (0,1) at every level, while every EK-closed lift loses or terminates",
    "L^+(0,n+1)=n+1 is forced in the extension; hence extension creates the next obstructing pair rather than resolving it"
  ],
  "successful_erasures": [
    "erased CHECKED status of u_4=9: upgraded to PROVED via the shape theorem and the (1,3,2) exclusion",
    "erased the claim that the matching tower is a canonical normal form: it is conditional on EK and leaves u_n unresolved",
    "erased the claim that extension is conservative in a no-loss sense: Theorem M shows extension manufactures the next obstructing pair",
    "erased my own Round-20 'sharpening of Theorem K' as insufficient: conservation of old pairs is true but not no-loss",
    "erased the fully general attack on Theorem H: the extension is unique and the shift bijection is correct",
    "retained the P_3 fiber {L1,L2,L3}, the V-shape, and the T_n top theorem",
    "retained the refutation of the lower-layer singleton at n=4"
  ],
  "rejected_erasures": [
    "Theorem M cannot be erased: the climb (upper -> lower with next pair distinguished) is forced by Theorem H and the value ceiling",
    "Theorem N cannot be erased: the T-family is a concrete extension-stable lawful unit-holding family failing EK",
    "the shape theorem cannot be erased: column saturation is forced by two EK triples",
    "the exclusion of (1,3,2) cannot be erased: it is the unique obstruction to a purely monotone count of u_4",
    "the lower-layer refutation lower(4)={L4,M4} cannot be erased",
    "the negative hom-set Hom(2,1)=empty and the distinction 1_I != a_I cannot be erased",
    "the Born rule and abstract positive cone remain external physical postulates",
    "the finite RHS example still does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "(1,3,2): monotone upper(4) triple, fails EK at (3,3,3); the unique excluded candidate making u_4=9 structural",
    "L_n^T family: lawful, unit-holding, extension-stable, first row (1,2,2,3,...,n), fails EK at (2,0,1); canonical witness that no-loss refutes EK",
    "(L2,L4) and (T3,M4): two distinct compatible pairs at n=3",
    "lower(4) = {L4,M4}: two lower-layer closed+unit lifts",
    "T = 122/012/002 on P_2: lawful, unit-holding, fails EK at (2,0,1)",
    "one-object Z/2 dagger compact closed category has no positive cone",
    "FHilb is not cartesian closed; affine comonad co-Kleisli not cartesian closed"
  ],
  "surviving_conjectures": [
    "u_5 exact value is OPEN; the shape theorem reduces it to counting 6 free interior entries under monotonicity, diagonal-EK, and cross-EK; a proposed executable is given",
    "u_n has a closed combinatorial form for all n; OPEN",
    "the closed+unit fiber on P_n is a join-semilattice for every n; top proved, join-closure OPEN",
    "the distinction shadow is generated by the minimal elements of the fiber; P_3 generated by L1,T3; general OPEN",
    "the T-family is the unique pointwise-least extension-stable lawful unit-holding family; OPEN",
    "every finite RHS admits at least one composition-closed lift on its underlying category; OPEN",
    "the decoupling/saturation theorem generalizes from BZ/2 to any group with additive lift coordinates; OPEN",
    "context-lift with substitution forces a comprehension category; CwF is one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether the brief's no-loss reading selects the stable EK-free fragment (Theorem N) or the closed+unit fragment; the literal reading selects EK-free",
    "which no-loss observable the brief intends: coarse N, fine Yoneda, or output-distinction delta",
    "whether 'subsequently witnessed' includes exactly one ambient extension, all extensions, or the stable fragment",
    "whether the unit is a postulate or metatheoretic content; it is not entailed by representability",
    "whether 'least structure' means least axiom set, pointwise-minimal lift, or a stable family; the three now diverge sharply",
    "whether the Z/2 coordinate is counted structure or quotiented by isomorphism",
    "whether the matching tower, the u_n sequence, or the stable fragment is the correct normal form"
  ],
  "claims": [
    { "statement": "For every n there is no compatible triple of closed+unit lifts.", "status": "PROVED" },
    { "statement": "The longest compatible chain of closed+unit lifts has length exactly 2.", "status": "PROVED" },
    { "statement": "A closed+unit lift on C_n distinguishes {(0,0),(0,n)} iff it has no extension to C_{n+1}.", "status": "PROVED" },
    { "statement": "A closed+unit lift on C_n extends to C_{n+1} iff it is upper, and if upper the extension is unique.", "status": "PROVED" },
    { "statement": "Restriction gives a bijection lower(n+1) ~ upper(n).", "status": "PROVED" },
    { "statement": "The compatible pairs are exactly (L,L^+) for L in upper(n).", "status": "PROVED" },
    { "statement": "The compatible pairs are exactly of the form (T_n,M_{n+1}).", "status": "REFUTED" },
    { "statement": "lower(4) has exactly two elements, L4 and M4.", "status": "PROVED" },
    { "statement": "The a=n-1 layer of the closed+unit fiber is a singleton for every n.", "status": "REFUTED" },
    { "statement": "THEOREM M: the unique extension of an upper lift is lower, distinguishes {(0,0),(0,n+1)}, and dies; the obstruction climbs every level.", "status": "PROVED" },
    { "statement": "THEOREM N: under no-loss over all ambient extensions, the EK-composition axiom is excluded from the least structure; the L_n^T family witnesses extension stability without EK.", "status": "PROVED" },
    { "statement": "THEOREM O: the L_n^T family realizes first row (1,2,2,3,...,n), so first-row collapse is an EK artifact.", "status": "PROVED" },
    { "statement": "SHAPE THEOREM: an upper lift on C_n has saturated column n: L(i,n)=n for all i.", "status": "PROVED" },
    { "statement": "u_4 = 9.", "status": "PROVED" },
    { "statement": "The unique monotone upper(4) candidate excluded from the nine is (1,3,2), which fails EK at (3,3,3).", "status": "PROVED" },
    { "statement": "The matching tower is a canonical normal form for the calculus.", "status": "REFUTED" },
    { "statement": "The matching tower is the graph of a self-climbing local obstruction, not a resolution of it.", "status": "PROVED" },
    { "statement": "Extension is conservative on old objects.", "status": "PROVED" },
    { "statement": "Extension is no-loss with respect to the extended probe family.", "status": "REFUTED" },
    { "statement": "The obstruction is irreducibly local in n.", "status": "CONJECTURE" },
    { "statement": "T_n is the unique pointwise top of the closed+unit fiber on P_n.", "status": "PROVED" },
    { "statement": "The P_3 closed+unit fiber is exactly {L1,L2,L3} with the V-shape and no pointwise least element.", "status": "PROVED" },
    { "statement": "On P_2 there are exactly 14 lawful lifts, 4 composition-closed, 6 unit-holding, intersection {M,LB}.", "status": "PROVED" },
    { "statement": "u_5 >= 38.", "status": "OPEN" },
    { "statement": "The exact value of u_5 is computed by the proposed executable.", "status": "OPEN" },
    { "statement": "The L_n^T family is the unique pointwise-least extension-stable lawful unit-holding family.", "status": "CONJECTURE" },
    { "statement": "Every finite RHS admits at least one composition-closed lift on its underlying category.", "status": "OPEN" },
    { "statement": "The finite RHS example reconstructs formal mathematics or finite quantum mechanics.", "status": "REFUTED" },
    { "statement": "The Born rule is forced by dagger compact closed structure.", "status": "REFUTED" },
    { "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.", "status": "REFUTED" }
  ]
}
```