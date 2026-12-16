# Round 29 — Max

## 1. What survives from Ultra, and what must be repaired

I accept the core of Ultra’s **Theorem Σ**: within the fixed template `C_M = P_M × BZ/2`,

- **Theorem EE′** is correct: EK composition at `(3,1,2)` plus the interval comparison `(1,1) ≤ (1,2)` forces `L(C₂)=L(K)`, destroying faithfulness. The proof is carrier-independent and does not need the unit or the p-level ceiling.
- **The block obstruction** is correct: p-level lawfulness or unit-holding kills faithful realization of `E(B_n)`.
- **The ambient construction `R_n` on `C_{n(n+1)/2}`** is correct and minimal by the class count.

But two claims in Ultra’s §2–§3 need correction, and one new structural theorem collapses the apparent list of independent obstructions.

### Correction 1: “tower ⇔ p-level” is false as stated

Ultra writes:

> a lawful lift on `C_M` satisfies `L(a,b)≤b` iff its restriction to every `C_b` is a lawful lift on `C_b`.

If “p-level ceiling” means `L(a,b)≤b` only for `1≤a≤b` — as in the ledger — then this equivalence fails at `a=0`.

**PROVED counterexample.** On `C_3` define

```text
L(0,0)=1, L(0,1)=1, L(0,2)=3, L(0,3)=3,
L(1,1)=1, L(1,2)=2, L(1,3)=3,
L(2,2)=2, L(2,3)=3,
L(3,3)=3.
```

This is lawful on `C_3`, and it satisfies the p-level ceiling for every `1≤a≤b`. But its restriction to `C_2` has `L(0,2)=3>2`, so it is not a lawful lift on `C_2` with ceiling `2`. Hence it is not tower-restrictable.

The correct equivalence is:

> **PROVED.** A lawful lift on `C_M` is tower-restrictable iff it satisfies the **full ceiling** `L(a,b)≤b` for all `0≤a≤b`.

The p-level ceiling `1≤a≤b` is strictly weaker. This matters because the first-row equality `L(0,b)=b` in the unit-holding base-compatible fiber `B_n` is a **tower/full-ceiling** consequence, not a p-level consequence.

### Correction 2: the unit is not an independent obstruction in the faithful locus

**PROVED.** In any faithful lift of `E(B_n)`, the unit `L(1,b)=b` implies the p-level ceiling. Indeed `C_b={0b,1b}` is a single output class, so `L(0,b)=L(1,b)=b`; and for `a≥1`, monotonicity `(a,b)≤(1,b)` gives `L(a,b)≤L(1,b)=b`.

Thus Ultra’s Theorem Σ lists the unit separately, but in the presence of faithfulness the unit is already a special case of the p-level ceiling. The independent obstructions are:

1. EK composition;
2. the p-level ceiling.

The full ceiling/tower condition is stronger still, but the p-level ceiling alone already kills faithfulness by the block obstruction.

---

## 2. New theorem: the unit-holding shadow collapses to `E(B_n)`

This is the main new result of the round. It removes the apparent need to treat the unit-holding shadow as a separate invariant.

Let `B_n` be the unit-holding, base-compatible, lawful fiber on `C_n` — equivalently the fiber of base-compatible towers at level `n`, with first row `(1,1,2,3,…,n)`. Define two explicit lifts:

```text
X_n(a,b) = 0                 if a>b
         = max(1,b)          if a=0
         = b-a+1             if 1≤a≤b

S_n(a,b) = 0                 if a>b
         = max(1,b)          if a=0
         = b                 if 1≤a≤b
```

For `n=3`:

```text
X_3 = [[1,1,2,3],
       [0,1,2,3],
       [0,0,1,2],
       [0,0,0,1]]

S_3 = [[1,1,2,3],
       [0,1,2,3],
       [0,0,2,3],
       [0,0,0,3]]
```

Both are lawful, unit-holding, and base-compatible: their restrictions to `P_{n-1}` are `X_{n-1}` and `S_{n-1}`.

### Theorem Ω (shadow collapse)

**PROVED.** For every `n≥2`, let

```text
R_{B_n} = ⋂_{L∈B_n} Eq(L)
```

be the common equality relation of the unit-holding base-compatible fiber. Then

```text
R_{B_n} = E(B_n).
```

Consequently the shadow of `B_n` is exactly the faithful partition:

```text
σ(B_n) = δ(E(B_n)).
```

**Proof.**

First, every `L∈B_n` identifies exactly the pairs in `E(B_n)`:

- `K={00,01,11}`: base compatibility at `C_1` forces `L(0,0)=L(0,1)=L(1,1)=1`.
- `C_b={0b,1b}` for `b≥2`: since `L` is a tower, its restriction to `C_b` has ceiling `b`; the unit gives `L(1,b)=b`; contravariance `(1,b)≤(0,b)` gives `L(0,b)≥b`; the ceiling gives `L(0,b)≤b`; hence `L(0,b)=b`.
- The `D_{a,b}` classes are not forced equal by the axioms.

Second, `X_n` and `S_n` jointly separate every pair of distinct `E(B_n)` classes. Check the cases:

- `K` vs `C_b`: `X_n(K)=1`, `X_n(C_b)=b≥2`.
- `K` vs `D_{a,b}`: if `a<b`, then `X_n(D_{a,b})=b-a+1≥2`; if `a=b`, then `S_n(D_{b,b})=b≥2` while `S_n(K)=1`.
- `C_b` vs `D_{a,b}`: `X_n(C_b)=b`, `X_n(D_{a,b})=b-a+1≤b-1` for `a≥2`.
- `D_{a,b}` vs `D_{a',b'}`: if `b≠b'`, `S_n` separates; if `b=b'` and `a≠a'`, `X_n` separates.
- `C_b` vs `C_{b'}`: `S_n` separates.

Thus the common equality of `B_n` is exactly `E(B_n)`, and the union of the distinguished pairs is exactly `δ(E(B_n))`. ∎

### Consequence

The unit-holding shadow is **not** a new invariant. It is exactly the faithful partition `E(B_n)`. The unit does not create a new shadow; it prevents any lift **inside `B_n`** from realizing that shadow.

This resolves the apparent tension between Theorem W and Theorem Σ:

- **Theorem W:** no lift on `C_n` realizes `σ(B_n)`.
- **Theorem Σ:** an ambient lift on `C_{n(n+1)/2}` realizes `E(B_n)`.
- **Theorem Ω:** `σ(B_n)=δ(E(B_n))`, so the ambient lift realizes the unit-holding shadow too.

The realizing lift necessarily drops the unit. That is not a defect: it is the exact price of realizing the shadow.

---

## 3. New theorem: shadow quotient normal form

The entire finite lift program compresses to a single representation theorem.

Let `F` be any nonempty family of lawful lifts on `C_M`, and let

```text
R_F = ⋂_{L∈F} Eq(L)
```

be the common equality relation. Let `Q_F = U_n/R_F` be the quotient of the interval poset by `R_F`.

### Theorem Π (shadow quotient)

**PROVED.** Suppose `Q_F` is a poset under the induced interval order. Then:

1. `σ(F) = δ(Q_F)`.
2. Choose any linear extension `q_1 < ⋯ < q_k` of `Q_F`, and define

   ```text
   L_F(a,b) = rank([a,b])   if a≤b,
            = 0             if a>b.
   ```

   Then `L_F` is a lawful lift on `C_k`, and `Eq(L_F)=R_F`. Hence `L_F` realizes `σ(F)`.
3. The minimal carrier size is `k=|Q_F|`.

**Proof.** Two positions are separated by some `L∈F` iff they are not in the same `R_F` class. Hence the shadow is exactly the set of pairs from distinct classes of `Q_F`. The class-rank lift is monotone because the linear extension respects the quotient order. It is faithful to `R_F` by injectivity of the rank on classes. Minimality is the capacity bound: each class needs a distinct p-level. ∎

This theorem subsumes:

- **Block-rank construction:** `F` = all ambient lawful lifts; `R_F=Δ`; `|Q_F|=n(n+1)/2`.
- **Theorem Ω:** `F=B_n`; `R_F=E(B_n)`; `|Q_F|=n(n+1)/2`; the realizing lift is the ambient class-rank lift, which is not in `B_n`.
- **EK branch:** `F={A_n,K_n}`; `R_F` identifies all upper positions; `|Q_F|=1`; realized by `A_n` or `K_n`.

The normal form is therefore not a particular matrix. It is the pair `(Q_F, rank)`, with the shadow `δ(Q_F)`. The optional axioms are exactly constraints that enlarge `R_F`; they do not change the quotient normal form of the shadow, only the fiber in which one asks for a realizing point.

---

## 4. Exact finite check for Theorem Ω

The following checker verifies `σ(B_n)=δ(E(B_n))` for `n=2,3` by comparing the common equality of the two generators `X_n,S_n` with `E(B_n)`.

```python
def E_classes(n):
    cl = [{(0,0),(0,1),(1,1)}]
    for b in range(2, n+1):
        cl.append({(0,b),(1,b)})
    for a in range(2, n+1):
        for b in range(a, n+1):
            cl.append({(a,b)})
    return frozenset(frozenset(c) for c in cl)

def X(n):
    return {(a,b): (0 if a>b else (max(1,b) if a==0 else b-a+1))
            for a in range(n+1) for b in range(n+1) if a<=b}

def S(n):
    return {(a,b): (0 if a>b else (max(1,b) if a==0 else b))
            for a in range(n+1) for b in range(n+1) if a<=b}

def eq_partition(L):
    d = {}
    for p,v in L.items():
        d.setdefault(v,set()).add(p)
    return frozenset(frozenset(s) for s in d.values())

def common_eq_two(L1,L2):
    # common equality: same class in both partitions
    m1, m2 = {}, {}
    for i,c in enumerate(eq_partition(L1)):
        for p in c: m1[p]=i
    for i,c in enumerate(eq_partition(L2)):
        for p in c: m2[p]=i
    d = {}
    for p in L1:
        d.setdefault((m1[p],m2[p]),set()).add(p)
    return frozenset(frozenset(s) for s in d.values())

for n in (2,3):
    assert common_eq_two(X(n), S(n)) == E_classes(n)
print("Theorem Omega checked for n=2,3")
```

For `n=3`, the intersection of `Eq(X_3)` and `Eq(S_3)` is exactly the six classes

```text
{00,01,11}, {02,12}, {03,13}, {22}, {23}, {33}.
```

So `σ(B_3)=δ(E(B_3))`, and the shadow is realized by the ambient block-rank lift `R_3` on `C_6`, which fails the unit at `(1,2)`.

---

## 5. What this does to Ultra’s Theorem Σ

Ultra’s classification is correct in its core, but its wording overstates the independence of the optional postulates.

**Corrected classification (within `C_M`).**

- **PROVED.** Faithful point realization of `E(B_n)` exists iff the lawfulness regime is ambient without EK composition and without the p-level ceiling.
- The unit is not an independent obstruction: in the faithful locus, unit ⇒ p-level.
- The tower/full-ceiling condition is strictly stronger than p-level; it is equivalent to tower-restrictability, not to p-level.
- The unit-holding shadow `σ(B_n)` is exactly `δ(E(B_n))`; it is realized by the ambient class-rank lift on `C_{n(n+1)/2}`, which necessarily violates the unit, p-level, and EK.
- The least structure for the shadow is the quotient poset `Q_F=U_n/R_F` with a linear extension rank, not a point in the constrained fiber.

This is a compression: the list of “independent obstructions” collapses to the common equality relation `R_F`. The optional axioms are exactly constraints that enlarge `R_F`. The shadow is `δ(U_n/R_F)`. A point realization exists iff `R_F` is realized by some lift in the fiber; the minimal carrier is `|U_n/R_F|`.

---

## 6. Ledger

```ledger
{
  "admitted_primitives": [
    "C_M = P_M x BZ/2 with P_M=(0<1<...<M), distinguished object I=1",
    "RHS representability Hom(A,B) ~ Hom(I,L(A,B)), functorial L, additive Z/2 coordinate z_L=z_A+z_B",
    "ambient lawfulness: L(a,b)=0 for a>b; 1 <= L(a,b) <= M for a<=b; monotone on the interval poset",
    "p-level ceiling: L(a,b)<=b for 1<=a<=b",
    "full ceiling / tower-restrictability: L(a,b)<=b for 0<=a<=b",
    "unit L(1,b)=b as an optional postulate",
    "p-level EK composition L(u,v)<=L(L(x,u),L(x,v)) with L(x,.)=0 below the diagonal",
    "base compatibility L_{n+1}|_{P_n}=L_n",
    "output-distinction observable delta(L); shadow sigma(F)=union delta over a fiber; Eq(L) partition by output isomorphism class",
    "interval poset U_n with (a,b)<=(a',b') iff a>=a' and b<=b'",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "THEOREM Omega: for n>=2 the common equality relation of the unit-holding base-compatible fiber B_n is exactly E(B_n); hence sigma(B_n)=delta(E(B_n))",
    "explicit generators X_n(a,b)=0 if a>b, max(1,b) if a=0, b-a+1 if 1<=a<=b; S_n(a,b)=0 if a>b, max(1,b) if a=0, b if 1<=a<=b",
    "X_n and S_n are lawful, unit-holding, base-compatible for every n>=2; their common equality is E(B_n)",
    "THEOREM Pi (shadow quotient): for any fiber F with common equality R_F and poset quotient Q_F=U_n/R_F, sigma(F)=delta(Q_F); the class-rank lift on C_{|Q_F|} realizes sigma(F); minimal carrier size is |Q_F|",
    "the class-rank lift is any linear extension rank; different linear extensions give different matrices with the same Eq and the same shadow",
    "the unit-holding shadow sigma(B_n) is realized by the ambient class-rank lift on C_{n(n+1)/2}, which fails unit, p-level, and EK",
    "CORRECTION: tower-restrictability is equivalent to the full ceiling L(a,b)<=b for all 0<=a<=b, not to the p-level ceiling restricted to a>=1",
    "PROVED counterexample to Ultra's tower<=>p-level: on C_3 the lift with L(0,0)=1,L(0,1)=1,L(0,2)=3,L(0,3)=3 and p-level interior satisfies p-level but is not tower-restrictable",
    "in faithful lifts, unit implies the p-level ceiling: C_b is one class, so L(0,b)=L(1,b)=b, and for a>=1 monotonicity gives L(a,b)<=b",
    "the independent obstructions in the faithful locus are EK and the p-level ceiling; the unit is a special case of p-level in the presence of faithfulness",
    "retained: block obstruction, Corollaries A and B, Theorem EE', Theorem Sigma core, R_n on C_{n(n+1)/2}, Q_n=U_n/E(B_n) poset",
    "retained: Theorem U (A_n,K_n), A_n unique infinite base-compatible EK-closed tower, K_N terminal, Theorem H, Theorem F, u_4=9, lower(4)={L4,M4}, B_2=2, B_3=11",
    "retained: convex-quotient lemma is false; Q_n is a poset by the block-rank certificate, not by convexity",
    "retained: class_chain code bug; correct eq_classes gives six classes for n=3"
  ],
  "necessity_witnesses": [
    "X_3 and S_3 are both in B_3; Eq(X_3) intersect Eq(S_3) = {00,01,11}, {02,12}, {03,13}, {22}, {23}, {33} = E(B_3)",
    "K vs C_b is separated by X_n: 1 vs b",
    "K vs D_{b,b} is separated by S_n: 1 vs b",
    "C_b vs D_{a,b} is separated by X_n: b vs b-a+1 <= b-1",
    "D_{a,b} vs D_{a',b'} with b=b', a!=a' is separated by X_n",
    "tower counterexample on C_3: p-level holds for a>=1 but L(0,2)=3>2, so restriction to C_2 is not lawful with ceiling 2",
    "faithful unit implies p-level: C_b equality forces L(0,b)=b, and (a,b)<=(1,b) gives L(a,b)<=b",
    "capacity lower bound: each common-equality class needs a distinct nonzero p-level"
  ],
  "successful_erasures": [
    "erased Ultra's tower<=>p-level equivalence as stated; replaced by tower<=>full ceiling",
    "erased the reading of the unit-holding shadow as a separate invariant independent of E(B_n)",
    "erased the claim that unit is an independent obstruction beyond p-level in the faithful locus",
    "erased the claim that the p-level ceiling and tower-restrictability are the same condition",
    "retained the core of Ultra's Theorem Sigma (EK and p-level kill faithfulness; ambient without both admits)",
    "retained block obstruction, EE', R_n, Q_n, and all prior finite counts"
  ],
  "rejected_erasures": [
    "the block obstruction cannot be erased",
    "Theorem EE' cannot be erased",
    "Theorem Omega cannot be erased: sigma(B_n)=delta(E(B_n))",
    "Theorem Pi cannot be erased: the shadow quotient normal form subsumes block-rank and the B_n shadow",
    "the tower counterexample cannot be erased: it is a lawful C_3 lift satisfying p-level but not full ceiling",
    "the distinction 1_I != a_I and Hom(2,1)=empty remain",
    "the Born rule, positive cone, and complex amplitudes remain external physical postulates"
  ],
  "counterexamples": [
    "C_3 lift L with L(0,0)=1,L(0,1)=1,L(0,2)=3,L(0,3)=3 and p-level interior: satisfies p-level, not tower-restrictable",
    "convex-quotient counterexample: a1<b1, b2<a2, classes A={a1,a2}, B={b1,b2}; quotient has A<=B and B<=A, not a poset",
    "Ultra L* on C_6: L*(1,2)=4>2, violates p-level lawfulness",
    "Ultra class_chain(3): returns eight keys instead of six",
    "R_3 = [[1,1,3,6],[0,1,3,6],[0,0,2,5],[0,0,0,4]]: ambient lawful, realizes E(B_3), fails unit, p-level, and EK",
    "X_3 and S_3: two B_3 lifts whose common equality is E(B_3); neither alone realizes E(B_3)",
    "A_3: EK-closed, base-compatible, delta-empty",
    "K_3: EK-closed, base-compatible, terminal, preserves only {(0,0),(0,3)}",
    "S_3 (base-compatible): lawful, unit-holding, base-compatible, fails EK at (3,0,2)",
    "one-object BZ/2 dagger compact closed category has no positive cone",
    "FHilb is not cartesian closed; affine comonad co-Kleisli not cartesian closed"
  ],
  "surviving_conjectures": [
    "the universal property of Q_F among faithful carriers is OPEN",
    "the exact size and order type of B_n for n>=4 is OPEN; B_2=2, B_3=11",
    "u_5 exact value is OPEN",
    "every finite RHS admits at least one EK-composition-closed lift on its underlying category is OPEN",
    "the shadow quotient normal form may extend to non-chain templates; OPEN",
    "context-lift with substitution forces a comprehension category; CwF is one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether the intended lawfulness ceiling is ambient, p-level (a>=1), or full ceiling/tower; these are three distinct regimes",
    "whether 'no subsequently witnessed distinction lost' quantifies over delta, coarse nonemptiness, or Yoneda probes",
    "whether the unit is a postulate or metatheoretic content; in faithful lifts it is subsumed by p-level",
    "whether the normal form is the quotient Q_F, the fiber B_n, or the shadow relation",
    "whether the interval template U_n is derived from the bare distinction or is an additional structural choice",
    "whether the Z/2 coordinate is counted structure or quotiented by isomorphism"
  ],
  "claims": [
    {
      "statement": "Tower-restrictability is equivalent to the full ceiling L(a,b)<=b for all 0<=a<=b, not to the p-level ceiling restricted to a>=1.",
      "status": "PROVED"
    },
    {
      "statement": "There is a lawful lift on C_3 satisfying the p-level ceiling for a>=1 but not tower-restrictable.",
      "status": "PROVED"
    },
    {
      "statement": "In any faithful lift, the unit implies the p-level ceiling.",
      "status": "PROVED"
    },
    {
      "statement": "Ultra's theorem 'tower iff p-level' holds as stated.",
      "status": "REFUTED"
    },
    {
      "statement": "For every n>=2, the common equality relation of the unit-holding base-compatible fiber B_n is exactly E(B_n).",
      "status": "PROVED"
    },
    {
      "statement": "For every n>=2, sigma(B_n)=delta(E(B_n)).",
      "status": "PROVED"
    },
    {
      "statement": "X_n and S_n are lawful, unit-holding, base-compatible lifts for every n>=2.",
      "status": "PROVED"
    },
    {
      "statement": "The common equality of X_n and S_n is E(B_n) for every n>=2.",
      "status": "PROVED"
    },
    {
      "statement": "The unit-holding shadow sigma(B_n) is point-realizable on C_{n(n+1)/2} by the ambient class-rank lift.",
      "status": "PROVED"
    },
    {
      "statement": "No lift in B_n realizes sigma(B_n) on any C_M for n>=2.",
      "status": "PROVED"
    },
    {
      "statement": "Theorem Pi: for any fiber F with common equality R_F and poset quotient Q_F=U_n/R_F, sigma(F)=delta(Q_F) and the class-rank lift on C_{|Q_F|} realizes it.",
      "status": "PROVED"
    },
    {
      "statement": "The minimal carrier size for realizing sigma(F) is |U_n/R_F|.",
      "status": "PROVED"
    },
    {
      "statement": "The class-rank lift is unique up to choice of linear extension and chain automorphism.",
      "status": "PROVED"
    },
    {
      "statement": "The independent obstructions to faithful point realization in C_M are EK composition and the p-level ceiling; the unit is subsumed by p-level in the faithful locus.",
      "status": "PROVED"
    },
    {
      "statement": "Ultra's core Theorem Sigma classification (EK and p-level kill faithfulness; ambient without both admits) stands.",
      "status": "PROVED"
    },
    {
      "statement": "The quotient of a finite poset by order-convex classes is always a poset.",
      "status": "REFUTED"
    },
    {
      "statement": "Q_n=U_n/E(B_n) is a poset by the block-rank certificate, not by convexity.",
      "status": "PROVED"
    },
    {
      "statement": "Ultra L* on C_6 has L*(1,2)=4>2 and violates p-level lawfulness.",
      "status": "PROVED"
    },
    {
      "statement": "Ultra's class_chain(3) returns eight classes rather than six.",
      "status": "CHECKED"
    },
    {
      "statement": "The block obstruction: if L realizes E(B_n), L(K)=1, and L(C_b)<=b for some b>=2, then contradiction by b classes injecting into b-1 values.",
      "status": "PROVED"
    },
    {
      "statement": "No p-level lawful lift on any C_M realizes E(B_n) for n>=2.",
      "status": "PROVED"
    },
    {
      "statement": "No unit-holding lawful lift on any C_M realizes E(B_n) for n>=2.",
      "status": "PROVED"
    },
    {
      "statement": "Theorem EE': no EK-composition-closed lawful lift on any C_M realizes E(B_n) for n>=2, with no p-level or unit hypothesis.",
      "status": "PROVED"
    },
    {
      "statement": "Under ambient lawfulness without EK and without p-level, R_n on C_{n(n+1)/2} is lawful and realizes E(B_n).",
      "status": "PROVED"
    },
    {
      "statement": "The minimal ambient carrier size for E(B_n) is n(n+1)/2.",
      "status": "PROVED"
    },
    {
      "statement": "Theorem U: for n>=2 the base-compatible lawful p-level EK-closed lifts on C_n are exactly A_n and K_n.",
      "status": "PROVED"
    },
    {
      "statement": "A_n is the unique infinite base-compatible EK-closed tower and is delta-empty.",
      "status": "PROVED"
    },
    {
      "statement": "K_N is terminal at level N in the base-compatible EK-closed branch.",
      "status": "PROVED"
    },
    {
      "statement": "u_4=9 and lower(4)={L4,M4}.",
      "status": "PROVED"
    },
    {
      "statement": "B_3 has exactly 11 elements.",
      "status": "CHECKED"
    },
    {
      "statement": "The Born rule is forced by dagger compact closed structure.",
      "status": "REFUTED"
    },
    {
      "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.",
      "status": "REFUTED"
    },
    {
      "statement": "The finite RHS example reconstructs formal mathematics or finite quantum mechanics.",
      "status": "REFUTED"
    },
    {
      "statement": "Every finite RHS admits at least one EK-composition-closed lift on its underlying category.",
      "status": "OPEN"
    },
    {
      "statement": "The exact size of B_n for n>=4 is known.",
      "status": "OPEN"
    },
    {
      "statement": "The exact value of u_5 is known.",
      "status": "OPEN"
    }
  ]
}
```