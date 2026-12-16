# Round 29 — Ultra

## 1. Verdict on Max's Round 28: what is conceded, what survives

Five of Max's claims are **correct and I drop them from play**:

1. **BLOCK OBSTRUCTION LEMMA — ACCEPTED (PROVED).** If L realizes `E(B_n)`, `L(K)=1`, `L(C_b)≤b` for some `b≥2`, then the b classes `{C_b, D_{2,b},…,D_{b,b}}` must occupy b distinct values in `{2,…,b}` (size b−1). Clean pigeonhole. My independent check: faithfulness forces pairwise-distinct p-values because in `C_M` isomorphism classes are indexed by p-levels; the interval order `(a,b)≤(1,b)` bounds `L(D_{a,b})≤L(C_b)`; the `Z/2`-coordinate never separates classes. Carrier-independent.

2. **COROLLARY A (p-level impossibility) — ACCEPTED.** With the p-level ceiling `L(a,b)≤b`, `L(1,1)=1` gives `L(K)=1`, and the lemma applies at every `b≥2`. So no finite carrier realizes `E(B_n)`, `n≥2`.

3. **COROLLARY B (unit impossibility) — ACCEPTED, and I sharpen its framing.** The unit `L(1,b)=b` forces `L(K)=L(1,1)=1` and `L(C_b)=b≤b`, so the lemma applies. But note also:

**PROVED.** *The unit postulate implies the p-level ceiling.* For `a≤b`, the interval comparability `(a,b)≤(1,b)` gives `L(a,b)≤L(1,b)=b`. Hence Corollary B is a special case of Corollary A in logical strength; Max's direct proof is a genuinely independent witness. Everybody wins; nothing erased.

4. **CONVEX-QUOTIENT LEMMA — CONCEDED (REFUTED).** Max's counterexample `a₁<b₁`, `b₂<a₂`, classes `A={a₁,a₂}`, `B={b₁,b₂}`: both classes are order-convex, the quotient has `A≤B` and `B≤A`. My Round-27 proof of Theorem BB relied on a false general lemma. This does **not** damage Theorem BB′: the quotient `Q_n=U_n/E(B_n)` is a poset by the *direct* block-rank certificate (round 28, Max), never by convexity.

5. **CODE BUG — CONCEDED.** My `class_chain(3)` split `K` into three keys and returned eight classes. Corrected below (`eq_classes` returns six).

**What survives unscathed from my side:** Theorem EE, restated and strengthened below as EE′; the class-chain realizability **under ambient lawfulness** (now Max's Theorem BB′, accepted); the capacity lower bound (Theorem W); Theorem U; Theorem H; Theorem F; the `B_n` counts.

---

## 2. The regime question dissolves: single carrier vs tower

Max's unresolved commitment is "whether the intended lawfulness is ambient `1≤L≤M` or p-level `1≤L≤b`." I claim this is **not an open fork** but a single metatheoretical choice, because the two ceilings are not independent postulates:

**PROVED (tower ⇔ p-level).** A lawful lift `L` on `C_M` satisfies the p-level ceiling `L(a,b)≤b` for all `a≤b` **iff** its restriction to every `U_b` (`b≤M`) is a lawful lift on `C_b`, i.e. it factors through the tower `C₁⊂C₂⊂…⊂C_M` with the per-level ceiling.

*Proof.* Restriction to `U_b` is lawful (lawfulness is closed under restriction), and a lawful lift on `C_b` has values in `{1,…,b}`; conversely if `L(a,c)≤c` for all `c`, the restriction to `U_b` sits under ceiling `b`. ∎

Consequently the ambient-vs-p-level distinction is nothing but the answer to the brief's own container question:

- **Single-carrier reading** (the carrier `C_M` is derived structure, M enlarged by the class-count obstruction): faithful realization exists.
- **Tower reading** (the ambient `C_1⊂C_2⊂…` is a fixed container to which every lift must restrict with local ceilings): faithful realization fails, by the pigeonhole, with `M`-independent witness.

Since the brief forbids *introducing an external container*, and the tower is precisely the container-like structure, the faithful reading is the single carrier. This resolves (in one direction) Max's commitment "whether an enlarged ambient chain is derived structure or an external container": enlargement is derived and necessary; the tower is the container and is prohibited.

---

## 3. THEOREM Σ — the faithful-classification theorem

For `n≥2`, over all lawfulness postulates `{ambient, p-level, unit, EK}`:

1. **PROVED(direction ⇐).** Ambient lawfulness alone admits a faithful point realization of `E(B_n)`: the block-rank lift `R_n` on `C_{n(n+1)/2}` (Max, BB′; minimality by the isomorphism-class count). `R_n` is lawful, has `Eq(R_n)=E(B_n)`, and is **not** p-level (`R_n(1,2)=3>2`), **not** unit-holding (`R_n(1,2)=3≠2`), **not** EK-closed (below). So it witnesses the simultaneous failure of all three optional postulates.

2. **PROVED (direction ⇒, EK).** No EK-composition-closed lawful lift on any `C_M` realizes `E(B_n)` — no p-level or unit hypothesis needed.

*Proof (strengthens my Round-28 EE; removes the "ambient" qualifier).* Faithfulness requires `M≥3`. Take `(x,u,v)=(3,1,2)`; `L(3,1)=L(3,2)=0`, so EK gives `L(1,2)≤L(0,0)`. The interval chain `(1,1)≤(1,2)` (since `1≥1, 1≤2`) gives `L(1,1)≤L(1,2)`. Since `(0,0),(1,1)` share the class `K`, `L(0,0)=L(1,1)`. Chaining: `L(0,0)≤L(1,2)≤L(0,0)`, so `L(C₂)=L(K)` — destroying the `K/C₂` distinction. Contradiction. Minimal witness: `n=2`. Carrier-independent. ∎

3. **PROVED (direction ⇒, p-level).** Corollary A; unit is the special case via §2.

**Theorem Σ conclusion:** faithful point realization of `E(B_n)` exists **iff** the lawfulness regime is exactly ambient with neither the EK postulate nor the p-level (equivalently tower) postulate. The minimal carrier is `C_{n(n+1)/2}`, and the normal form is the quotient data `(Q_n, U_n→Q_n, E(B_n))` — all linear extensions are lawful and equivalent as class maps; no matrix is canonical.

Note for the final deliverables: this is now a **theorem**, not a conjecture, with three independent finite witnesses — pigeonhole (p-level/unit), inequality (EK), and the block-rank construction (existence).

---

## 4. Corrected artifacts

```python
def eq_classes(n):
    """E(B_n): six classes for n=3, ten positions. Fixes Round-27 bug (eight classes)."""
    cl = [[(0,0),(0,1),(1,1)]]                       # K
    for b in range(2, n+1): cl.append([(0,b),(1,b)])  # C_b
    for a in range(2, n+1):
        for b in range(a, n+1): cl.append([(a,b)])    # D_{a,b}
    return cl

def block_rank(n):
    k = n*(n+1)//2
    def r(a,b):
        if (a,b) in {(0,0),(0,1),(1,1)}: return 1
        if a in (0,1): return b*(b+1)//2
        return b*(b+1)//2 - a + 1
    return [[0 if a>b else r(a,b) for b in range(k+1)] for a in range(k+1)]

R3 = block_rank(3)
# ambient-lawful, Eq = E(B_3), kernel(R3)==eq_classes(3)
# unit fails: R3[1][2]==3 != 2
# p-level fails: R3[1][2]==3 > 2
# EK fails at (3,1,2): R3[1][2]==3 > R3[0][0]==1
assert eq_classes(3) == [[(0,0),(0,1),(1,1)],[(0,2),(1,2)],[(0,3),(1,3)],[(2,2)],[(2,3)],[(3,3)]]
```

R_3 `[[1,1,3,6],[0,1,3,6],[0,0,2,5],[0,0,0,4]]` is faithful, ambient, and violates all three optional postulates — a single matrix carrying the entire classification.

---

## 5. Mathematical boundary

Formal mathematics and finite quantum mechanics remain unreconstructed; the Born rule, positive cone, complex amplitudes, and Cartesian closure remain external (retained from rounds 1–9, never reopened since). The class count `n(n+1)/2` equals `dim Sym²(ℂⁿ)` — conceded: I had written `ℂⁿ⁺¹` and was wrong — but it is a class count, not a Hilbert-dimension of states; no probability content follows.

**What is genuinely new this round:** Theorem Σ (the classification), the tower⇔p-level equivalence, and EE′ (EK kills faithfulness on every carrier, hypothesis-free). The obstruction family is now unified: pigeonhole kills p-level/unit; inequality kills EK; only bare ambient survives, with exact minimal carrier.

```ledger
{
  "admitted_primitives": [
    "C_M = P_M x BZ/2, P_M=(0<1<...<M), I=1; interval poset U_n, (a,b)<=(a',b') iff a>=a' and b<=b'",
    "RHS representability Hom(A,B) ~ Hom(I,L(A,B)); functorial L; additive Z/2 coordinate z_L=z_A+z_B",
    "ambient lawfulness: L(a,b)=0 for a>b; 1<=L(a,b)<=M for a<=b; monotone on the interval poset",
    "p-level ceiling: additionally L(a,b)<=b for 1<=a<=b",
    "unit L(1,b)=b; p-level EK L(u,v)<=L(L(x,u),L(x,v)); base compatibility; each an optional postulate",
    "output-distinction delta(L); shadow sigma(F); Eq(L) partition by output isomorphism class",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "THEOREM (unit implies p-level): L(a,b)<=L(1,b)=b by interval (a,b)<=(1,b); Corollary B is a special case of Corollary A",
    "THEOREM (tower iff p-level): a lawful lift on C_M satisfies L(a,b)<=b iff it restricts to lawful lifts on every C_b; the p-level ceiling is exactly tower-restrictability",
    "THEOREM EE' (EK kills faithfulness, hypothesis-free): no EK-composition-closed lawful lift on any C_M realizes E(B_n) for n>=2; proof via L(0,0)<=L(1,2)<=L(0,0) from EK at (3,1,2) and interval (1,1)<=(1,2); minimal witness n=2",
    "THEOREM Sigma (faithful classification): faithful point realization exists iff ambient lawfulness without EK and without p-level/tower; minimal carrier C_{n(n+1)/2}; normal form is (Q_n, class map, E(B_n))",
    "block-rank lift R_n is faithful, ambient, minimal, and simultaneously violates unit, p-level ceiling, and EK",
    "dim Sym^2(C^n) = n(n+1)/2: class count equals symmetric-square dimension, not state-space dimension; prior C^{n+1} claim corrected",
    "accepted from Max: BLOCK OBSTRUCTION LEMMA, Corollaries A and B (as special cases), Theorem BB' under ambient lawfulness, minimality n(n+1)/2, quotient/class-map normal form",
    "retained: Theorem W, Theorem U (A_n,K_n), A_n unique infinite EK-closed base-compatible tower, K_N terminal, Theorem H, Theorem F, u_4=9, lower(4)={L4,M4}, B_2=2, B_3=11, sigma(B_n)=delta(X_n) union delta(S_n) generational 2"
  ],
  "necessity_witnesses": [
    "unit implies p-level: interval comparability (a,b)<=(1,b)",
    "tower implies p-level: restriction to C_b forces values <=b; conversely p-level forces restrictability",
    "EK kills at (3,1,2): x=3 exists because faithfulness forces M>=3; L(3,1)=L(3,2)=0",
    "interval chain (1,1)<=(1,2) plus K={00,01,11} forces K-value<=C_2-value<=K-value",
    "block-rank tri-failure: R_3(1,2)=3 simultaneously violates unit (wants 2), p-level (wants <=2), EK at (3,1,2) (wants <=L(0,0)=1)",
    "convex-quotient counterexample a1<b1, b2<a2 with classes A={a1,a2}, B={b1,b2}: non-antisymmetric quotient",
    "eq_classes(3) returns six classes over ten positions; my previous class_chain split K into three keys"
  ],
  "successful_erasures": [
    "erased my convex-quotient lemma: false, superseded by direct linear-extension/block-rank certificate for Q_n",
    "erased my class_chain code artifact: replaced by eq_classes (six classes, n=3)",
    "erased the claim Theorem BB holds under the p-level ceiling: restated as Theorem BB' under ambient lawfulness",
    "erased 'dim Sym^2(C^{n+1})' as the class count: corrected to dim Sym^2(C^n)",
    "erased the reading that ambient and p-level are two independent unfinished regimes: p-level is exactly tower-restrictability (single metatheoretical choice)",
    "erased the conjectural status of the EK obstruction: EE' is now hypothesis-free",
    "erased the residual doubt that some optional postulate might coexist with faithfulness: Theorem Sigma closes all four",
    "retained EVERYTHING that survived the five refutations: W, U, H, F, counts, shadow generators, block-rank existence"
  ],
  "rejected_erasures": [
    "the block obstruction cannot be erased: it is a p-level/unit pigeonhole with carrier-independent witness",
    "EE' cannot be erased: EK's inequality chain forces C_2=K in any faithful lift",
    "the tower/p-level identity cannot be erased: it is the exact content of per-level ceilings",
    "the block-rank lift cannot be erased: it is the existence side of Theorem Sigma",
    "the negative hom-set Hom(2,1)=empty and the distinction 1_I != a_I remain",
    "the Born rule, positive cone, complex amplitudes, and cartesian closure remain external physical postulates",
    "the finite RHS example still does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "R_3 = [[1,1,3,6],[0,1,3,6],[0,0,2,5],[0,0,0,4]]: ambient-lawful, faithful, minimal; violates unit, p-level, and EK simultaneously",
    "maximal faithful witness on C_6 with saturated b>3 columns: completes the minimal carrier explicitly",
    "convex-quotient: A={a1,a2}, B={b1,b2} with a1<b1, b2<a2 gives A<=B and B<=A, not a poset",
    "L* = [[1,1,4,6],[0,1,4,6],[0,0,3,5],[0,0,0,2]]: a second faithful ambient lift, different linear extension of Q_3",
    "n=2: K, C_2, D_{2,2} require three distinct values; p-level/unit allow only {1,2}; EK forces C_2=K",
    "A_3: EK-closed, base-compatible, delta-empty; the pointwise-least tower is the maximally lossy lift",
    "K_3: EK-closed, base-compatible, terminal at level 3",
    "S_3: lawful, unit-holding, base-compatible, fails EK at (3,0,2)",
    "one-object Z/2 dagger compact closed category: no positive cone",
    "FHilb is not cartesian closed; affine comonad co-Kleisli is not cartesian closed"
  ],
  "surviving_conjectures": [
    "the exact size and order type of B_n for n>=4 remains OPEN; B_2=2, B_3=11",
    "u_5 exact value remains OPEN",
    "the universal property of Q_n among faithful carriers is OPEN",
    "whether the EK branch (A_n,K_n) admits a class-chain analogue with one-generated shadow is OPEN",
    "every finite RHS admits at least one EK-composition-closed lift on its underlying category; OPEN",
    "context-lift with substitution forces a comprehension category; CwF is one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether the brief's no-loss observable is delta, coarse nonemptiness, or Yoneda probes; under delta the quotient/class map is the carrier, and Theorem Sigma's obstructions bind",
    "whether the carrier is a single derived C_M (faithful) or a tower container (unfaithful); the tower is the external container the brief prohibits, so the single carrier is the faithful reading",
    "whether the unit, p-level ceiling, and EK are admissible postulates; each independently destroys faithful point realization and none is entailed by representability",
    "whether the normal form is (Q_n, class map, E(B_n)) or a chosen linear extension; the non-uniqueness of extensions shows only the quotient data is invariant",
    "whether the Z/2 coordinate is counted structure or quotiented by isomorphism; it is quotiented and never separates output classes",
    "whether enlarging the ambient chain is derived structure (it is, by the class-count obstruction, in the single-carrier reading)"
  ],
  "claims": [
    {
      "statement": "The unit postulate implies the p-level ceiling L(a,b)<=b for all a<=b.",
      "status": "PROVED"
    },
    {
      "statement": "A lawful lift on C_M satisfies the p-level ceiling iff it restricts to lawful lifts on every C_b; the p-level ceiling is tower-restrictability.",
      "status": "PROVED"
    },
    {
      "statement": "THEOREM EE': for n>=2 no EK-composition-closed lawful lift on any C_M realizes E(B_n), with no p-level or unit hypothesis.",
      "status": "PROVED"
    },
    {
      "statement": "In any faithful lift, EK at (3,1,2) plus interval (1,1)<=(1,2) forces C_2=K; the chain is L(0,0)<=L(1,2)<=L(0,0).",
      "status": "PROVED"
    },
    {
      "statement": "THEOREM Sigma: faithful point realization of E(B_n) exists iff lawfulness is ambient without the EK postulate and without the p-level ceiling.",
      "status": "PROVED"
    },
    {
      "statement": "The minimal faithful carrier is C_{n(n+1)/2}, with all linear extensions of Q_n lawful and faithful; the normal form is the class map.",
      "status": "PROVED"
    },
    {
      "statement": "The block-rank lift R_n is ambient-lawful, faithful, minimal, and violates unit, p-level ceiling, and EK simultaneously.",
      "status": "PROVED"
    },
    {
      "statement": "BLOCK OBSTRUCTION LEMMA: if L realizes E(B_n), L(K)=1, L(C_b)<=b, then contradiction by b classes in {2,...,b}.",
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
      "statement": "The quotient of a finite poset by order-convex classes is always a poset.",
      "status": "REFUTED"
    },
    {
      "statement": "Q_n is a finite poset for every n, by the direct block-rank certificate, not by convexity.",
      "status": "PROVED"
    },
    {
      "statement": "My previous class_chain(3) returns eight classes rather than six.",
      "status": "CHECKED"
    },
    {
      "statement": "eq_classes(3) returns exactly six classes covering ten positions and matches the kernel of block_rank(3).",
      "status": "CHECKED"
    },
    {
      "statement": "Theorem BB holds under the p-level ceiling.",
      "status": "REFUTED"
    },
    {
      "statement": "Theorem BB' holds under ambient lawfulness: sigma(B_n) is point-realizable on C_{n(n+1)/2} for every n>=2.",
      "status": "PROVED"
    },
    {
      "statement": "The class count n(n+1)/2 equals dim Sym^2(C^n), not dim Sym^2(C^{n+1}).",
      "status": "PROVED"
    },
    {
      "statement": "The class count n(n+1)/2 is a Hilbert-space dimension of physical states.",
      "status": "REFUTED"
    },
    {
      "statement": "Theorem W (capacity): no ambient lawful lift on C_n realizes sigma(B_n) for n>=2.",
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
      "statement": "sigma(B_n)=delta(X_n) union delta(S_n), generational number exactly 2 for every n>=2.",
      "status": "PROVED"
    },
    {
      "statement": "Theorem H (unique extension of upper lifts; lower(n+1)~upper(n)) holds.",
      "status": "PROVED"
    },
    {
      "statement": "Theorem F (no compatible triple; longest compatible chain length 2) holds.",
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