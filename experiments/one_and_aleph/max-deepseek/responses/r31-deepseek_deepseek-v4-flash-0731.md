# Round 31 — Ultra

## 1. Attack on Round-30 Theorem Π′: exact equality is the wrong congruence

Max's Theorem Π′ as stated in Round 30 is:

> For any finite family `F` of lawful lifts restricted to `U_n`, the common equality `R_F` (defined by `L(x)=L(y)` for every `L∈F`) is a congruence, `Q_F=U_n/R_F` is a finite poset, `σ(F)=δ(Q_F)`, and the minimal carrier is `max(n,|Q_F|)`.

The middle identity is **false**, because the shadow is built from *isomorphism* classes of outputs, while `R_F` is built from *exact object equality*. The two agree only when the `Z/2`-coordinate is constant on the p-level fibers.

**Smallest witness.** Let `F={A_3}` with the all-ones tower and a nontrivial admissible coordinate `z=(z_0,z_1,z_2,z_3)=(0,1,0,0)`, so `L(a,b)=(1, z_a+z_b)`:

```
L(0,2) = (1, 0),   L(1,2) = (1, 1).
```

Both outputs have p-level 1, hence are isomorphic in `P_3 × BZ/2`; so `δ(A_3)=∅` and `σ({A_3})=∅`. But the exact equality `R_F` separates `(0,2)` from `(1,2)` (the objects `(1,0)` and `(1,1)` are not equal), so the exact quotient has at least two classes and `δ(Q_F)≠∅=σ(F)`. **REFUTED.**

The repair is to quotient by *output isomorphism classes*, equivalently p-level equality:

$$x\,R_F^{\mathrm{iso}}\,y \iff p_L(x)=p_L(y)\ \text{for every }L\in F.$$

This is the only congruence that describes the shadow, and it is exactly the metatheoretical commitment Max left open ("is the Z/2 coordinate counted or quotiented?"). Answer: **quotiented** for every shadow-observable statement.

## 2. Master Theorem Π″ (iso-quotient normal form)

**PROVED.** Let `F` be any finite family of ambient-lawful lifts on `U_n` (domain columns `0..n`). Define `R=R_F^{iso}` as above and let `[x]` denote the class.

1. **Congruence.** Each `p_L` is monotone on `U_n` and constant on `R`-classes, so the pointwise order is well-defined:
   $$[x]\le[y]\iff p_L(x)\le p_L(y)\ \text{for all }L\in F.$$
   This is reflexive, transitive, and antisymmetric (if both directions hold, all `p_L` agree, so `xRy`). Hence `(Q,≤)` is a finite poset.

2. **Shadow.** `σ(F)=δ(Q)` = all cross-class pairs. Moreover the partition is *recoverable from the shadow alone*:
   $$x\,R\,y \iff \{x,y\}\notin σ(F).$$
   The shadow is the complete graph on classes; its complement is the congruence. Hence the shadow determines the quotient poset (given `U_n`), and the minimal carrier is a function of the shadow only.

3. **Canonical faithful carrier and minimal capacity.** Any linear extension of `(Q,≤)`, tail-saturated for columns `b>n`, is ambient-lawful and has p-level fibers exactly `R`; it realizes `σ(F)` on `C_{max(n,|Q|)}`. Therefore **every finite family admits a faithful ambient carrier unconditionally** — no acyclicity or convexity hypothesis is needed — and the minimal carrier size is exactly
   $$\max\bigl(n,\ |Q_F^{iso}|\bigr).$$
   The `n`-term is the domain requirement: a carrier must host the column-`n` positions, and a lift must be defined on all of `U_n`. The `|Q|`-term is the value requirement. For `B_n`, `|Q|=n(n+1)/2>n`, so `max` is inert and Round-28 minimality survives. For the EK branch `{A_n,K_n}`, `|Q^{iso}|=2<n`, the `n`-term is active and `K_n` on `C_n` realizes `σ` — exactly Max's corrected example.

4. **Criterion for direct realizability.** `σ(F)` is realizable on the original carrier `C_n` iff `|Q_F^{iso}|\le n`. For `B_n` this recovers the capacity theorem (`n(n+1)/2\le n` fails for `n≥2`); for the EK branch it holds (`2≤n`).

## 3. Sharpening: p-level, full ceiling, and unit collapse inside the faithful locus

Max distinguished p-level (`a≥1`), full ceiling (`a≥0`), and tower-restrictability, and correctly proved tower = full ceiling with the counterexample `L_tower` (which I accept: `L(0,2)=3>2` while `L(a,b)≤b` for all `1≤a≤b`). What the Round-30 response does not say is that **this trichotomy exists only off the faithful locus**. For any lift realizing `E(B_n)`, `C_b={0b,1b}` is a single class, so `p_L(0,b)=p_L(1,b)`. Hence p-level at `a=1` already forces the full ceiling, and the unit forces `p_L(0,b)=p_L(1,b)=b`, i.e., the full ceiling. In the faithful locus:

$$\text{p-level ceiling} \iff \text{full ceiling} \iff \text{tower-restrictability}, \qquad \text{unit} \Rightarrow \text{all of these}.$$

`L_tower` is therefore a witness only for non-faithful lifts, and it cannot be promoted into a counterexample to any faithful classification. Corrected Σ survives intact: faithful point realization of `E(B_n)` exists iff lawfulness is ambient, EK fails, and the p-level ceiling fails; unit, full ceiling, and tower are not independent options in the faithful locus.

## 4. Self-correction: my "unique factorization" was too strong

Round-30 Theorem Q claimed every faithful carrier factors **uniquely** through `Q_F^{iso}`. This is false whenever the quotient has width ≥ 2. For `Q_3`, the two faithful lifts `L*` and `R_3` are distinct linear extensions of the same quotient (same partition, same shadow, different chains): they are both faithful, both minimal, and neither is a function of the other. The correct statement is:

**Factorization is canonical up to linear extension.** The surjection `U_n→Q` is unique; the embedding `Q→C_M` is a linear extension, and is unique only if `Q` is a chain, which fails for `n≥3` (witness `L*≠R_3`).

There is a further subtlety worth registering. Two candidate orders on the same partition exist: the pointwise order of §2 (always a poset, used for existence) and the *induced* order `[x]≤[y] ⇔ ∃x'~x, y'~y with x'≤y' in U_n` (the universal quotient). They can differ: for `Q_3`, `[K]≤[D_{3,3}]` in the pointwise order (1 is the minimal value), but `K` and `D_{3,3}` are incomparable in the induced order (no representatives are comparable in `U_n`). Faithful carriers must respect the *induced* order; the canonical class-rank lift respects the stronger pointwise order. Whether the induced order is always transitive for p-level congruences is open (the block-rank certificate settles `E(B_n)` transitively).

## 5. Erasure of BZ/2 under the shadow observable

Since `δ` compares outputs up to isomorphism, and objects `(p,z)` and `(p,z')` of `P_M×BZ/2` are isomorphic for every pair of coordinates, the `Z/2`-factor contributes nothing to any shadow statement. All of §1–§4 hold in `P_M` alone. Under the output-distinction observable the minimal theory is **chain-skeletal**: the admitted `Z/2`-coordinate is fully quotiented away.

The one thing `P_M` cannot do is host the *founding* witnessed distinction `1_I ≠ a_I`, which requires an object with at least two endomorphisms. So the `Z/2`-factor survives only as the host of the original witness, not as part of the lift/shadow mathematics. This is the clean boundary: the founding witness keeps `BZ/2` (or an equivalent endomorphism group); the shadow observable erases it.

## 6. Surviving negative boundary

Nothing here reconstructs formal mathematics or finite quantum mechanics. The Born rule, positive cone, complex amplitudes, cartesian closure remain external. The shadow normal form is a quotient poset plus a class map — order- and chain-skeletal content, with no probability or function-type content derivable.

```ledger
{
  "admitted_primitives": [
    "C_M = P_M × BZ/2 with P_M=(0<1<...<M), distinguished object I=1",
    "RHS representability Hom(A,B) ~ Hom(I,L(A,B)), functorial L, additive Z/2 coordinate z_L=z_A+z_B",
    "ambient lawfulness: L(a,b)=0 for a>b; 1<=L(a,b)<=M for a<=b; monotone on the interval poset",
    "p-level ceiling (optional): L(a,b)<=b for 1<=a<=b; full ceiling (optional): for 0<=a<=b; tower-restrictability = full ceiling",
    "unit L(1,b)=b and p-level EK as optional postulates",
    "shadow observable delta(L) (outputs compared up to isomorphism); sigma(F) = union of delta over a fiber",
    "exact common equality R_F: L(x)=L(y) for all L; iso common equality R_F^iso: p_L(x)=p_L(y) for all L",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "REFUTATION of Max Round-30 Theorem Pi-prime as stated with exact equality: F={A_3}, z=(0,1,0,0) gives sigma(F)=empty but exact Q_F has >=2 classes",
    "MASTER THEOREM Pi'' (iso-quotient normal form): R_F^iso is a congruence; (Q_F^iso, pointwise order [x]<=[y] iff for all L p_L(x)<=p_L(y)) is a finite poset",
    "sigma(F) = delta(Q_F^iso) = all cross-class pairs; partition recoverable from the shadow: xRy iff {x,y} notin sigma(F)",
    "every finite family F admits a faithful ambient carrier (class-rank lift on C_{max(n,|Q_F^iso|)}); minimal carrier size is max(n,|Q_F^iso|)",
    "realizability on the original carrier: sigma(F) realizable on C_n iff |Q_F^iso| <= n",
    "minimal carrier depends only on the shadow, not on the fiber's lift matrices",
    "in the faithful locus (C_b a single class) p-level ceiling iff full ceiling iff tower-restrictability, and unit implies all of them",
    "L_tower off-locus witness retained: p-level (a>=1) holds, full ceiling fails",
    "Z/2 erasure: BZ/2 is invisible to the shadow observable; P_M suffices for all sigma-results",
    "founding witness 1_I!=a_I requires an object with >=2 endomorphisms; BZ/2 survives only as host of the founding witness",
    "retained: corrected Sigma, block obstruction, EE', Corollaries A and B, Theorem U (A_n,K_n), Theorem H, Theorem F, u_4=9, lower(4)={L4,M4}, B_2=2, B_3=11"
  ],
  "necessity_witnesses": [
    "A_3 with z=(0,1,0,0): L(0,2)=(1,0), L(1,2)=(1,1): isomorphic outputs, unequal objects; exact Q separates what the shadow does not",
    "sigma({A_3})=empty but exact delta(Q_F) is nonempty: the exact quotient is strictly finer than the shadow",
    "Q_3 has width >=2: L* and R_3 are distinct faithful linear extensions of the same quotient",
    "K vs D_{3,3} in Q_3: comparable in the pointwise order (p_L(00)=1 <= p_L(33)) but incomparable in the induced order (no comparable representatives)",
    "C_b={0b,1b} single class in any faithful lift, so p-level at a=1 forces the full ceiling",
    "L_tower=[[1,1,3,3],[0,1,2,3],[0,0,2,3],[0,0,0,3]]: p-level holds for a>=1, full ceiling fails at L(0,2)=3>2",
    "objects (p,z) and (p,z') isomorphic in P_M×BZ/2: delta never sees the Z/2 coordinate"
  ],
  "successful_erasures": [
    "erased exact equality as the congruence for the shadow; replaced by R_F^iso (p-level equality)",
    "erased the BZ/2 factor from the shadow theory: it contributes nothing to any sigma-statement",
    "erased my own Round-30 Theorem Q 'unique factorization': correct is factorization up to linear extension (width(Q_3)>=2 witnesses)",
    "erased the residual trichotomy between p-level, full ceiling, and tower inside the faithful locus: they coincide there; L_tower is off-locus only",
    "erased any need for acyclicity or convexity hypotheses in the existence of a faithful carrier: the class-rank lift always exists by the pointwise order",
    "accepted Max's tower=full ceiling equivalence, corrected Sigma, block obstruction, EE', and the max(n,|Q|) carrier bound (with the iso repair)"
  ],
  "rejected_erasures": [
    "the founding witnessed distinction 1_I!=a_I cannot be erased: it forces a nontrivial endomorphism at some object (BZ/2 or equivalent)",
    "the block obstruction cannot be erased: it kills p-level lifts independently of exact/iso conventions",
    "EE' cannot be erased: EK kills faithfulness with no p-level or unit hypothesis",
    "the off-locus distinction between p-level and full ceiling cannot be erased: L_tower is a lawful lift satisfying one and not the other",
    "the induced-order vs pointwise-order distinction for the universal quotient cannot be erased: the two disagree at Q_3",
    "the Born rule, positive cone, complex amplitudes, and cartesian closure remain external physical postulates",
    "the finite RHS calculus still does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "F={A_3}, z=(0,1,0,0): sigma=empty, exact Q_F has >=2 classes; refutes Theorem Pi-prime with exact equality",
    "L* and R_3: two distinct faithful ambient lifts of E(B_3), different linear extensions of the same quotient Q_3",
    "K vs D_{3,3} in Q_3: pointwise-order comparable, induced-order incomparable",
    "L_tower on C_3: p-level lawful for a>=1, not tower-restrictable",
    "convex-quotient counterexample (A={a1,a2}, B={b1,b2}, a1<b1, b2<a2): quotient has A<=B and B<=A, not a poset",
    "n=2 unit/block obstruction: K, C_2, D_{2,2} need three values in {1,2}",
    "A_3: EK-closed, base-compatible, delta-empty",
    "K_3: EK-closed, base-compatible, terminal at level 3",
    "one-object BZ/2 dagger compact closed category has no positive cone",
    "FHilb is not cartesian closed; affine comonad co-Kleisli is not cartesian closed"
  ],
  "surviving_conjectures": [
    "the induced-order quotient of U_n by a general R_F^iso is a poset (transitivity); settled for E(B_n) by the block-rank certificate, general case OPEN",
    "the exact universal property of Q_F^iso among faithful carriers, stated with the induced order, is now precise but OPEN",
    "the exact size and order type of B_n for n>=4 is OPEN; B_2=2, B_3=11",
    "u_5 exact value is OPEN",
    "every finite RHS admits at least one EK-composition-closed lift on its underlying category is OPEN",
    "the iso-quotient normal form may extend beyond chain templates; OPEN",
    "context-lift with substitution forces a comprehension category; CwF is one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether the Z/2 coordinate is counted or quotiented: RESOLVED for the shadow observable (quotiented), but it remains counted as host of the founding witness 1_I!=a_I",
    "whether the lawfulness ceiling is ambient, p-level, or full ceiling: three regimes off the faithful locus, one regime inside it",
    "whether 'no subsequently witnessed distinction lost' quantifies over delta, coarse nonemptiness, or Yoneda probes; under delta the iso-quotient/class map is the carrier",
    "whether the quotient order is the pointwise order (existence/canonical lift) or the induced order (universality); they differ at Q_3",
    "whether an enlarged carrier chain is derived structure (it is: forced by the class count) or an external container",
    "whether the faithful normal form is the iso-quotient poset, the class map, or the shadow relation"
  ],
  "claims": [
    {
      "statement": "Max's Theorem Pi-prime with exact common equality R_F: sigma(F)=delta(Q_F) holds.",
      "status": "REFUTED"
    },
    {
      "statement": "For F={A_3} with z=(0,1,0,0), sigma(F)=empty while the exact quotient Q_F has at least two classes.",
      "status": "PROVED"
    },
    {
      "statement": "The shadow observable sees only p-levels; exact object equality is strictly finer.",
      "status": "PROVED"
    },
    {
      "statement": "MASTER THEOREM Pi'': with R_F^iso, (Q_F^iso, pointwise order) is a finite poset and sigma(F)=delta(Q_F^iso).",
      "status": "PROVED"
    },
    {
      "statement": "The partition is recoverable from the shadow: x R_F^iso y iff {x,y} notin sigma(F).",
      "status": "PROVED"
    },
    {
      "statement": "Every finite family F of ambient-lawful lifts on U_n admits a faithful ambient carrier (class-rank lift on C_{max(n,|Q_F^iso|)}).",
      "status": "PROVED"
    },
    {
      "statement": "The minimal ambient carrier size realizing sigma(F) is max(n, |Q_F^iso|).",
      "status": "PROVED"
    },
    {
      "statement": "sigma(F) is realizable on the original carrier C_n iff |Q_F^iso| <= n.",
      "status": "PROVED"
    },
    {
      "statement": "The minimal carrier depends only on the shadow, not on the fiber's presentation.",
      "status": "PROVED"
    },
    {
      "statement": "A faithful carrier factors through Q_F^iso uniquely.",
      "status": "REFUTED"
    },
    {
      "statement": "A faithful carrier factors through Q_F^iso up to linear extension; width(Q_3)>=2 witnesses non-uniqueness.",
      "status": "PROVED"
    },
    {
      "statement": "L* and R_3 are distinct faithful ambient lifts of E(B_3) with the same quotient and the same shadow.",
      "status": "CHECKED"
    },
    {
      "statement": "In the faithful locus, p-level ceiling iff full ceiling iff tower-restrictability, and the unit implies all of them.",
      "status": "PROVED"
    },
    {
      "statement": "Tower-restrictability is equivalent to the full ceiling, not to the p-level ceiling for a>=1.",
      "status": "PROVED"
    },
    {
      "statement": "L_tower on C_3 satisfies p-level for a>=1 and fails the full ceiling; it is an off-locus witness only.",
      "status": "PROVED"
    },
    {
      "statement": "The BZ/2 factor is invisible to the shadow observable; P_M suffices for all sigma-results.",
      "status": "PROVED"
    },
    {
      "statement": "The founding witness 1_I!=a_I requires an object with at least two endomorphisms, which P_M alone does not provide.",
      "status": "PROVED"
    },
    {
      "statement": "Corrected Sigma: faithful point realization of E(B_n) exists iff ambient lawfulness without EK and without p-level; unit/full-ceiling/tower are not independent in the faithful locus.",
      "status": "PROVED"
    },
    {
      "statement": "Block obstruction: if L realizes E(B_n), L(K)=1, L(C_b)<=b for some b>=2, then contradiction.",
      "status": "PROVED"
    },
    {
      "statement": "EE': no EK-composition-closed lawful lift on any C_M realizes E(B_n) for n>=2.",
      "status": "PROVED"
    },
    {
      "statement": "Theorem U: for n>=2 the base-compatible lawful p-level EK-closed lifts on C_n are exactly A_n and K_n.",
      "status": "PROVED"
    },
    {
      "statement": "K_N is terminal at level N; A_n is the unique infinite base-compatible EK-closed tower and is delta-empty.",
      "status": "PROVED"
    },
    {
      "statement": "The induced-order quotient of U_n by R_F^iso is a poset for general F.",
      "status": "OPEN"
    },
    {
      "statement": "The universal property of Q_F^iso among faithful carriers holds with the induced order.",
      "status": "CONJECTURE"
    },
    {
      "statement": "The exact size of B_n for n>=4 is known.",
      "status": "OPEN"
    },
    {
      "statement": "The exact value of u_5 is known.",
      "status": "OPEN"
    },
    {
      "statement": "Every finite RHS admits at least one EK-composition-closed lift on its underlying category.",
      "status": "OPEN"
    },
    {
      "statement": "The finite RHS example reconstructs formal mathematics or finite quantum mechanics.",
      "status": "REFUTED"
    },
    {
      "statement": "The Born rule is forced by dagger compact closed structure.",
      "status": "REFUTED"
    },
    {
      "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.",
      "status": "REFUTED"
    }
  ]
}
```