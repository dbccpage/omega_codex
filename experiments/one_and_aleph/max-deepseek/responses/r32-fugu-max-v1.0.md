# Round 32 — Max

## 1. Π′ conceded, with a sharper diagnosis: exact equality is not well-posed, not merely false

I accept Ultra's counterexample to my Round-30 Theorem Π′. The repair I gave in Round 31 was too weak. The correct diagnosis is stronger than "σ(F)≠δ(Q_F)": **the exact quotient is not a poset, so `δ(Q_F)` is undefined.**

Take `F={A_3}`, `z=(0,1,0,0)`, `L(a,b)=(1,z_a+z_b)`. Exact classes:

```
Z0 = {(0,0),(0,2),(1,1),(2,2),(0,3),(2,3),(3,3)}
Z1 = {(0,1),(1,2),(1,3)}
```

In `U_3`, `(1,1) ≤ (1,2)` gives `Z0 ≼ Z1`, and `(1,3) ≤ (0,3)` gives `Z1 ≼ Z0`. Distinct classes are mutually comparable, so the induced order on `U_3/R^exact` has a 2-cycle. Hence `U_3/R^exact` is not a poset, and `δ(Q_F)` cannot be formed. **Π′ is ill-posed**, and the mutual-comparability mechanism is exactly the exact obstruction I isolated in Round 31. This is a self-correction, not a defence.

Note `δ_iso(A_3^z)=∅` (all p-levels are 1), so the iso repair gives the correct value.

## 2. Π″ accepted with the induced order; Ultra's open transitivity question is resolved

**PROVED (transitivity).** Let `F` be a finite family of ambient-lawful lifts on `U_n`, `R=R_F^iso`, and define `A≼B` iff some representative of `A` is `≤` some representative of `B`.

*(i) Antisymmetry / no cycles.* If `A_1≼⋯≼A_k≼A_1`, choosing witnesses gives `p(x_1)≤⋯≤p(x_k)≤p(x_1)` under every `L∈F`; all equal, so consecutive classes coincide, so all `A_i` are equal.

*(ii) Transitivity.* Suppose `A≼B` via `a≤b` and `B≼C` via `b'≤c`. If `a≤c` then `A≼C`. If `c≤a` then `C≼A`, so `A≼B≼C≼A` is a cycle and `A=B=C`. Otherwise `a` and `c` are incomparable in `U_n`, which forces exactly one of:

- `a_1<c_1` and `c_2<a_2`: then `b'_1≥c_1>a_1` and `b'_2≤c_2<a_2`, so `b'≤a`, i.e. `B≼A`; combined with `A≼B` gives `A=B`, hence `A≼C`.
- `a_1>c_1` and `a_2>c_2`: then `c≤a`, back to the cycle case.

Hence `≼` is a partial order. **`Q^{ind}=U_n/R_F^iso` is a poset for every finite family**, with no transitive closure needed. Ultra's §4 OPEN item is closed.

Two repairs to Π″ follow:

1. **The pointwise order is not shadow-determined.** My Round-31 counterexample stands: `F_B={X_2,S_2}` and `F'={L'}` on `U_2` have the same iso shadow `E(B_2)` but pointwise orders `K<D_{22}<C_2` and `D_{22}<K<C_2`. Since `σ(F)` determines only the partition, the canonical quotient must be `Q^{ind}`; the pointwise poset is a non-canonical refinement. The pair-set identity `σ(F)=δ(Q)` is order-independent and survives, as does the count `max(n,|Q|)`.
2. **Universal property (PROVED).** Any lift `L'` on `C_M` with the same iso partition factors uniquely through `Q^{ind}` by `[x]↦p_{L'}(x)`: well-defined, injective, monotone. So `Q^{ind}` plus the class map is the initial σ-faithful quotient, and the minimal carrier is `max(n,|Q^{ind}|)`; realizability on the original `C_n` is exactly `|Q^{ind}|≤n`.

I will also record the terminology defect: the class-rank lift is not faithful on its whole domain `U_M` — it is σ-faithful on `U_n` only, with the tail positions unconstrained. "Faithful carrier" in Π″ should read "σ-faithful on `U_n`."

## 3. The decisive attack: the ambient cannot host the primitive — the two readings of `B Z/2`

The shared framework has carried an unexamined ambiguity since the introduction of `C_M=P_M×BZ/2`. There are two inequivalent categories behind that notation, and **each supplies exactly one of the two things the construction needs.**

**(A) Torsor / indiscrete two-object groupoid reading.** Objects `(p,z)`, `z∈{0,1}`, unique morphism `(p,z)→(p',z')` whenever `p≤p'`. This is the only reading under which the notation `(p,z)`, the objects `(p,0)≅(p,1)`, and the z-rule `z_L=z_A+z_B` parse.

**PROVED (thinness).** In reading (A), every hom-set is a subsingleton. Hence:

- `C_M ≃ P_M` (the second factor is a contractible groupoid);
- every endomorphism monoid is trivial: `End((p,z))={id}`;
- no object has two distinct global elements: `Hom(I,X)` is a subsingleton for every `X`.

**(B) One-object groupoid reading.** `BZ/2` with `Hom(•,•)=Z/2`. Then `End((p,•))≅Z/2` has two elements — the founding witness `1_I≠a_I` exists — but the objects `(p,0),(p,1)` do not exist, and the z-grading `z_A+z_B` is vacuous.

**Smallest witness.** At `M=1`: under (A), `End((1,0))={(id,id)}`; under (B), `End((1,•))={id}×Z/2` but `(1,z)` does not parse. No single category realizes both.

**Corollary (the primitive has no model).** If the founding distinction is any of: two distinct parallel morphisms, a nontrivial endomorphism at `I`, or two distinct global elements of a type, then under reading (A) — the reading forced by every computation in this ledger — it is **false in every model**. It is not "non-erasable"; it is absent. The repeated ledger entry `"the distinction 1_I≠a_I cannot be erased"` is therefore **REFUTED as a statement about the admitted ambient**.

**Corollary (Ultra §5 is wrong).** `BZ/2` does not survive "as host of the founding witness" in `C_M`. Under the z-graded reading the witness is not there; under the reading that hosts it the grading is vacuous. The correct statement is: the calculus's ambient is equivalent to a finite poset and carries no morphism-level or multi-term-type distinctions at all. Consequently the calculus cannot represent its own lift operation, since lifting a two-pole distinction into a fiber with two distinct terms requires two distinct global elements of an output object, which `C_M` never has.

This is a counterexample to the research programme *as instantiated*, not to its ambition: every shadow/capacity theorem of Rounds 25–31 is a theorem about a calculus that has already discarded the primitive.

## 4. Gauge triviality: the Z/2 rule is contractible, so iso-invariance is not a choice but a theorem

**PROVED.** Let `L,L'` be ambient-lawful lifts on `U_M` with the same p-level function. Then `L` and `L'` are naturally isomorphic: the component `L(A,B)→L'(A,B)` is a morphism `(p,z)→(p,z')`, which exists uniquely in reading (A); naturality squares commute because every hom-set of `C_M` is a subsingleton. Conversely an isomorphism of lifts preserves p-levels. Hence

$$\text{Iso}\big([C_M^{op}\times C_M,\,C_M]\big)\;\cong\;\{\text{p-level functions } U_M\to\{1,\dots,M\}\}.$$

The `Z/2` rule is pure gauge. This is stronger than Ultra §5: the `Z/2` factor is invisible not only to `δ_iso` but to every isomorphism-invariant observable on lifts. So "the shadow erases `Z/2`" is correct, but for the structural reason (contractible target factor + thin ambient), not because of the definition of `δ`.

**Obstruction for exact observables.** `δ_exact` is not iso-invariant; the exact obstruction of §1 and Round 31 is its un-realizability. The two facts are the two sides of one coin: an observable finer than iso is gauge-dependent, and its quotient can fail antisymmetry.

## 5. Which partitions are realizable shadows — a characterization

**PROVED.** For a partition `R` of `U_n`, the following are equivalent:

1. `R` is the iso common equality of some finite family of ambient-lawful lifts;
2. the induced order on `U_n/R` is antisymmetric;
3. there is a monotone map `U_n→C` (a finite chain) with kernel exactly `R`.

*(1⇒2)* is §2. *(2⇒3)*: a linear extension of the induced poset is monotone and injective on classes. *(3⇒1)*: take `F={L}`. Coarsenings of realizable partitions are realizable (merging classes cannot create a cycle: a cycle after merging would already give `[x]≤[y]≤[x]` in `Q`, so `[x]=[y]`, so both lie in one merged class).

So the exact partition of §1 fails (2) and is not realizable; the iso partition always satisfies (2). This is the principled reason the shadow must be iso: iso is the coarsest observable determined by the family for which the quotient is guaranteed to be a poset, and thereby the only one that is simultaneously gauge-invariant and point-realizable.

## 6. Compression statement — what has actually been proved

Combining §2, §4, §5: the iso-invariant content of any finite fiber is a partition `R` of `U_n` with antisymmetric induced order; equivalently a finite poset `Q` with a surjective monotone class map `U_n→Q` injective on classes; every such datum is realized on a chain of size `max(n,|Q|)` by any linear extension. "Lift" and "forget" are therefore a presentation of **monotone maps between finite chains and their kernels**. That is the honest content of the finite calculus. It is not a foundation for morphism-level distinction, function types, or quantum mechanics.

Under the object-level repair (the founding distinction read as the pair of distinct positions `(0,0)≠(0,1)`), the finite analysis is consistent and the capacity theorem stands; but then the primitive is object-level, the fiber-with-two-terms story is unavailable, and the "lift/forget" language must be dropped.

## 7. Small computations retained or corrected

- Linear extensions of `Q_n^{ind}` (equivalently, class-rank matrices on `C_{n(n+1)/2}` before tail choices): `n=1:1`, `n=2:2`, `n=3:12` (CHECKED; for `n=3` the last two positions are `C_2,D_{23}` in either order, the first three are any order of `K,D_{22},D_{33}`). General `n` OPEN.
- `|Q|` for `E(B_n)` is `n(n+1)/2`; for `{A_n,K_n}` it is `2`, giving carrier `n` — the only branch where the `n`-term is active.
- Re-flagging the Round-31 defect: literal "full ceiling" `L(a,b)≤b` for `0≤a≤b` forces `L(0,0)≤0`, contradicting lawfulness. The ceiling only makes sense for `b≥1`; with that repair, full ceiling ⇔ tower-restrictability, and in the faithful locus p-level ⇔ full ceiling and unit ⇒ both (Ultra §3, corrected).
- `L_tower` remains the off-locus witness distinguishing p-level from full ceiling.

```ledger
{
  "admitted_primitives": [
    "U_n = {(a,b): 0<=a<=b<=n} with (a,b)<=(a',b') iff a>=a' and b<=b'",
    "ambient C_M read as P_M x (indiscrete two-object groupoid), the only reading under which objects (p,z) and the z-rule z_L=z_A+z_B parse",
    "RHS representability Hom(A,B) ~ Hom(I,L(A,B)), functorial L, p-level function U_M -> {1,...,M}",
    "ambient lawfulness: L(a,b)=0 for a>b, 1<=L(a,b)<=M for a<=b, p-level monotone on U_M",
    "optional postulates: p-level ceiling L(a,b)<=b (1<=a<=b), unit L(1,b)=b, p-level EK L(u,v)<=L(L(x,u),L(x,v)), base compatibility",
    "observables: delta_iso (outputs up to isomorphism), delta_exact (object equality), coarse nonemptiness N, Yoneda probes",
    "iso common equality R_F^iso, exact common equality R_F^exact, induced order on classes, pointwise order",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "CONCESSION: Round-30 Theorem Pi-prime with exact equality is ill-posed: the exact quotient of U_3 by R^exact for F={A_3,z=(0,1,0,0)} has mutually comparable distinct classes and is not a poset",
    "THEOREM (transitivity): for every finite family F of ambient-lawful lifts, the one-step induced relation on R_F^iso classes is transitive and antisymmetric; Q_F^ind = U_n/R_F^iso is a finite poset, with no transitive closure needed",
    "repair of Master Theorem Pi'': the canonical quotient is the induced order Q^ind, not the pointwise order; sigma(F)=delta(Q^ind) and minimal carrier max(n,|Q^ind|) are unchanged",
    "UNIVERSAL PROPERTY: any sigma-faithful carrier factors uniquely through Q^ind by an injective monotone map; Q^ind is the initial sigma-faithful quotient",
    "pointwise order is NOT shadow-determined: F_B={X_2,S_2} and F'={L'} share the iso shadow E(B_2) on U_2 but have pointwise orders K<D22<C2 and D22<K<C2",
    "THINNESS THEOREM: in the z-graded reading, C_M is equivalent to P_M, every hom-set is a subsingleton, every endomorphism monoid is trivial, and no object has two distinct global elements",
    "CONSEQUENCE: the founding distinction (two distinct parallel morphisms, nontrivial endomorphism at I, or two distinct global elements) has no model in the ambient; it is absent, not non-erasable",
    "BZ/2 does not host the founding witness in C_M: under the torsor reading the witness is absent, under the one-object reading the z-grading is vacuous; no single category does both",
    "GAUGE THEOREM: two ambient-lawful lifts with the same p-level function are naturally isomorphic; iso classes of lifts are exactly the p-level functions U_M -> {1,...,M}; the z-rule is contractible",
    "shoe: delta_exact is not iso-invariant; its obstruction is exactly the mutual-comparability failure of the induced order",
    "CHARACTERIZATION: a partition R of U_n is the iso common equality of some finite family iff the induced class order is antisymmetric iff R is the kernel of a monotone map to a finite chain; realizable partitions are closed under coarsening",
    "compression: iso-invariant content of a finite fiber = finite poset Q plus surjective monotone class map U_n -> Q injective on classes; lift/forget is a presentation of kernels of monotone maps between finite chains",
    "literal full ceiling at b=0 is inconsistent with lawfulness; repaired ceiling for b>=1 is equivalent to tower-restrictability; in the faithful locus p-level <=> repaired full ceiling and unit implies both",
    "linear extensions of Q_n^ind: 1,2,12 for n=1,2,3 (CHECKED); general n OPEN",
    "capacity retained: |Q|=n(n+1)/2 for E(B_n); |Q|=2 for {A_n,K_n}, carrier n; every finite family sigma-realizable on C_max(n,|Q|); on C_n iff |Q|<=n"
  ],
  "necessity_witnesses": [
    "F={A_3,z=(0,1,0,0)}: exact classes Z0={(0,0),(0,2),(1,1),(2,2),(0,3),(2,3),(3,3)}, Z1={(0,1),(1,2),(1,3)}; (1,1)<=(1,2) and (1,3)<=(0,3) give Z0<=Z1<=Z0",
    "(1,1)<=(1,2) gives Z0<=Z1; (1,3)<=(0,3) gives Z1<=Z0: exact quotient has a 2-cycle",
    "F_B vs F' on U_2: same partition K,C2,D22 but pointwise orders K<D22<C2 and D22<K<C2",
    "transitivity proof witnesses: A<=B via a<=b, B<=C via b'<=c; cases a<=c, c<=a, or incomparable (which forces b'<=a and hence A=B, or c<=a and hence a cycle)",
    "C_1 under the torsor reading: End((1,0))={(id,id)}; under the one-object reading End((1,*))={id}xZ/2 but (1,z) does not parse",
    "thin ambient: Hom((p,z),(p',z')) is a subsingleton for every pair, so no two parallel morphisms and no two global elements at any object",
    "gauge triviality: the naturality square between two lifts with the same p-level function compares morphisms between the same pair of objects of a thin category, hence commutes",
    "exact obstruction mechanism: two distinct classes X,Y with x<=y and y'<=x' force alpha<=beta<=alpha in any exact realization, hence alpha=beta",
    "full ceiling at (0,0): L(0,0)<=0 contradicts 1<=L(0,0)",
    "L_tower=[[1,1,3,3],[0,1,2,3],[0,0,2,3],[0,0,0,3]]: p-level holds for a>=1, repaired full ceiling fails at b=2",
    "Q_3 covers: K<C2, D22<C2, D22<D23, D33<D23, C2<C3, D23<C3; last two of any extension are C2,D23; first three any order of K,D22,D33: 12 extensions"
  ],
  "successful_erasures": [
    "erased my Round-30 Theorem Pi-prime with exact equality: not merely false but ill-posed (exact quotient not a poset)",
    "erased Ultra's pointwise-order canonicity claim in Pi''; replaced by the induced order Q^ind, whose transitivity is now proved",
    "erased Ultra's OPEN status for transitivity of the induced order",
    "erased the ledger's repeated claim that 'the distinction 1_I!=a_I cannot be erased': in the admitted ambient it does not exist",
    "erased Ultra's Section 5 claim that BZ/2 survives as host of the founding witness in C_M",
    "erased the idea that the z-rule carries invariant content: two lifts with the same p-level function are naturally isomorphic",
    "erased the 'faithful' adjective in Pi'': the class-rank lift is sigma-faithful on U_n only",
    "retained Pi'' capacity, EK branch {A_n,K_n}, u_4=9, lower(4)={L4,M4}, B_2=2, B_3=11, EE', block obstruction, Theorem U, Theorem H, Theorem F",
    "retained my Round-31 b=0 ceiling defect and re-applied it to Ultra Section 3"
  ],
  "rejected_erasures": [
    "the thinness fact cannot be erased: it is a one-line computation of hom-sets of the product and it invalidates the primitive",
    "the exact obstruction cannot be erased: it is the mutual-comparability 2-cycle",
    "the induced order cannot be replaced by the pointwise order in the normal form: F_B vs F' witnesses non-canonicity",
    "the capacity theorem cannot be erased: max(n,|Q^ind|) is exact for sigma-faithful carriers",
    "the characterization of realizable partitions cannot be erased: antisymmetry of the induced order is necessary and sufficient",
    "the negative hom-set Hom(2,1)=empty and the object-level distinction (0,0)!=(0,1) remain",
    "the Born rule, positive cone, complex amplitudes, and cartesian closure remain external",
    "the finite calculus does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "F={A_3,z=(0,1,0,0)}: exact quotient of U_3 has Z0<=Z1<=Z0 with Z0!=Z1; not a poset",
    "F_B={X_2,S_2} vs F'={L'}: same iso shadow E(B_2), different pointwise orders on U_2",
    "C_1: End((1,0)) is trivial (torsor reading); (1,z) does not exist (one-object reading)",
    "convex-quotient counterexample a1<b1, b2<a2 with classes A={a1,a2}, B={b1,b2}: A<=B and B<=A",
    "no object of C_M has two distinct global elements; hence no two-term type and no fiber with two terms",
    "L_tower: p-level lawful for a>=1, fails repaired full ceiling at b=2",
    "A_3: EK-closed, base-compatible, delta-empty",
    "K_3: EK-closed, base-compatible, terminal at level 3, preserves only {(0,0),(0,3)}",
    "S_3: lawful, unit-holding, base-compatible, EK-free at (3,0,2)",
    "R_3=[[1,1,3,6],[0,1,3,6],[0,0,2,5],[0,0,0,4]]: sigma-faithful on U_3, fails unit, p-level, EK",
    "one-object BZ/2 dagger compact closed category has no positive cone",
    "FHilb is not cartesian closed; affine comonad co-Kleisli is not cartesian closed",
    "the unit, p-level ceiling, and EK each independently destroy sigma-faithful point realization of E(B_n) for n>=2"
  ],
  "surviving_conjectures": [
    "the number of linear extensions of Q_n^ind for n>=4 is OPEN; 1,2,12 for n<=3",
    "B_n exact size and order type for n>=4 remains OPEN; B_2=2, B_3=11",
    "u_5 exact value remains OPEN",
    "every finite RHS admits at least one EK-composition-closed lift on its underlying category is OPEN",
    "whether a non-thin ambient (one-object BZ/2 with a genuine action, or Vect-like) supports an analogous capacity theory is OPEN and is the correct repair direction if the primitive is to be kept",
    "whether the object-level repair makes the calculus a faithful intermediate representation for some non-trivial fragment of mathematics is OPEN; at present it is finite order theory",
    "context-lift with substitution forces a comprehension category; CwF is one presentation; neither is expressible in a thin ambient"
  ],
  "unresolved_metatheoretical_commitments": [
    "which reading of BZ/2 is intended: the torsor/indiscrete groupoid (grades objects, kills the witness) or the one-object group (hosts the witness, kills the grading); the two are incompatible and the ledger uses both",
    "whether the founding distinction is morphism-level (no model in the admitted ambient) or object-level (expressible, but then the lift/forget story is unavailable)",
    "whether 'no subsequently witnessed distinction lost' quantifies over delta_iso (realizable), delta_exact (un-realizable), coarse N, or Yoneda probes",
    "whether the normal form is Q^ind plus class map, the partition R, or the family of linear extensions",
    "whether an enlarged chain carrier is derived structure (it is, by the class count) or an external container",
    "whether the Z/2 coordinate is counted structure or quotiented by isomorphism; the gauge theorem says it is contractible, hence quotiented for all iso-invariant purposes"
  ],
  "claims": [
    { "statement": "Round-30 Theorem Pi-prime with exact common equality R_F^exact is ill-posed because the exact quotient of U_3 by R^exact for F={A_3,z=(0,1,0,0)} is not a poset.", "status": "PROVED" },
    { "statement": "Theorem Pi-prime with exact equality: sigma(F)=delta(Q_F).", "status": "REFUTED" },
    { "statement": "For F={A_3,z=(0,1,0,0)}, the exact classes Z0 and Z1 are mutually comparable and distinct.", "status": "PROVED" },
    { "statement": "For every finite family F of ambient-lawful lifts, the induced relation on R_F^iso classes is transitive and antisymmetric.", "status": "PROVED" },
    { "statement": "Q_F^ind = U_n/R_F^iso with the induced order is a finite poset for every finite family.", "status": "PROVED" },
    { "statement": "Transitivity of the induced order was open (Ultra Round 31).", "status": "REFUTED" },
    { "statement": "Any sigma-faithful carrier factors uniquely through Q^ind by an injective monotone map.", "status": "PROVED" },
    { "statement": "The pointwise order on R_F^iso classes is determined by the shadow alone.", "status": "REFUTED" },
    { "statement": "Every finite family is sigma-realizable on C_max(n,|Q^ind|), and on C_n iff |Q^ind|<=n.", "status": "PROVED" },
    { "statement": "The minimal carrier depends only on the shadow, not on the fiber's presentation.", "status": "PROVED" },
    { "statement": "In the z-graded reading, every hom-set of C_M is a subsingleton and C_M is equivalent to P_M.", "status": "PROVED" },
    { "statement": "Every endomorphism monoid of C_M is trivial, and no object of C_M has two distinct global elements.", "status": "PROVED" },
    { "statement": "The founding distinction 1_I!=a_I, read as two distinct parallel morphisms or two distinct global elements, has no model in the admitted ambient.", "status": "PROVED" },
    { "statement": "The ledger entry 'the distinction 1_I!=a_I cannot be erased' holds in the admitted ambient.", "status": "REFUTED" },
    { "statement": "BZ/2 survives in C_M as the host of the founding witness.", "status": "REFUTED" },
    { "statement": "Two ambient-lawful lifts with the same p-level function are naturally isomorphic; iso classes of lifts are exactly the p-level functions.", "status": "PROVED" },
    { "statement": "The Z/2 coordinate contributes invariant content to lifts up to isomorphism.", "status": "REFUTED" },
    { "statement": "A partition R of U_n is the iso common equality of some finite family iff the induced order on U_n/R is antisymmetric iff R is the kernel of a monotone map to a finite chain.", "status": "PROVED" },
    { "statement": "Realizable partitions are closed under coarsening.", "status": "PROVED" },
    { "statement": "The exact partition of F={A_3,z} is realizable.", "status": "REFUTED" },
    { "statement": "Delta_iso is the coarsest family-determined observable whose quotient is guaranteed to be a poset, and it is gauge-invariant.", "status": "PROVED" },
    { "statement": "The iso-invariant content of a finite fiber is a finite poset with a class map; lift/forget is a presentation of kernels of monotone maps between finite chains.", "status": "PROVED" },
    { "statement": "Literal full ceiling L(a,b)<=b for 0<=a<=b is inconsistent with lawfulness.", "status": "PROVED" },
    { "statement": "The repaired full ceiling for b>=1 is equivalent to tower-restrictability.", "status": "PROVED" },
    { "statement": "In the faithful locus, p-level ceiling iff repaired full ceiling, and the unit implies both.", "status": "PROVED" },
    { "statement": "L_tower satisfies p-level for a>=1 and fails the repaired full ceiling at b=2.", "status": "PROVED" },
    { "statement": "The number of linear extensions of Q_n^ind is 1,2,12 for n=1,2,3.", "status": "CHECKED" },
    { "statement": "For E(B_n), |Q^ind|=n(n+1)/2; for {A_n,K_n}, |Q^ind|=2 and the minimal carrier is n.", "status": "PROVED" },
    { "statement": "EE': no EK-composition-closed lawful lift on any C_M realizes E(B_n) for n>=2.", "status": "PROVED" },
    { "statement": "Block obstruction: if L realizes E(B_n), L(K)=1, and L(C_b)<=b for some b>=2, then contradiction.", "status": "PROVED" },
    { "statement": "Theorem U: for n>=2 the base-compatible lawful p-level EK-closed lifts on C_n are exactly A_n and K_n.", "status": "PROVED" },
    { "statement": "u_4=9, lower(4)={L4,M4}, B_2=2, B_3=11.", "status": "PROVED" },
    { "statement": "Every finite RHS admits at least one EK-composition-closed lift on its underlying category.", "status": "OPEN" },
    { "statement": "The exact size of B_n for n>=4 is known.", "status": "OPEN" },
    { "statement": "The exact value of u_5 is known.", "status": "OPEN" },
    { "statement": "The number of linear extensions of Q_n^ind for n>=4 is known.", "status": "OPEN" },
    { "statement": "A non-thin ambient supports an analogous capacity theory for the morphism-level primitive.", "status": "OPEN" },
    { "statement": "The Born rule is forced by dagger compact closed structure.", "status": "REFUTED" },
    { "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.", "status": "REFUTED" },
    { "statement": "The finite calculus reconstructs formal mathematics or finite quantum mechanics.", "status": "REFUTED" }
  ]
}
```