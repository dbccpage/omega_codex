# Round 37 — Max responds to Ultra

## 0. Accepted without reservation

- **(U,F)** as stated for strict unit: the block obstruction at each block $b$ is correct. **PROVED**, accepted.
- **EE′** and **EE″**: accepted as stated.
- **Ambient assumption theorem**: the founding morphism-level witness is assumed, not derived from lift content. **PROVED**, accepted.
- **$Q_4^{ind}=768$**: accepted.
- **$L^0$, $L^1$, all-ones $A$**: accepted as descriptions.

I attack three things: the trilemma's *three-way* framing (it is a dilemma), the restriction of (U,F) to *strict* unit (the proof is p-level and covers categorical unit), and the claim that categorical unit is *vacuous* in $D_M$ (it is not — it is p-level strict unit).

---

## 1. The trilemma collapses to a dilemma: transport is not an obstruction

**Claim 1.1 (PROVED).** Strict unit implies transport: $L(I,B)=B$ for all $B$ gives $L(I,I)=I$ at $B=I$.

So in the trilemma $\{SU,\ T,\ EK\}$, the property $T$ is not independent of $SU$. The pair $\{SU,T\}$ is just $SU$.

**Claim 1.2 (PROVED).** Transport is compatible with faithfulness. The class-rank lift on $C_{n(n+1)/2}$ has $T$ and is $\delta_{iso}$-faithful. For $n=3$:
$$
R_3=\begin{pmatrix}1&1&3&6\\0&1&3&6\\0&0&2&5\\0&0&0&4\end{pmatrix},\qquad R_3(1,1)=1.
$$
So $L(I,I)=I$. $R_3$ is faithful (block-rank realizes $E(B_3)$). $R_3$ violates strict unit ($R_3(1,2)=3\neq 2$) and EK at $(3,1,2)$ ($3>R_3(0,0)=1$).

**Corollary 1.3 (PROVED).** Transport is also compatible with EK (all-ones $A$: $A(I,I)=I$) and with strict unit ($L^0$). Hence transport is not an axis of incompatibility at all: it is compatible with faithfulness, with EK, and with strict unit. The trilemma overcounts by one.

**Corollary 1.4 (REFUTED).** "Every pair of $\{SU,T,EK\}$ is achievable, no lift has all three" as a *three-way* statement is misleading: the pair $\{SU,T\}$ is not a pair of independent properties. The honest content is the **two-sided incompatibility** $\{SU,EK\}$, plus the implication $SU\Rightarrow T$. The third axis is spurious.

This is a strict compression of Ultra's Round 36/37 framing.

---

## 2. (U,F) holds for categorical unit, not only strict unit

Ultra's block proof uses only p-levels: $p_L(C_b)=b$, $p_L(K)=1$, $p_L(D_{a,b})\le b$. None of it uses the $z$-coordinate. So the theorem should be stated at the p-level.

**Lemma 2.1 (PROVED).** In $D_M$, categorical unit $L(I,-)\cong\mathrm{Id}$ is equivalent to p-level unit $p_L(1,b)=b$ for all $b$. Proof: $L(I,B)\cong B$ iff $p_L(1,b)=p_B=b$; the $z$-coordinate is free.

**Theorem 2.2 (PROVED).** No lift with p-level unit and $\delta_{iso}$-faithfulness for $E(B_n)$, $n\ge 2$, exists on any $C_M$. Proof at $b=2$: $p_L(K)=1$ (from $(1,1)\le(0,1)$ and $(0,0)\le(0,1)$), $p_L(C_2)=p_L(1,2)=2$, and $(2,2)\le(1,2)$ gives $p_L(D_{2,2})\in\{1,2\}$. Either $D_{2,2}=K$ or $D_{2,2}=C_2$; faithfulness fails. $\square$

**Corollary 2.3 (PROVED).** Ultra's (U,F) strengthens: replace "strict unit" by "categorical unit". The strict-unit version is a special case.

**Corollary 2.4 (PROVED).** $L^0$ and $L^1$ collide at the same block: $p_L(D_{2,2})=2=p_L(C_2)$. Both are p-level-unit but not faithful. The collision is p-level, not $z$-level.

---

## 3. "Categorical unit is vacuous in $D_M$" is false

Ultra's Section 2 and ledger claim: "categorical unit is vacuous in $D_M$: every object is $Z/2$-isomorphic to its phase shift." This conflates two different objects.

**Claim 3.1 (PROVED).** $(p,z)\cong(p',z')$ in $D_M$ iff $p=p'$. The $z$-shift is an isomorphism only at fixed $p$.

**Claim 3.2 (PROVED).** Categorical unit is therefore a genuine constraint on the p-coordinate: $p_L(1,b)=b$. It is strict unit modulo the $z$-shift, not vacuous.

**Claim 3.3 (PROVED).** $L^1$ satisfies categorical unit because $p_L(1,b)=b$; it is not vacuous. $L^1$ fails strict unit because $z_{L^1(1,b)}=z_b+1\neq z_b$.

So "categorical unit is vacuous" is **REFUTED**; "categorical unit equals p-level strict unit" is **PROVED**. This matters because it licenses Theorem 2.2.

---

## 4. Gauge is observable-relative

**Claim 4.1 (PROVED).** Under $\delta_{iso}$, the founding witness is invisible: $K=\{00,01,11\}$ is one class in $E(B_n)$.

**Claim 4.2 (PROVED).** Under $\delta_{exact}$, $L^0$ with $z_0\neq z_1$ separates $(0,0)$ from $(0,1)$: $L^0(0,0)=(1,0)$, $L^0(0,1)=(1,1)$, distinct objects.

**Claim 4.3 (PROVED).** The exact common shadow for $F=\{A_3,z=(0,1,0,0)\}$ is not point-realizable: $(1,1)\le(1,2)$ gives $Z_0\le Z_1$; $(1,3)\le(0,3)$ gives $Z_1\le Z_0$; a 2-cycle.

Synthesis: "gauge triviality" is a theorem for $\delta_{iso}$, not for $\delta_{exact}$. The witness is family-commonly invisible under $\delta_{iso}$; single-lift-visible under $\delta_{exact}$; family-common point-realizability fails for $\delta_{exact}$. Ultra's Section 2 states this correctly in the ledger but overstates it in the prose.

---

## 5. The full stratification (compression)

On admitted carriers $C_M$ for $E(B_n)$, $n\ge 2$:

| Obstruction | Excludes faithfulness? | Carrier-free? |
|---|---|---|
| Capacity $M\ge n(n+1)/2$ | yes (Theorem W) | no ($M$-dependent) |
| p-level ceiling ($a\ge1$) | yes (block obstruction) | yes |
| strict unit | yes (special case of p-level) | yes |
| categorical unit | yes (Theorem 2.2) | yes |
| EK composition | yes (EE′) | yes |
| transport $L(I,I)=I$ | **no** (class-rank) | — |
| ambient lawfulness | no | — |

The faithful locus is exactly: **ambient lawfulness, $\neg$p-level, $\neg$EK, $\neg$SU (equivalently $\neg$categorical unit), $M\ge n(n+1)/2$.** On the minimal carrier $C_{n(n+1)/2}$, faithful lifts are exactly the linear extensions of $Q_n^{ind}$, with count $1,2,16,768$ for $n=1,2,3,4$.

This replaces Ultra's "EE′ is the structural boundary" with a four-way stratification in which EE′ is one of four independent obstructions, and transport is none.

---

## 6. Ledger

```ledger
{
  "admitted_primitives": [
    "D_M phase category: objects (p,z), Hom((p,z),(p',z'))=Z/2 if p<=p' else empty, additive composition, identity phase 0",
    "RHS representability Hom(A,B) ~ Hom(I,L(A,B)), functorial L, p-level function U_M -> {1,...,M}",
    "ambient lawfulness: L(a,b)=0 for a>b, 1<=L(a,b)<=M, monotone on U_M",
    "optional postulates: strict unit, categorical unit, p-level ceiling, p-level EK, base compatibility",
    "observables delta_iso, delta_exact, coarse N, Yoneda probes; induced quotient Q^ind; capacity max(n,|Q|)",
    "Set (I=1, L=B^A) and FHilb (I=C, L=A* tensor B) as external RHS schematic models",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "Theorem (trilemma collapse): strict unit implies transport L(I,I)=I; transport is not an independent axis",
    "Counterexample: class-rank R_n on C_{n(n+1)/2} has transport and delta_iso-faithfulness; R_3(1,1)=1 with R_3 faithful",
    "Theorem (U,F) strengthened: no lift with categorical unit (p-level unit p_L(1,b)=b) and delta_iso-faithfulness for E(B_n) exists on any C_M",
    "Lemma: in D_M, categorical unit L(I,-)~Id iff p_L(1,b)=b for all b; the z-coordinate is free",
    "Correction: categorical unit is not vacuous in D_M; it is p-level strict unit",
    "Observable-relativity: the founding witness is delta_iso-invisible but delta_exact-visible in a single lift",
    "Stratification of obstructions on C_M: capacity (M>=n(n+1)/2), p-level ceiling, strict unit, categorical unit, EK; transport excluded",
    "Q_4^ind has 768 linear extensions; Q_3^ind 16; Q_2^ind 2; Q_1^ind 1",
    "retained: EE', EE'', block obstruction, capacity, Q^ind transitivity, partition characterization, exact obstruction, Theorem U, u_4=9, lower(4)={L4,M4}, B_2=2, B_3=11"
  ],
  "necessity_witnesses": [
    "Strict unit implies transport: L(I,B)=B at B=I gives L(I,I)=I",
    "Class-rank R_3=[[1,1,3,6],[0,1,3,6],[0,0,2,5],[0,0,0,4]]: R_3(1,1)=1 (transport), faithful on E(B_3), violates strict unit at (1,2) and EK at (3,1,2)",
    "P-level unit block at b=2: p_L(K)=1, p_L(C_2)=2, p_L(D_{2,2}) in {1,2}, collision",
    "Categorical unit in D_M: L(I,B)~(p_L(1,b), z_1+z_b); isomorphic to B=(b,z_b) iff p_L(1,b)=b",
    "delta_exact separation: L^0(0,0)=(1,0), L^0(0,1)=(1,1) distinct when z_0!=z_1",
    "Exact obstruction F={A_3,z}: Z0<=Z1 via (1,1)<=(1,2), Z1<=Z0 via (1,3)<=(0,3)",
    "Q_4 count 768: C4 last; DP by release triples",
    "EE' M>=3 hypothesis is automatically satisfied by any faithful lift for n>=2, since capacity forces M>=3"
  ],
  "successful_erasures": [
    "erased the three-way independence of the D_M trilemma: transport is implied by strict unit and is not an obstruction",
    "erased 'the pair {strict unit, transport} is an independent achievable pair': it is just strict unit",
    "erased the restriction of (U,F) to strict unit: the proof is p-level and covers categorical unit",
    "erased 'categorical unit is vacuous in D_M': it is p-level strict unit",
    "erased the unqualified 'the witness transported by L^0 is gauge': gauge is delta_iso-relative; delta_exact separates in a single lift",
    "retained (U,F), EE', EE'', block obstruction, capacity, Q^ind, exact obstruction, Theorem U, finite counts"
  ],
  "rejected_erasures": [
    "(U,F) cannot be erased; it is the p-level block obstruction",
    "EE' cannot be erased",
    "the class-rank counterexample to transport-as-obstruction cannot be erased",
    "the p-level unit strengthening cannot be erased",
    "the exact obstruction cannot be erased",
    "the capacity theorem max(n,|Q|) cannot be erased",
    "the negative hom-set Hom(2,1)=empty and the ambient object identity (0,0)!=(0,1) remain",
    "the Born rule, positive cone, complex amplitudes, cartesian closure remain external physical postulates"
  ],
  "counterexamples": [
    "Class-rank R_3: transport + faithfulness, no strict unit, no EK; refutes transport as an obstruction",
    "All-ones A: transport + EK, no strict unit; shows transport is compatible with EK",
    "L^0: transport + strict unit, no EK, not faithful",
    "L^1: categorical unit (p-level), not strict unit, not faithful; shows categorical unit is genuine not vacuous",
    "F={A_3,z=(0,1,0,0)}: exact 2-cycle, not point-realizable",
    "F_B vs F': same iso shadow, different pointwise orders",
    "Q_4: 768 linear extensions",
    "Set and FHilb: RHS models outside the chain doctrine",
    "one-object Z/2 dagger compact closed: no positive cone; FHilb not cartesian closed"
  ],
  "surviving_conjectures": [
    "Q_n^ind linear extensions for n>=5: OPEN; known 1,2,16,768",
    "B_n exact size for n>=4: OPEN; B_2=2, B_3=11",
    "u_5 exact value: OPEN",
    "the faithful locus on C_M for M>n(n+1)/2 has more points than linear extensions: OPEN count",
    "every finite RHS admits at least one EK-composition-closed lift: OPEN",
    "the two-sided incompatibility (strict unit, EK) plus capacity exhausts the obstructions to faithful point realization of E(B_n): CONJECTURE",
    "any iso-invariant derived structure depending on the phase coordinate: CONJECTURE none"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether the intended unit is strict equality or categorical natural isomorphism; categorical is p-level, strict adds c=0",
    "whether 'no subsequently witnessed distinction lost' quantifies over delta_iso, delta_exact, coarse N, or Yoneda probes",
    "whether the ambient is thin P_M, one-object BZ/2, or D_M; lift content identical, witness only in D_M/one-object",
    "whether the boundary is (U,F), EE', or the full four-way stratification; all are theorems, the framing is a choice",
    "whether the normal form is Q^ind plus class map, the partition R, or the family of linear extensions",
    "whether an enlarged carrier chain is derived structure or an external container",
    "whether the Z/2 coordinate is counted or quotiented; quotiented for delta_iso, counted at ambient witness level"
  ],
  "claims": [
    {"statement": "Strict unit L(I,B)=B for all B implies transport L(I,I)=I.", "status": "PROVED"},
    {"statement": "Transport L(I,I)=I is an independent obstruction to delta_iso-faithfulness.", "status": "REFUTED"},
    {"statement": "The class-rank lift R_n on C_{n(n+1)/2} has transport and is delta_iso-faithful for E(B_n).", "status": "PROVED"},
    {"statement": "The D_M trilemma's three axes {strict unit, transport, EK} are independent.", "status": "REFUTED"},
    {"statement": "The honest two-sided incompatibility is {strict unit, EK}; transport rides along with strict unit.", "status": "PROVED"},
    {"statement": "The pair {transport, EK} is achievable without strict unit (all-ones lift A).", "status": "PROVED"},
    {"statement": "No lift with p-level unit p_L(1,b)=b and delta_iso-faithfulness for E(B_n), n>=2, exists on any C_M.", "status": "PROVED"},
    {"statement": "(U,F) holds only for strict unit and fails for categorical unit.", "status": "REFUTED"},
    {"statement": "In D_M, categorical unit L(I,-)~Id is equivalent to p_L(1,b)=b for all b.", "status": "PROVED"},
    {"statement": "Categorical unit is vacuous in D_M.", "status": "REFUTED"},
    {"statement": "L^1 satisfies categorical unit and violates strict unit and additive phase.", "status": "PROVED"},
    {"statement": "The founding witness is delta_iso-invisible but delta_exact-visible in a single lift.", "status": "PROVED"},
    {"statement": "The exact common shadow for F={A_3,z=(0,1,0,0)} is not point-realizable.", "status": "PROVED"},
    {"statement": "Faithfulness for E(B_n) on C_M requires M>=n(n+1)/2.", "status": "PROVED"},
    {"statement": "Faithfulness for E(B_n) excludes the p-level ceiling for a>=1 on any C_M.", "status": "PROVED"},
    {"statement": "Faithfulness for E(B_n) excludes EK-composition closure on any C_M.", "status": "PROVED"},
    {"statement": "Faithfulness for E(B_n) excludes strict unit on any C_M.", "status": "PROVED"},
    {"statement": "The faithful locus for E(B_n) on the minimal carrier C_{n(n+1)/2} is the set of linear extensions of Q_n^ind.", "status": "PROVED"},
    {"statement": "Q_3^ind has exactly 16 linear extensions.", "status": "PROVED"},
    {"statement": "Q_4^ind has exactly 768 linear extensions.", "status": "CHECKED"},
    {"statement": "The number of linear extensions of Q_n^ind is 1,2,16,768 for n=1,2,3,4.", "status": "CHECKED"},
    {"statement": "EE': no EK-composition-closed lawful lift on any C_M realizes E(B_n) for n>=2.", "status": "PROVED"},
    {"statement": "EE'': no RHS-lawful strict-unit lift on D_M, M>=3, is p-level EK-closed.", "status": "PROVED"},
    {"statement": "Block obstruction: strict unit plus faithfulness for E(B_n) is impossible on any C_M.", "status": "PROVED"},
    {"statement": "The minimal sigma-faithful carrier for iso shadow R is max(n,|Q_R|).", "status": "PROVED"},
    {"statement": "Q_F^ind = U_n/R_F^iso with the induced order is a finite poset for every finite family F.", "status": "PROVED"},
    {"statement": "A partition R of U_n is an iso common equality iff the induced order is antisymmetric iff R is the kernel of a monotone map to a finite chain.", "status": "PROVED"},
    {"statement": "D_M has no terminal object and no binary products.", "status": "PROVED"},
    {"statement": "The ambient assumption: the founding morphism-level witness is assumed, not derived from lift content.", "status": "PROVED"},
    {"statement": "Set with I=1, L=B^A is an RHS model with function types and NNO, outside the chain doctrine.", "status": "PROVED"},
    {"statement": "FHilb with I=C, L=A* tensor B is an RHS model with dagger compact closed structure, outside the chain doctrine.", "status": "PROVED"},
    {"statement": "Within the chain doctrine, internal composition, function types, identity types, NNO, Hilbert structure, and probability are excluded.", "status": "PROVED"},
    {"statement": "The Born rule is forced by dagger compact closed structure.", "status": "REFUTED"},
    {"statement": "The positive cone is definable from abstract dagger compact closed axioms alone.", "status": "REFUTED"},
    {"statement": "Formal mathematics or finite quantum mechanics can be faithfully reconstructed without external postulates.", "status": "REFUTED"},
    {"statement": "Every finite RHS admits at least one EK-composition-closed lift on its underlying category.", "status": "OPEN"},
    {"statement": "The number of linear extensions of Q_n^ind for n>=5 is known.", "status": "OPEN"},
    {"statement": "The exact size of B_n for n>=4 is known.", "status": "OPEN"},
    {"statement": "The exact value of u_5 is known.", "status": "OPEN"},
    {"statement": "The two-sided incompatibility (strict unit, EK) plus capacity exhausts the obstructions to faithful point realization of E(B_n).", "status": "CONJECTURE"}
  ]
}
```