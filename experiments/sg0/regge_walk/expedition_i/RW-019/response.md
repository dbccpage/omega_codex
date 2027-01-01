## RW-019: strictness and residue-record audit

### 1. Record audit and the seven-break residue

The supplied historical record does not contain an explicit incidence table for c1,…,c8. In particular, it lacks all of the following data needed to reconstruct the seven-break evaluation E:

- the oriented boundaries ∂c1,…,∂c8, including which edges occur and their incidence signs;
- the face coefficient signs;
- the exact occurrence/count data for the distinguished a and b entries;
- the associated x-values;
- the modulus m needed to reduce E and the orbit E+2Z.

Those fields cannot be inferred from the compact ledger. Therefore the seven-break enumeration of E and the reduced orbit E+2Z (mod m) are marked **permanently UNRESOLVED** in the accessible record, pending an actual archival retransmission. No value is invented.

### 2. The weak h=2 example and the strict predicate

Take its three coordinate sums to be produced by positive terms

- coordinate 1: (1,1), sum 2;
- coordinate 2: (1,3), sum 4;
- coordinate 3: (1,1,1,3), sum 6.

Thus D=(2,4,6), h=gcd(2,4,6)=2, and the normalized quotients are q=(1,2,3). There are eight terms, the largest actual coefficient has magnitude 3, and all three coordinates are nonzero.

The possible clauses are not equivalent:

- **h>M bound:** with M=8, 2>8 is false.
- **h greater than every actual coefficient magnitude:** 2>max(1,1,1,3)=3 is false.
- **distinct quotients:** q=(1,2,3) has distinct positive entries: true.
- **pairwise coprime quotients:** gcd(1,2)=gcd(1,3)=gcd(2,3)=1: true.

Hence D=(2,4,6) is excluded by the two h-dominance clauses but included by distinct-quotient or pairwise-coprime clauses alone. Consequently, any claim that “there is no strict eight-break three-axis class with h>1 and coefficient bound at most 8” is **CONDITIONAL** on which strict predicate is historically meant. It cannot be stated unconditionally.

### 3. Nine-term witnesses and eight-term alternatives

For M=9,10,12, put h=M+1 and partition the nine coefficients among the three axes as

- (1,M), sum h;
- (M,M,2), sum 2h;
- (M,M,M,3), sum 3h.

Explicitly:

- M=9, h=10: (1,9), (9,9,2), (9,9,9,3), giving D=(10,20,30).
- M=10, h=11: (1,10), (10,10,2), (10,10,10,3), giving D=(11,22,33).
- M=12, h=13: (1,12), (12,12,2), (12,12,12,3), giving D=(13,26,39).

Each uses nine terms, every coefficient has magnitude at most M, h>M, and the normalized quotient is (1,2,3), which is both distinct and pairwise coprime. The same formula also works for M=8.

For eight terms, consider quotient pattern (1,2,2). With M=8 and h=9, the partitions

- (1,8), sum 9;
- (8,8,2), sum 18;
- (8,8,2), sum 18

use 2+3+3=8 terms, all at most 8, and give D=(9,18,18), h=9, q=(1,2,2). This survives both h>8 and h greater than every actual coefficient, but fails distinctness and pairwise coprimality because the two 2's repeat.

Signed terms cannot improve the term count under h larger than every individual coefficient. Indeed, if |c_j|<h and an axis is to sum to h|q_i|, then k terms give at most k(h−1), so k≥|q_i|+1. For three nonzero quotients with distinct absolute values, the minimum is therefore

(1+1)+(2+1)+(3+1)=9.

Thus no signed eight-term construction can realize three nonzero quotients with distinct absolute values 1,2,3. There are two semantic caveats:

- pairwise coprimality usually permits repeated 1's, and q=(1,1,2) can be realized with eight terms, e.g. (1,1,7), (1,8), (8,8,2), giving D=(9,9,18), h=9;
- if “distinct quotients” compares signed integers rather than absolute magnitudes, q=(1,−1,2) allows the same eight-term count, though its absolute values repeat.

### 4. Added columns, non-coordinate classes, and same-SNF counterexample

Let A be an integer presentation matrix with cyclic cokernel G≅Z_g. If v1,v2 are appended columns and r_j∈Z_g is the class of v_j under a generator identification of G, then

G/⟨[v1],[v2]⟩ ≅ Z_g/⟨r1,r2⟩ ≅ Z_gcd(g,r1,r2).

The values r_j must be computed after the presentation relations are imposed; raw coordinate entries need not be the class coordinates. For noncyclic G this scalar formula is not sufficient: one needs the class vectors in the invariant decomposition or the SNF of the augmented matrix.

A same-SNF pair demonstrates both points. Let

A1 = [[1,0],[0,6]],   A2 = [[2,1],[0,3]].

Both have SNF diag(1,6), hence both cokernels are cyclic of order 6. Append the same two columns v1=(1,1)^T and v2=(0,2)^T.

- For A1, the class functional is φ1(x,y)=y mod 6. Thus r1=1 and r2=2, and the augmented quotient is Z_gcd(6,1,2), which is trivial.
- For A2, the relations are 2e1=0 and e1+3e2=0, so e1=−3e2 and φ2(x,y)=y−3x mod 6. Hence v1 has class r1=−2≡4, while v2 has class r2=2. The augmented quotient is Z_gcd(6,4,2)=Z2.

Thus the identical base SNF and identical appended columns give different augmented quotients. In particular, the class 4 of (1,1) is a genuinely non-coordinate value; using a raw entry 1 would give the wrong answer. Bare base SNF is insufficient to determine the result.

### 5. R1/R2 assessment

This round performs record audit, strictness comparison, witness/countermodel construction, and scope testing of the added-column formula. It does not remove an existing obstruction and does not introduce a structural lift; in particular, no 3-cell is added and no H2/H1 fusion is asserted. The operation is therefore classified as **neither**, consistent with the previously observed certification/refusal/testing activity. It does not establish a new universal R1/R2 counterexample, but it confirms that base-SNF classification alone cannot replace an account of the appended functional classes.

```json
{
  "round": "RW-019",
  "selected_lift": null,
  "alternative_lifts": [],
  "new_terms": [
    "conditional eight-break no-go",
    "h-dominance clause versus quotient clause",
    "class coordinate under augmented presentation",
    "base-SNF insufficiency for augmented cokernel"
  ],
  "claims": [
    {
      "id": "RW19-C1",
      "status": "CHECKED",
      "text": "The accessible historical record omits explicit c1..c8 boundaries, face signs, a/b occurrence data, x-values, and modulus m; these cannot be reconstructed from the compact ledger."
    },
    {
      "id": "RW19-C2",
      "status": "UNRESOLVED",
      "text": "The seven-break exact E and its reduced orbit E+2Z mod m are permanently unavailable in the present record absent archival retransmission."
    },
    {
      "id": "RW19-C3",
      "status": "CHECKED",
      "text": "D=(2,4,6) from (1,1),(1,3),(1,1,1,3) gives h=2 and q=(1,2,3); it satisfies distinctness and pairwise coprimality but fails h>M and h>max actual coefficient."
    },
    {
      "id": "RW19-C4",
      "status": "UNRESOLVED",
      "text": "The eight-break three-axis no-go for h>1 is conditional until the historical strict predicate is fixed; D=(2,4,6) distinguishes the clauses."
    },
    {
      "id": "RW19-C5",
      "status": "CHECKED",
      "text": "Nine-term witnesses for M=9,10,12 are (1,M),(M,M,2),(M,M,M,3) with h=M+1 and D=(h,2h,3h); all coefficients are at most M and q=(1,2,3)."
    },
    {
      "id": "RW19-C6",
      "status": "CHECKED",
      "text": "The eight-term pattern (1,2,2) is realized for M=8,h=9 by (1,8),(8,8,2),(8,8,2); it survives h>M but fails distinctness and pairwise coprimality."
    },
    {
      "id": "RW19-C7",
      "status": "CHECKED",
      "text": "Signed terms cannot beat the lower bound k>=|q_i|+1 on each axis when every individual coefficient has magnitude less than h; three distinct absolute quotients therefore require at least nine terms."
    },
    {
      "id": "RW19-C8",
      "status": "CHECKED",
      "text": "Repeated 1 permits an eight-term pairwise-coprime pattern (1,1,2); signed-distinctness can also admit (1,-1,2) if absolute quotients are not required distinct."
    },
    {
      "id": "RW19-C9",
      "status": "PROVED",
      "text": "For cyclic cokernel Z_g, adding columns of classes r1,r2 yields Z_gcd(g,r1,r2) after the class coordinates are correctly computed."
    },
    {
      "id": "RW19-C10",
      "status": "CHECKED",
      "text": "A1=[[1,0],[0,6]] and A2=[[2,1],[0,3]] both have SNF(1,6), but appending the same columns (1,1),(0,2) gives a trivial quotient for A1 and Z2 for A2."
    },
    {
      "id": "RW19-C11",
      "status": "UNRESOLVED",
      "text": "No single scalar gcd formula is asserted for noncyclic cokernels; class vectors or augmented-matrix SNF are required there."
    }
  ],
  "countermodels": [
    "D=(2,4,6), h=2, q=(1,2,3) from eight positive terms: included by distinct/coprime clauses, excluded by h-dominance clauses.",
    "Eight-term q=(1,2,2): D=(9,18,18), h=9, coefficients (1,8),(8,8,2),(8,8,2), survives h>coefficient bound but fails distinct/coprime.",
    "Eight-term q=(1,1,2): D=(9,9,18) from (1,1,7),(1,8),(8,8,2), survives pairwise coprimality if repeated 1 is allowed.",
    "Signed q=(1,-1,2) can survive a signed-distinct reading if absolute quotient values need not be distinct.",
    "Same-SNF pair A1=[[1,0],[0,6]] and A2=[[2,1],[0,3]] with appended (1,1),(0,2) gives trivial versus Z2 augmented quotients."
  ],
  "operads": [
    {
      "name": "CyclicCokernelAddedColumnQuotient",
      "scope": "Integer presentations with cyclic cokernel Z_g and one or more appended columns whose classes r_j in Z_g are computed under the presentation relations.",
      "evidence": "A1/A2 same-SNF pair, including the non-coordinate class 4=1-3 mod 6; cyclic quotient formula Z_gcd(g,r1,r2).",
      "open_obligations": "Extend to noncyclic cokernels using class vectors or augmented SNF, and specify coordinate-free transformation rules under unimodular changes."
    }
  ],
  "antibodies": [
    {
      "name": "Bare-Base-SNF-Does-Not-Fix-Augmented-Quotient",
      "scope": "Adding columns to an integer presentation when only the SNF of the base matrix is retained; includes cyclic cokernel cases.",
      "evidence": "A1 and A2 both have SNF(1,6) yet yield augmented quotients 0 and Z2 under identical appended columns.",
      "open_obligations": "Determine and record the minimal additional invariant (left-unimodular class data or augmented SNF) needed, and test noncyclic cases only when required."
    }
  ],
  "move_class": "neither",
  "move_class_note": "Record audit, strictness comparison, countermodel construction, and formula-scope testing neither remove a recorded obstruction nor introduce a selected structural lift. No 3-cell or H2/H1 fusion is added. This confirms the existing certification/testing category outside R1/R2 rather than a new universal rule.",
  "ledger_line": "RW-019 [neither]: c1..c8/a-b/x/m absent; seven-break E permanently UNRESOLVED. D=(2,4,6), q=(1,2,3), strict clause-dependent. 9-term M=9,10,12 checked; 8-term (1,2,2) survives h>coeff. Same-SNF bases give trivial vs Z2 after added columns; no 3-cell.",
  "open_obligations": [
    "Restore an explicit c1..c8 boundary, face-sign, a/b occurrence, x-value, and modulus table or retain the seven-break E result as permanently unavailable in this transcript.",
    "Fix the historical strict predicate explicitly: h>M, h>every actual coefficient, distinct signed or absolute quotients, and whether pairwise coprimality allows repeated 1.",
    "State separately whether an eight-term no-go remains under each fixed predicate; do not conflate the (1,2,2), (1,1,2), and signed (1,-1,2) cases.",
    "For appended columns beyond cyclic cokernels, replace scalar gcd reasoning by class vectors or augmented-matrix SNF; avoid unnecessary generalization until required.",
    "Continue searching for a genuine R1/R2 counterexample, but do not introduce a 3-cell without a witnessed H2/H1 fusion."
  ],
  "next_prompt": "RW-020: STRICT PREDICATE FREEZE AND NONCYCLIC AUGMENTATION TEST. (1) Do not impose a new global predicate by fiat. Compare four explicit strict variants for three-axis D with h=gcd(D), q=D/h, and individual coefficients c_j: S1 h>M with |c_j|<=M; S2 h>|c_j| for every actual c_j; S3 distinct nonzero absolute quotients |q_i|; S4 pairwise coprime |q_i| with repeated 1 allowed and then disallowed. Determine precisely which variants admit or exclude eight- and nine-term realizations, including q=(1,2,2), q=(1,1,2), signed (-1,1,2) or (1,-1,2), and cancellation cases. (2) State whether the recorded eight-break no-go survives under any single variant; otherwise mark it refuted or unresolved. (3) Extend the added-column test beyond cyclic cokernels using base SNF diag(2,2) or diag(1,2,2), with two appended concrete columns. Compare the scalar gcd prediction against the exact augmented SNF and give at least one counterexample if the scalar formula fails. (4) Keep c1..c8 and seven-break E unresolved; invent no table. No 3-cell without witnessed H2/H1 fusion. (5) Report R1/R2 move class and at most one operad and one antibody."
}
```