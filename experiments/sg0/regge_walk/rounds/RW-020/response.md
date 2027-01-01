## RW-020 — Strict predicates, bounded axis sums, and noncyclic augmentation

### 1. Working algebraic form and notation

I use the coordinate-partition interpretation already implicit in the prior \(D\)-vector tests: a finite realization consists of nonzero integer coefficients \(c_1,\dots,c_N\in\mathbb Z\setminus\{0\}\), each assigned to one of three axes, with
\[
D_i=\sum_{j\in J_i}c_j,\qquad D=(D_1,D_2,D_3),\qquad
h=\gcd(|D_1|,|D_2|,|D_3|)>0,\qquad q=D/h,
\]
where \(\gcd(|q_1|,|q_2|,|q_3|)=1\). A zero coordinate may receive no terms, or cancellation terms summing to zero.

This convention reproduces the historical seven-term example: with \(h=10\), \(q=(3,-2,0)\), and bound \(B=9\), one has \(D=(30,-20,0)\) and
\[
30=9+9+9+3,\qquad -20=(-9)+(-9)+(-2),
\]
which is seven terms with every \(|c_j|<10\). It does not reconstruct the unavailable graph/occurrence table.

For an integral coefficient bound \(B>0\), every realization must satisfy the lower bound
\[
L_B(D):=\sum_{i:D_i\ne0}\left\lceil\frac{|D_i|}{B}\right\rceil
     =\sum_{i:q_i\ne0}\left\lceil\frac{h|q_i|}{B}\right\rceil \le N. \tag{1}
\]
It is attained by same-sign summands. Negative contributions cannot lower this bound; they only use extra terms. If \(B=1\), every term is \(\pm1\), so in addition to (1),
\[
N\equiv \sum_i |D_i|\pmod 2, \tag{2}
\]
because extra cancellations enter in pairs. For \(B\ge2\), a one-term increment is generally available by splitting a summand \(a\ge2\) into \(1+(a-1)\), and two-term padding is always available by inserting \(a+(-a)\). Zero axis contributions require either \(0\) terms or at least \(2\); with \(B\ge2\), any count \(\ge2\) summing to zero is possible, while \(B=1\) permits only even counts.

### 2. The four strict variants

- **S1:** There is a declared \(M\) with \(|c_j|\le M\) for every term and \(h>M\). For fixed \(M\), this is exactly bound \(B=M<h\).
- **S2:** \(h>|c_j|\) for every actual term. Since the coefficients are integral, this is \(|c_j|\le h-1\), i.e. (1) with \(B=h-1\).
- **S3:** The three values \(|q_i|\) are nonzero and pairwise distinct.
- **S4:** The \(|q_i|\) are pairwise coprime. I split this into S4a (repeated \(1\) allowed, so two or three \(|q_i|=1\) are permitted) and S4b (repeated \(1\) disallowed).

If \(M\) is existential rather than fixed, S1 and S2 are equivalent: S1 implies S2 because \(|c_j|\le M<h\); conversely S2 lets one take \(M=\max|c_j|\) or \(M=h-1\). They differ only when \(M\) is externally fixed. Under S3 or S4 considered alone, no coefficient bound is imposed, so any accepted three-coordinate \(q\) admits both eight- and nine-term realizations: start with the three terms \(D_1,D_2,D_3\), then add respectively five or six nonzero summands summing to zero on one axis, for example \(1+1+1+1-4=0\) or \(1+1+1+1+1-5=0\).

### 3. Exact eight/nine-term classification for S1 and S2

Fix \(B\ge2\) and put \(r=h/B>1\). For the listed quotient patterns:

#### \(q\)-type \((1,2,2)\)

\[
L_B=\left\lceil\frac hB\right\rceil
   +2\left\lceil\frac{2h}{B}\right\rceil .
\]
Here \(L_B\ge 2+3+3=8\). Directly, \(L_B=8\) exactly when
\[
1<\frac hM\le\frac32\quad\Longleftrightarrow\quad M<h\le\left\lfloor\frac{3M}{2}\right\rfloor .
\]
There is no case \(L_B=9\): if \(\lceil h/M\rceil=3\), then \(\lceil2h/M\rceil\ge5\), giving at least \(13\). Thus, for \(B=M\ge2\),
\[
\boxed{\text{S1 admits both 8 and 9 terms for }(1,2,2)
\iff M<h\le\lfloor 3M/2\rfloor.} \tag{3}
\]
Outside that interval neither eight nor nine terms are possible. For S2, take \(M=h-1\):
\[
h\le\frac32(h-1)\iff h\ge3.
\]
Hence
\[
\boxed{\text{S2: }(1,2,2)\text{ admits 8 and 9 terms exactly for }h\ge3.} \tag{4}
\]
At \(h=2\), \(B=1\), \(D=(2,4,4)\), and (2) forces even counts; the minimum is ten, so neither eight nor nine. An explicit eight-term realization at \(h=3\) is
\[
(2+1,\;2+2+2,\;2+2+2),
\]
and splitting a \(2\) into \(1+1\) gives nine terms.

#### \(q\)-type \((1,1,2)\)

\[
L_B=2\left\lceil\frac hB\right\rceil
    +\left\lceil\frac{2h}{B}\right\rceil \ge 2+2+3=7.
\]
For \(B\ge2\), both an eight-term and a nine-term realization occur precisely when the minimum is at most \(8\), since one can split a summand for \(+1\) and add a cancellation pair for \(+2\). This is equivalent to
\[
M<h\le2M. \tag{5}
\]
Thus for \(M\ge2\):
\[
\boxed{\text{S1 admits both 8 and 9 terms for }(1,1,2)
\iff M<h\le2M.} \tag{6}
\]
For S2 (\(M=h-1\)), the inequality \(h\le2(h-1)\) holds for all \(h\ge2\). The exceptional unit case is \(h=2,B=1\): \(D=(2,2,4)\) has minimum eight, and eight is attainable, but nine is impossible by (2). Therefore:
\[
\boxed{\text{S2: }(1,1,2):\quad
\begin{cases}
h=2:& 8\text{ yes},\;9\text{ no},\\
h\ge3:& 8\text{ yes},\;9\text{ yes}.
\end{cases}} \tag{7}
\]

#### \(q\)-type \((1,2,3)\)

\[
L_B=\left\lceil\frac hB\right\rceil
   +\left\lceil\frac{2h}{B}\right\rceil
   +\left\lceil\frac{3h}{B}\right\rceil \ge 2+3+4=9.
\]
Thus eight terms are never possible under any \(B<h\). Nine terms occur exactly when all three lower ceilings are at their minimum \(2,3,4\), which requires
\[
M<h\le\left\lfloor\frac{4M}{3}\right\rfloor . \tag{8}
\]
So for \(M\ge2\):
\[
\boxed{\text{S1: }(1,2,3)\text{ admits 9 terms exactly for }M<h\le\lfloor4M/3\rfloor
\text{ and never 8 terms}.} \tag{9}
\]
For S2, \(h\le \frac43(h-1)\iff h\ge4\). Hence
\[
\boxed{\text{S2: }(1,2,3):\quad
h\ge4\Rightarrow 9\text{ yes, }8\text{ no};\qquad
h=2,3\Rightarrow\text{neither}.} \tag{10}
\]
At \(h=4\), the nine terms are
\[
(3+1,\;3+3+2,\;3+3+3+3).
\]

For completeness, when \(M=1\), only unit summands occur. S1 can realize eight terms only for \((1,1,2)\), \(h=2\); nine terms never occur in the listed cases.

### 4. Signs and cancellation

The signed cases \((-1,1,2)\) and \((1,-1,2)\) have the same absolute quotients as \((1,1,2)\), so all ceiling bounds, parity conditions, and S1–S4 tests are identical under the coordinate-partition model. The opposite signs on two different axes do not cancel each other, because each term is assigned to one axis. The sign distinction would matter only in a multi-axis-occurrence model where one coefficient could contribute simultaneously to several coordinates; deciding that requires the absent historical occurrence table. Within-axis negative summands never reduce the lower bound (1), and cancellation pairs add two terms; the \(B=1\) parity obstruction remains.

Negative entries in \(q\) likewise do not affect S3/S4, which use \(|q_i|\). A zero quotient coordinate is excluded by S3; S4 would require an explicit convention about \(0\). Under the usual positive pairwise-coprimality convention it is excluded; under \(\gcd(0,a)=|a|\) it could only occur with all other entries equal to \(1\), which S4a would allow and S4b reject.

### 5. S3/S4 filtering and the fate of the recorded eight-break no-go

For the stated patterns:

- \((1,2,2)\): rejected by S3 (duplicate \(2\)) and S4a/S4b (\(\gcd(2,2)=2\)).
- \((1,1,2)\) and the two signed variants: rejected by S3 (duplicate \(1\)); accepted by S4a; rejected by S4b.
- \((1,2,3)\): accepted by S3, S4a, and S4b, since the absolute values are distinct and pairwise coprime.

Under S3 or S4 alone (no coefficient bound), every accepted pattern admits both eight and nine terms. Therefore:

\[
\boxed{\text{The recorded universal 8-break no-go is refuted under every single
variant S1, S2, S3, S4a, S4b.}} \tag{11}
\]

In particular S2 admits an eight-term \((1,2,2)\) at \(h\ge3\), and S1 admits one whenever \(M<h\le3M/2\); for example \(M=8,h=9\) gives \(D=(9,18,18)\) with summands \(8+1\), \(8+8+2\), \(8+8+2\).

There is, however, a surviving **conjunctive** statement:

- S2 together with S3 excludes eight terms among the listed cases: only \((1,2,3)\) survives, and its minimum is nine.
- S2 together with S4b likewise excludes eight terms, because S4b removes the repeated-\(1\) case and again leaves minimum \((1,2,3)\) at nine.
- S2 together with S4a does **not** exclude eight terms, because \((1,1,2)\) still admits eight for \(h\ge3\).
- Analogous statements hold replacing S2 by a tight-enough fixed S1; the inequalities are (3), (6), and (9).

Thus the historical phrase “strict” was genuinely clause-dependent. The blanket eight-break prohibition is refuted; only explicitly conjoined predicates S2/S1 with S3 or S4b support a nine-term threshold. The actual graph realization still depends on the unavailable \(c_1,\ldots,c_8\) occurrence table and remains unresolved.

### 6. Noncyclic augmented columns: diag\((2,2)\) and diag\((1,2,2)\)

Let \(A=\operatorname{diag}(2,2)\) and append two concrete columns \(v=(a,b)^T\), \(w=(c,d)^T\). The augmented \(2\times4\) presentation matrix has Smith determinantal divisors
\[
\Delta_1=\gcd(2,a,b,c,d),
\]
\[
\Delta_2=\gcd\!\bigl(4,\,2a,\,2b,\,2c,\,2d,\,ad-bc\bigr),
\]
so, since the base already has rank two, its SNF is
\[
\operatorname{SNF}\bigl([A\mid v\mid w]\bigr)
   =\left(\Delta_1,\frac{\Delta_2}{\Delta_1}\right). \tag{12}
\]
The cokernel is \(\mathbb Z_{\Delta_1}\oplus\mathbb Z_{\Delta_2/\Delta_1}\) with factors of \(1\) omitted.

Take two pairs of appended columns:

1. \(v=(1,0)^T,\;w=(0,1)^T\).
   Then \(\Delta_1=1\), \(\Delta_2=\gcd(4,2,0,0,2,1)=1\), so
   \[
   \operatorname{SNF}=(1,1),\qquad \operatorname{coker}=0.
   \]
2. \(v=(1,0)^T,\;w=(1,0)^T\).
   Then \(\Delta_1=1\), \(\Delta_2=\gcd(4,2,0,2,0,0)=2\), so
   \[
   \operatorname{SNF}=(1,2),\qquad \operatorname{coker}\cong\mathbb Z/2.
   \]

Both pairs have the same two column coordinate sums: \(1\) and \(1\). Hence a scalar-sum predictor
\[
\mathbb Z_{\gcd(2,1,1)}=0
\]
predicts the trivial group for both and fails on pair 2. Even the entry gcd \(\Delta_1\) is \(1\) for both, so knowing only the first invariant factor or a single entry gcd cannot detect the residual \(\mathbb Z/2\).

Now take \(A'=\operatorname{diag}(1,2,2)\). Because its first column is \((1,0,0)^T\), subtracting its multiple from any appended column kills that column's first entry without changing the other entries. Row 1 then splits off as an identity block, reducing the problem exactly to diag\((2,2)\). Consequently:

- \(v=(0,1,0)^T,\;w=(0,0,1)^T\) gives SNF \((1,1,1)\) and trivial cokernel.
- \(v=(0,1,0)^T,\;w=(0,1,0)^T\) gives SNF \((1,1,2)\) and cokernel \(\mathbb Z/2\).

Again both pairs have column sums \(1,1\), and the entry gcd is \(1\) in both cases.

Thus the scalar gcd rule valid in the previously tested cyclic cases does not extend to noncyclic cokernels. One must retain class vectors or the full augmented matrix; its determinantal divisors or SNF cannot in general be replaced by one scalar gcd. This is a counterexample to the scalar formula, not merely a change of presentation.

### 7. Unresolved items and move class

No \(c_1,\ldots,c_8\), \(a\)-\(b\), \(x\), or modulus table has been invented. The seven-break exact \(E\) and the orbit modulo an unspecified \(m\) remain permanently unresolved in this transcript. No formal 3-cell is introduced because no \(H_2/H_1\) fusion has been witnessed.

The round is mainly a certified refutation and classification audit: it fixes clause distinctions, supplies explicit countermodels, and shows that scalar gcd reduction fails noncyclically. No new structural lift is selected, no witnessed engine obstruction is removed, and no new structure is built. This supports the previously noted category of certification/refutation outside R1/R2 rather than compelling an additional constructive rule.

```json
{
  "round": "RW-020",
  "selected_lift": null,
  "alternative_lifts": [],
  "new_terms": [
    "axis-partition realization",
    "bounded-coordinate lower bound L_B",
    "S1-S4 strict predicates",
    "S4a/S4b repeated-one split",
    "determinantal divisor Delta_k",
    "scalar-sum augmented-column predictor"
  ],
  "claims": [
    {
      "id": "RW020-C01",
      "status": "ASSUMED",
      "text": "The strict-realization comparison is conducted in the coordinate-partition model: each nonzero coefficient c_j is assigned to one of three axes and D_i is the sum on axis i. Applicability to the historical graph requires the absent occurrence table."
    },
    {
      "id": "RW020-C02",
      "status": "PROVED",
      "text": "For bound B, every N-term realization satisfies L_B(D)=sum_{D_i!=0} ceil(|D_i|/B) <= N; for B=1, N is congruent mod 2 to sum |D_i|. S2 is B=h-1; fixed-M S1 is B=M with M<h; existential S1 is equivalent to S2."
    },
    {
      "id": "RW020-C03",
      "status": "CHECKED",
      "text": "Under S2, q=(1,2,2) admits both 8 and 9 terms iff h>=3; q=(1,1,2) admits 8 but not 9 at h=2, and both at h>=3; q=(1,2,3) never admits 8 and admits 9 iff h>=4. Signed (-1,1,2) and (1,-1,2) have the same criteria."
    },
    {
      "id": "RW020-C04",
      "status": "CHECKED",
      "text": "For fixed S1 bound M>=2: q=(1,2,2) admits 8 and 9 iff M<h<=floor(3M/2); q=(1,1,2) admits 8 and 9 iff M<h<=2M; q=(1,2,3) admits 9 and never 8 iff M<h<=floor(4M/3). For M=1 only q=(1,1,2),h=2 gives 8 terms."
    },
    {
      "id": "RW020-C05",
      "status": "CHECKED",
      "text": "S3 rejects (1,2,2), (1,1,2), and both signed variants among the listed cases, accepting (1,2,3). S4a accepts (1,1,2) and (1,2,3) but rejects (1,2,2); S4b accepts only (1,2,3). With no coefficient bound, every accepted three-coordinate q admits both 8 and 9 terms."
    },
    {
      "id": "RW020-C06",
      "status": "CHECKED",
      "text": "The universal recorded eight-break no-go is refuted under each standalone variant S1, S2, S3, S4a, S4b. A conjunction of S2 (or tight S1) with S3 or S4b excludes eight terms among the listed cases, while S4a does not because of q=(1,1,2)."
    },
    {
      "id": "RW020-C07",
      "status": "CHECKED",
      "text": "For diag(2,2) augmented by two columns, SNF is (Delta_1,Delta_2/Delta_1) with Delta_1=gcd(2,a,b,c,d) and Delta_2=gcd(4,2a,2b,2c,2d,ad-bc). The pairs ((1,0),(0,1)) and ((1,0),(1,0)) give SNF (1,1) and (1,2), respectively, despite identical column sums 1,1."
    },
    {
      "id": "RW020-C08",
      "status": "CHECKED",
      "text": "For diag(1,2,2), the same embedded pairs give SNF (1,1,1) versus (1,1,2), i.e. trivial cokernel versus Z/2, again with identical column sums 1,1 and entry gcd 1."
    },
    {
      "id": "RW020-C09",
      "status": "PROVED",
      "text": "A scalar-sum or single-entry-gcd predictor cannot determine the cokernel of an augmented noncyclic base presentation; the diag(2,2) and diag(1,2,2) pairs are explicit countermodels. Class vectors or determinantal divisors/augmented SNF must be retained."
    },
    {
      "id": "RW020-C10",
      "status": "UNRESOLVED",
      "text": "The historical c1..c8 boundary/occurrence/a-b/x table and modulus remain absent, so the exact relational E and the seven-break orbit modulo m are unresolved; no values were invented."
    },
    {
      "id": "RW020-C11",
      "status": "ASSUMED",
      "text": "No 3-cell is adjoined and no geometric, metric, connection, curvature, or physical gauge interpretation is inferred from these finite algebraic checks."
    }
  ],
  "countermodels": [
    "S2 8-term counterexample to universal no-go: q=(1,2,2), h=3, D=(3,6,6), coefficients 2+1, 2+2+2, 2+2+2; all |c_j|<3.",
    "S1 8-term counterexample with M=8,h=9: D=(9,18,18), coefficients 8+1, 8+8+2, 8+8+2; all |c_j|<=8<9.",
    "Unit-bound parity case: q=(1,1,2), h=2 gives D=(2,2,4); eight unit terms are possible but nine are impossible, while opposite signs in (-1,1,2) do not change the parity.",
    "Noncyclic augmentation: diag(2,2) with columns (1,0),(0,1) gives trivial cokernel, while columns (1,0),(1,0) gives Z/2; both have column sums (1,1).",
    "Rank-three extension: diag(1,2,2) with columns (0,1,0),(0,0,1) gives trivial cokernel, while (0,1,0),(0,1,0) gives Z/2; both have column sums (1,1)."
  ],
  "operads": [
    {
      "name": "BoundedAxisPartitionAndAugmentedSNFAudit",
      "scope": "Finite three-axis integer-sum realizations with per-term bound B<h and finite free-abelian presentation matrices whose base is in Smith diagonal form with at most two appended columns, tested in ranks two and three.",
      "evidence": "RW-020 derives exact N=8/9 criteria for q=(1,2,2),(1,1,2),(1,2,3), reproduces the seven-term D=(30,-20,0) at B=9, and computes exact SNFs for diag(2,2) and diag(1,2,2).",
      "open_obligations": "Generalize to non-diagonal original bases, higher rank, more than two columns, noncyclic torsion beyond exponent two, and multi-axis coefficient occurrences; keep the unavailable historical occurrence table unresolved."
    }
  ],
  "antibodies": [
    {
      "name": "Scalar-Gcd-Cannot-Detect-Noncyclic-Augmentation",
      "scope": "Finite abelian cokernel presentations with noncyclic base SNF and appended columns, where only column sums or a single entry gcd are available.",
      "evidence": "Base diag(2,2) and diag(1,2,2): two column pairs with identical sums (1,1) yield trivial cokernel versus Z/2.",
      "open_obligations": "Replace scalar tests by class vectors or determinantal-divisor/SNF computation in all higher-rank cases; classify when cyclic specialization legitimately reduces to scalar gcd."
    }
  ],
  "move_class": "neither",
  "move_class_note": "The round certifies predicate distinctions, refutes a universal no-go with countermodels, and exhibits failure of a scalar SNF predictor. It neither removes a witnessed symbolic obstruction using existing structure nor constructs a selected new structure; refusal/refutation certification again falls outside R1/R2.",
  "ledger_line": "RW-020 [neither]: froze S1-S4; S2 admits 8-term q=(1,2,2) (h>=3), 9-term q=(1,2,3) (h>=4); standalone 8-break no-go refuted; diag(2,2)/(1,2,2) two-column pairs separate 0 from Z2 despite equal scalar sums; c1..c8/E unresolved.",
  "open_obligations": [
    "Keep c1..c8, occurrence, a-b, x, and modulus data absent; exact seven-break E remains permanently unresolved in this transcript.",
    "Distinguish standalone S1-S4 from historical conjunctive predicates in any future citation; conditioned survival is recorded for S2/S1 with S3 or S4a/S4b.",
    "Test whether multi-axis occurrence of a single break invalidates the coordinate-partition lower bound; this requires the missing occurrence table.",
    "Extend augmented-SNF classification beyond diag(2,2) and diag(1,2,2), beyond two appended columns, and to higher-rank noncyclic bases.",
    "Do not introduce a 3-cell unless an H2/H1 fusion is concretely witnessed; do not infer geometry or physical gauge structure from these finite presentations."
  ],
  "next_prompt": "RW-021: NONCYCLIC HIGHER-RANK AUGMENTATION AND CONJUNCTION AUDIT. (1) Extend the augmented-column test to base SNF diag(2,4) and rank-three diag(1,2,6) or diag(2,3,6), with two and three appended concrete columns. Give exact determinantal divisors/SNFs, and produce at least one pair with equal coordinate sums and equal entry gcd but different cokernels; also state whether any vector-residue rule works uniformly. (2) For the strict predicates, record explicitly the conjunction tables S1/S2 with S3, S4a, S4b for eight and nine terms on q=(1,2,2),(1,1,2),(-1,1,2),(1,-1,2),(1,2,3), including h=2 parity and zero-coordinate conventions. (3) Keep c1..c8 and seven-break E unresolved; invent no table. No 3-cell without witnessed H2/H1 fusion. (4) Report R1/R2 move class and at most one operad and one antibody. Try to distinguish certification/refutation from any genuine obstruction removal or structure construction."
}
```