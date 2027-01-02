# Review of "An optimization view on tensor geometry" (Maaz, 2026-12-25)

Source: https://www.mmaaz.ca/writings/tensorgeometry.html — full
transcription in `source_transcription.md` (same folder). Section names
below are the post's. Dispositions match `../paper_claim_ledger.md`:
**STANDS** (standard mathematics, correctly restated),
**STANDS-AS-ARITHMETIC-ONLY** (the numbers are right; the inference they
are asked to carry is not established), **FAILS** (false as stated),
**UNSUPPORTED** (asserted without proof or checkable citation),
**NOT-CHECKABLE-AS-STATED** (no statement precise enough to check).

Evidence labels: *recomputed* = verified in `../code/checks.py` or
`../lean4/TensorGeometry.lean` in this package; *supplied* = taken from
the post or from the standard literature as cited; *unchecked* = not
verified here.

## 0. Provenance, before the mathematics

The post attributes the theory to "a new field of mathematics developed
by an OpenAI model" and rests every novel step on references [1]–[9]:
a GitHub repository (`github.com/openai/math`) and eight "OpenAI Math
Release preprints" dated October 2 – December 11, 2026, linked as PDFs
inside that repository. As far as the public record available to this
review establishes, no such papers exist: there is no journal, arXiv, or
publisher record for any of them, and the post supplies no other route
to them. References [10]–[12] and [16] are X (Twitter) posts. Reference
[17] is an arXiv identifier (`arXiv:2610.34273`, October 2026) that this
review did not verify. References [13]–[15] are real and correctly
cited (Strassen 1969; Hopcroft–Kerr 1971; Winograd 1971, with their
standard DOIs).

Consequence: every step of the post that is credited to "OpenAI" —
the CAT(0) embedding, the Euclidean geometrization theorem, the tripod
principle, the tightness argument, and all four headline applications —
has, within the post, the status of an appeal to an unavailable source.
That does not make the claims false. It makes them **unproven as
presented**, and the review below treats them accordingly: what can be
checked from the post itself is checked; the rest is named as a gap,
not filled in charitably and not denounced beyond what the checks show.

One fairness note in the other direction: the value $\omega = 9/4$
contradicts no known theorem. The published state of knowledge is
$2 \le \omega < 2.373$ (*supplied*, standard literature). The post's
conclusion is therefore not refuted by known results; it is unproven,
with its proof resting on premises that are themselves unproven and
unpublished.

## 1. What is standard mathematics, correctly restated

These parts of the post are accurate expositions of known theory. They
are the load-bearing *background*, and none of the headline results
follows from them alone.

- **Basics of tensors.** Tensor product, direct sum, Kronecker product,
  rank as the minimum number of rank-1 summands, order-2 agreement with
  matrix rank: all standard and correct. **STANDS.**
- **Motivation via matrix multiplication.** The $M(n)$ encoding, the
  displayed $M(2)$ in both formula and NumPy form (agreement
  *recomputed*, check (i): 64/64), Strassen's decomposition as printed
  (*recomputed*, check (ii) and Lean `strassen_eq`: it sums to $M(2)$
  exactly), $R(M(2)) = 7$ with the Hopcroft–Kerr / Winograd lower bound
  correctly attributed [14][15], the recursion giving
  $\omega \le \log_2 7$, submultiplicativity of rank (formalized and
  proved here in general: Lean `RankLE_kron`), asymptotic rank via
  Fekete's lemma, and $\omega = \log_2 \widetilde{R}(M(2))$. The last is
  Strassen's theorem, correctly stated; the post flags that it skips the
  analytic details. **STANDS.**
- **Linear and conic programming.** LP duality, weak and strong duality
  (stated correctly *in this section*), shadow prices, Farkas' lemma,
  conic duality, and the conic Farkas lemma with its closedness caveat
  ("assuming $A(K)$ is closed") correctly noted. **STANDS.**
- **Asymptotic restriction as a conic program.** Restriction,
  $D_k(r)$, $R(T) = \min\{r : T \preceq D_k(r)\}$, asymptotic
  restriction and its listed algebraic properties, the cone $K$ built
  from formal differences $[T] - [S]$, the dual-cone characterization of
  $S \not\lesssim T$, the four spectral-point properties, and Strassen's
  duality theorem
  ($S \lesssim T \iff \phi(S) \le \phi(T)\ \forall \phi \in \Delta_k$)
  are a correct statement of Strassen's asymptotic spectrum theory. The
  post is candid that steps are skipped — in particular that
  multiplicativity of the relevant functionals "requires some additional
  algebraic arguments" — and those skipped steps are exactly where the
  real proof of Strassen duality lives; but the *statement* is the real
  theorem, and the flattening-rank example of a spectral point,
  including the worked $S \not\lesssim T$ example with values $2$ and
  $1$, is correct. The corollary
  $\omega = \max_{\phi \in \Delta_3} \log_2 \phi(M(2))$ is a correct
  consequence of Strassen duality. **STANDS** (as statements of known
  theorems; this package does not re-prove Strassen duality, and the
  ledger says so).

## 2. What is correct local arithmetic

Each of these was *recomputed* exactly (integer / rational arithmetic,
`../code/checks.py`):

- **The feasibility example** (Euclidean geometry section). At
  $a = b = c = 2/3$: $a + b + c = 2$, the triangle inequalities hold,
  $2^{6a} = 2^4 = 16$, so $\phi(T) = 48 < 64 = \phi(S)$ (check (iii-a)).
  The flattening computations feeding the example also reproduce: the
  post's printed outputs `64 129` on all three axes are exact
  (check (v), exact rational Gaussian elimination). The arithmetic
  **STANDS-AS-ARITHMETIC-ONLY**: the conclusion $S \not\lesssim T$
  follows only if a spectral point with those wire prices exists, which
  is the geometrization premise (Gap G1), not the arithmetic.
- **The AM–HM step** ($\omega \le 9/4$ section).
  $(\sum 1/a)^{-1} \le (a+b+c)/9$ is the correct AM–HM inequality, and
  $s - (\sum 1/a)^{-1} \ge 8s/9$ follows; at $a=b=c=3/8$ the constraint
  is tight ($s - (\sum 1/a)^{-1} = 1$) and $2s = 9/4$ (check (iii-b)).
  So *if* the tripod inequality held for all $\phi \in \Delta_3$, the
  bound $\omega \le 9/4$ would follow from this algebra.
  **STANDS-AS-ARITHMETIC-ONLY** — the failure is upstream (Gaps G3, G4).
- **The Goemans–Williamson $K_3$ computation.** Unit vectors at
  $120^\circ$: $\|u_i - u_j\|^2 = 2 - 2\cos 120^\circ = 3$ (with
  $\cos 120^\circ = -1/2$ *supplied*), per-edge contribution $3/4$,
  total $3 \cdot 3/4 = 9/4$ (check (iv)). Correct as the value of the
  GW relaxation on $K_3$. **STANDS-AS-ARITHMETIC-ONLY**: it is a max-cut
  relaxation value, not a value of $\omega$; the post itself concedes
  "this isn't a proof in any sense", and the claimed correspondence
  with the tripod optimum is a numerical coincidence of two $9/4$s
  unless the (unproven) theory connecting them is supplied.
- Minor arithmetic that also checks: $\phi(D_k(r)) = r$ from additivity
  and normalization (used in the $\omega$ normalization step);
  $D_J(64) = D_J(2)^{\otimes 6}$; the sunflower section's
  $1 + 3 \cdot 64^{2/3} = 49$.

## 3. The load-bearing gaps

### G1. The Euclidean geometrization theorem is asserted, not proved — and not stated precisely enough to check

The claim (Euclidean geometry section): for *any* placement of distinct
points $x_i \in \mathbb{R}^p$ there is a spectral point $\phi$ and
$\gamma > 0$ with $H_\phi(D_{\{i,j\}}(2)) = \|x_i - x_j\|_2$, and
moreover $w_\phi(J) = W(J)$, the "normalized mean width" of the convex
hull of the points in $J$; for three axes, $w_\phi(\{A,B,C\})$ is the
half-perimeter.

This is the single most load-bearing assertion in the post: both worked
applications of the "new" theory (the $S \not\lesssim T$ separation and,
through the sunflower section, the $q^{2/3}$ prices) use it. In the post
it has: no proof, no proof sketch, and no citation other than the
unavailable [2]. It is also not stated with theorem-grade precision:
"normalized mean width" is never defined (the standard mean width of a
planar convex body is perimeter$/\pi$, by Cauchy's surface-area
formula; what normalization makes it equal to the half-perimeter, and
whether that same normalization is consistent across all subsets $J$
and all $k$ simultaneously, is exactly the content a real statement
would have to fix). As stated it is **NOT-CHECKABLE-AS-STATED**; as
used, it is **UNSUPPORTED**.

### G2. The CAT(0) embedding is asserted likewise

"The key result from OpenAI here is that this metric space can be
embedded into a CAT(0) space." No proof, no citation beyond the
unavailable sources, and no statement of which metrics arise. Read
literally — for the metric arising from an *arbitrary* spectral point —
it is a strong claim about all such metrics; the post gives no reason
to believe the wire-price metrics are CAT(0)-embeddable, and the
subsequent argument only ever uses the tripod (tree) case for three
points, which needs no CAT(0) theory: any three-point (pseudo)metric
space is a tripod, by the post's own formulas for $a, b, c$ (which are
correct). **UNSUPPORTED**, and stronger than the argument needs.

### G3. "$M(2)$ is the Kronecker product of three binary wires" is false as stated

The $\omega = 9/4$ section begins: "$M(2)$ is actually the Kronecker
product of three binary wires: $M(2) = D_{\{A,B\}}(2) \otimes
D_{\{B,C\}}(2) \otimes D_{\{A,C\}}(2)$", and concludes
$H_\phi(M(2)) = d(A,B) + d(B,C) + d(A,C)$, "the perimeter".

Read with the post's own conventions — the entrywise Kronecker product
of its Basics section, composite index $(i, i')$ flattened row-major
exactly as in `np.kron` and in the post's `M(n)` constructor — the
identity is false. *Recomputed* (check (vi)) and *proved in Lean*
(`wire_product_ne_M2`): the wire product $W$ differs from $M(2)$ in
12 of 64 entries; e.g. $W[2][2][0] = 1$ but $M(2)[2][2][0] = 0$, and
$W[1][2][0] = 0$ but $M(2)[1][2][0] = 1$. **FAILS** as stated.

What is true instead is also *recomputed* and *proved* (check (vi-b–d),
Lean `wire_perm`): $W[a][b][c] = M(2)[\sigma a][b][\sigma c]$ for all
entries, where $\sigma$ swaps the two halves of a flattened pair index
($\sigma(2x + y) = 2y + x$), applied in axes $A$ and $C$ only. Of the 8
within-axis bit-swap combinations exactly one — this one — repairs the
identity; of all $24^3$ within-axis value permutations exactly 8 do,
and the identity permutation is not among them. So $W$ is a within-axis
permutation of $M(2)$, and since spectral points are invariant under
within-axis permutations (a permutation is a restriction with a
permutation inverse; monotonicity both ways gives equality of
$\phi$-values), the perimeter formula for $H_\phi(M(2))$ *could* be
repaired. But the post does not state the permutation, does not invoke
the invariance, and its one related remark — "we identify tensors that
differ only by a permutation of their coordinates within each dimension,
since such permutations do not affect tensor rank" — is made in the
Basics section about rank, is never invoked at the identity, and in any
case licenses identifying the tensors, not silently transferring a
price computation across the identification. As written, the first step
of the $\omega$ argument does not hold; the repair exists but is not in
the post. Disposition: **FAILS** (the identity), with the repair
recorded as this package's own completed work, not the post's.

### G4. The tripod principle is asserted, with its provenance waved at

The inequality
$H_\phi(D_{\{A,B,C\}}(2)) \ge a + b + c - (1/a + 1/b + 1/c)^{-1}$,
claimed for all $\phi \in \Delta_3$, is introduced as something "OpenAI
uses [the CAT(0) structure], combined with some additional results from
polynomial multiplication, to establish". No proof, no statement of the
polynomial-multiplication results, no checkable citation. This
inequality is the entire content of the upper-bound argument: with it,
§2's algebra gives $\omega \le 9/4$; without it, nothing in the post
bounds any spectral point's value on $M(2)$ beyond the classical theory.
**UNSUPPORTED.**

### G5. Tightness — $\omega \ge 9/4$ — is an appeal to an argument that is not given

The final step of the $\omega$ section, in full: "OpenAI then shows via
contradiction that this relaxation is actually tight, i.e., there
really is a spectral point $\phi \in \Delta_3$ that achieves
$a = b = c = 3/8$. Since any dual feasible point gives a lower bound on
the primal, this shows that $\omega \geq 9/4$, and hence
$\omega = 9/4$."

The contradiction argument is not given, sketched, or reduced to a
checkable statement; the existence of the achieving spectral point is
precisely what needs proof (a single $\phi \in \Delta_3$ with
$\phi(M(2)) = 2^{9/4}$). Nothing else in the post bears on the lower
bound. **UNSUPPORTED** — and note that even granting G1–G4, the post
would establish at most $\omega \le 9/4$; the equality in its section
title rests entirely on this paragraph.

### G6. The duality directions in the $\omega \le 9/4$ section are muddled

The post writes: "Since the primal problem (computing rank) is a
minimization problem, by weak duality, dual feasible solutions provide
lower bounds. However, by strong duality, an upper bound on the optimum
of the dual also provides an upper bound on the optimum of the primal."
And later: "we essentially constructed a relaxation of the dual problem,
which gave us an upper bound on its optimum, and therefore an upper
bound on the primal (the rank)."

The correct directions, for the pair (primal: minimize $\widetilde R(T)$;
dual: maximize $\phi(T)$ over $\Delta_k$):

- *Weak duality:* every dual feasible $\phi$ gives
  $\phi(T) \le \widetilde R(T)$ — a **lower bound on the primal optimum**,
  equivalently dual optimum $\le$ primal optimum. An upper bound on the
  dual optimum therefore implies, by weak duality alone, *nothing*
  about an upper bound on the primal optimum.
- The transfer the argument needs is *strong* duality — here, Strassen's
  theorem itself, which says the two optima are equal
  ($\max_\phi \phi(T) = \widetilde R(T)$). Only through that equality
  does bounding every $\phi$ above bound $\widetilde R$ above.
- The tripod step is also mislabelled: the tripod inequality is used as
  a *necessary condition on all true spectral points*, so maximizing the
  objective over the (larger) set of tripod-feasible parameters gives
  an upper bound on the dual optimum. That is the opposite construction
  from "a relaxation of the dual problem" in the usual sense: relaxing
  the dual's feasible set raises its optimum and yields weaker *lower*
  bounds on the primal, never an upper bound on the primal.

The underlying strategy (bound all $\phi$ via a necessary condition,
then invoke Strassen duality) is coherent; the post's stated reasons
for why the bound transfers are not. **FAILS** as an explanation; the
strategy it gestures at is recorded here in corrected form.

### G7. The headline applications are not established — two are not even stated checkably

- **Sunflower conjecture.** The section does contain a real sketch for
  a special case: the $k$-partite, 3-petal version, where a
  geometrization-supplied spectral point (G1) with
  $\phi(D_{\{A,B\}}(q)) = q^{2/3}$ would give $\phi(T) \le 1 + 3q^{2/3}$
  and hence rule out sunflower-free families of size
  $> (1 + 3q^{2/3})^k$ (at $q = 64$: $49^k$, arithmetic *recomputed*).
  But: (i) it rests on G1, including for dimension-$q$ wires, where the
  post's geometrization statement only pins down dimension-2 wires and
  $D_J(2)$ joint prices — the extension to $\phi(D_J(q)) = q^{2/3}$ for
  general $q$ is asserted, not derived (the powering argument in the
  post covers $q$ a power of 2); (ii) two steps are asserted without
  argument ("the minus signs do not affect $\phi$"; subadditivity under
  entrywise sums via $X + Y \preceq X \oplus Y$ — both are repairable
  in principle, neither is argued); (iii) the bound obtained depends on
  the alphabet size $q$, and the post itself concedes the full
  conjecture "requires a bound independent of the alphabet size, which
  OpenAI obtains using more sophisticated tensor constructions and
  pricing arguments" — which are not in the post. So even the sketch's
  conclusion is a bound for a restricted problem, conditional on G1.
  **UNSUPPORTED** as a resolution of the sunflower conjecture.
- **VP vs VNP.** The Overview lists VP vs VNP among the problems the
  theory "has been used to solve", citing [7][8]. **There is no VP vs
  VNP section in the post at all** — no tensor encoding, no statement,
  no sketch. There is nothing to check. **NOT-CHECKABLE-AS-STATED**
  (the claim exists only as a headline plus two unavailable references).
- **Riemann hypothesis.** The section states the hypothesis correctly,
  names an extension ("arithmetic tensor geometry", [3][9]), and then
  says, in the post's own words: "I won't go into the details here, as
  the number theory gets quite heavy." What follows is three sentences
  of analogy (encode a counterexample, clash of bounds, contradiction).
  No tensor is defined, no certificate is exhibited, no bound is
  stated. There is no checkable mathematical content.
  **NOT-CHECKABLE-AS-STATED.**

## 4. Summary

The post is a competent exposition of Strassen's asymptotic spectrum
theory and of LP/conic duality, and its local arithmetic is accurate
everywhere this package recomputed it. Its novel content is carried by
four steps: the geometrization theorem (G1, imprecise and unproved),
the wire identity (G3, false as stated, repairable by a permutation the
post does not give), the tripod inequality (G4, unproved), and the
tightness argument (G5, absent). The $\omega \le 9/4$ bound needs G3+G4
(and strong duality used as in G6, not as written); the equality
$\omega = 9/4$ needs G5 as well; the sunflower claim needs G1 plus
machinery the post defers; the VP vs VNP and Riemann hypothesis claims
have no checkable content in the post at all. What this package adds of
its own is deliberately finite: the standard finite core (Strassen's
decomposition, rank lower bounds by entry arguments, submultiplicativity)
proved in Lean core, and the exact entry-level settlement of the wire
identity — $W \ne M(2)$, with the unique bit-swap repair identified and
proved. Nothing here touches the truth of $\omega = 9/4$ either way; it
settles what the post, as written, does and does not establish.

## Addendum (2026-12-26, later the same day): the primary sources

The review above assesses the post as written, and its findings about
the post stand unchanged. Under the extended commission the cited
repository `github.com/openai/math` was then fetched and inventoried
(`docs/openai_math_assessment.md`; ledger C-23, A-21). The eight
cited preprints exist; the geometrization premise is stated precisely
as Theorem 1.1 of the Euclidean-geometry preprint, and the
nine-fourths preprint states `ω_F = 9/4` as its Theorem 1.1 via a
strict-saving argument. Two corrections to this review's framing
follow: G1's "no real citation" should read "no citation checkable
from the post; the cited preprint does state the theorem"; G5's
"argument not given" should read "not given in the post; a ~62k-word
argument exists in the preprint, unverified here, with its
hypothesis structure recorded in the assessment". No gap G1–G7 is
closed by this: the premises now have exact addresses, and their
proofs remain unverified — which is precisely obligation O-1.
