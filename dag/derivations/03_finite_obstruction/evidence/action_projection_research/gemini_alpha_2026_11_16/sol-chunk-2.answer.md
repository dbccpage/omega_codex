## Chunk 2 review — provisional pending Astra’s full-document review

**Bottom line:** The germane addition is an operational communication test layered onto the existing Bell/capacity comparisons: an explicit tree random-access protocol, its performance formula, and a rational sufficient certificate of IC violation. It is **not** a new derivation of the quantum bound, Born readout, tensor composition, or capacity conservation. The construction is already present in the supplied Alpha Result 003 and credits Pawłowski et al.; world novelty is not established.

I have inspected only the supplied material. I did not execute code, check proofs, authenticate receipts, or search the cited literature.

### Equation-image limitation

**All equation-image formulas in L56–L88 are unreadable in this rendering.** In particular, I cannot independently read the principal displays `image83`, `image86`, `image91`, `image101`, `image105`, or the formula cells of L67–L75. The mathematics below uses the **separately supplied, legible Alpha text**, not a guessed transcription of those images. Agreement between that text and Gemini’s images remains unverified.

## 1. Mathematical assessment

### A. Tree protocol and exact performance: sound written argument, conditional on resource independence

L56–L59 describe the depth-\(n\) protocol. Alpha supplies
\[
N=2^n,\qquad B=2^n-1,\qquad m=1,
\]
and the node identity
\[
(L\oplus\alpha)\oplus\beta
=\begin{cases}L,&y=0,\\R,&y=1,\end{cases}\oplus\varepsilon.
\]

The resulting path identity
\[
G=D_K\oplus\varepsilon_1\oplus\cdots\oplus\varepsilon_n
\]
is correct under the stated setup. The substantive probabilistic premise is **independent resource copies**, not merely identical single-box marginals. For each fresh isotropic box, the parity error has bias \(c\), independently of its inputs and Alice’s uniform output. This supports the adaptive bottom-up encoding argument and gives
\[
P_n=\frac{1+c^n}{2}.
\]

Because the resulting error is independent of the requested uniform data bit, the channel is genuinely binary symmetric, giving the **exact** information expression
\[
I_n=2^n\!\left[1-h_2\!\left(\frac{1+c^n}{2}\right)\right].
\]

This is stronger than a generic success-probability/Fano lower bound, but the independent additive-noise argument justifies that strength here.

**Classification:** conditional mathematical theorem, with a credible written proof; no supplied owning repository theorem establishes this probabilistic result. Alpha’s statement that its appendix contains a general Lean decoding proof is not itself inspection of that proof, and decoding alone would not establish the probability or entropy formula.

L59’s safeguard is important: one experiment yields one requested guess. A probability space for the actual protocol transcript is not a positive joint distribution for four setting-independent local outcomes of one Bell box.

### B. Entropy estimate and finite violating depth: correct

For L60–L62, Alpha defines
\[
f(t)=1-h_2((1+t)/2)
=\frac1{\ln2}\sum_{k\ge1}\frac{t^{2k}}{(2k)(2k-1)}.
\]
The stated bounds
\[
\frac{t^2}{2\ln2}\le f(t)\le t^2,\qquad 0\le t\le1,
\]
are correct. The upper bound uses nonnegative coefficients and the endpoint sum \(\sum_k[(2k)(2k-1)]^{-1}=\ln2\). Endpoint continuity must be retained when deriving the series by integration.

The rational logarithm estimate is also valid:
\[
\ln2<\frac23+\frac{2/81}{1-1/9}=\frac{25}{36}.
\]
Thus, with \(r=2c^2\),
\[
\frac{18}{25}r^n\le I_n\le r^n.
\]

For \(r=1+\delta>1\), choosing
\[
n=\lfloor1/\delta\rfloor+1
\]
gives \(n\delta>1\), hence \(r^n\ge1+n\delta>2\). This is a valid **sufficient**, not optimal, resource bound.

At \(c=3/4,n=3\), the elementary certificate checks algebraically:
\[
P_3=\frac{91}{128},\qquad
I_3\ge\frac{18}{25}\left(\frac98\right)^3
=\frac{6561}{6400}>1.
\]
The stated resource counts—eight data bits, seven boxes, one transmitted bit—follow.

The narrower interval \(1.059942<I_3<1.059943\), attributed to 24-term rational bounds in L62, is a **finite numerical-certificate claim**. Its certificate and replay are not supplied here. The simpler displayed lower bound already establishes violation without relying on that interval.

### C. Tree passing and all-task IC are different claims

For \(2c^2\le1\), \(I_n\le(2c^2)^n\le1\) proves that **these trees** do not violate IC. It does not establish all-task IC.

The additional quantum argument in L62 and L81 is appropriately conditional. Its required imports include quantum realization, independent tensor copies, implementable local instruments, Born probabilities, and quantum entropy inequalities. In
\[
\sum_i I(D_i:G\mid K=i)
\le\sum_i I(D_i:MQ)
\le I(D:MQ)
\le H(M)\le1,
\]
the middle comparison uses independence of the data bits; the communication bound uses \(I(D:Q)=0\), the classical nature of \(M\), and quantum information inequalities. The requested index must remain independent of the inputs and prior resources, with Bob’s index-dependent processing deferred.

**Classification:** all-task quantum sufficiency is a conditional theorem, not a consequence of the tree calculation alone. The endpoint additionally requires the declared positive embedding of \(\mathbb Q(\sqrt2)\).

Likewise, the unresolved “heterogeneous resource closure” in L84 should mean arbitrary separately tested resources. Joint use of independently prepared quantum-realizable resources is already covered by the stated quantum imports.

## 2. Exact overlaps with current repository work

The reference point is Omega’s supplied base commit `00bf1c089ed52576bce8cdb9d73acad1b8951fc0`, together with the explicitly uncommitted DER-9161 slice, and the supplied TFQM working-tree snapshots at HEAD `e45ed2e133920aa3790af8c5e072ee9829898490`. These identities do not authenticate build claims.

### Existing quadratic bound and explicit Bell violation

The threshold comparison in L62–L75 must not be presented as a newly obtained repository result:

- **DER-84**, module `OmegaCodex.Recovery`, already contains  
  `chsh_sq_le_eight_of_bitClause`,  
  `bit_clause_of_law`, and  
  `chsh_sq_le_eight_of_law`.
- The rationally scaled interface is already present as  
  `bit_clause_scaled_of_law` and  
  `chsh_sq_le_eight_scaled_of_law`.  
  This matters: the unscaled integer specialization cannot exhibit a CHSH value strictly between \(2\) and \(2\sqrt2\).
- **DER-85**, module `OmegaCodex.Bridge`, already supplies  
  `rational_chsh_example_scaled`, with correlators \((7,7,7,-7)/10\) and CHSH \(14/5\).
- **TFQ-2621**, DAG ID `FQ-CHSH-NORM-ADMISSION-COMPARISON`, module `CHSHNormAdmission`, already contains  
  `chsh_sq_le_eight`, `chsh_le_two_sqrt_two`,  
  `reconstructed_polarization`, and `l2_attainment`.

These results do **not** prove IC. They establish substantial prior overlap in the quadratic bound, polarization, and explicit nonlocal comparison models. Conversely, IC’s Shannon-information sum is not definitionally the same object as `Recovery.BitClause`.

### Benchmark-table reconstruction columns

For L63–L75:

- **DER-9159**, `WitnessedDifference.SignedBellReconstruction.isotropic_positive_iff`, already establishes the positive-joint threshold.  
  `isotropic_minimum` establishes the minimum total negative mass \(\max(0,c-1/2)\).
- A canonical lift’s smallest cell weight must not be conflated with that optimized total negative mass.
- **DER-9161**, module `WitnessedDifference.BellFragmentBoundary`, supplies  
  `first_fragment_interval`, `second_fragment_interval`,  
  `common_boundary_iff`, `common_boundary_iff_positive_joint`, and  
  `separate_feasibility_loses_compatibility`.

DER-9161 is the authorized **in-progress, uncommitted** slice, not an already merged theorem. Its five-declaration and 502/27-check status is supplied evidence, not something I independently replayed.

### Capacity and readout boundaries

L77 and L84 correctly refrain from deriving capacity conservation from IC. But a blanket claim that Recovery contains no derivation of the law would be wrong:

- **DER-84:** `OmegaCodex.Recovery.law_of_upper_half` derives it from `UpperHalf` and `Doubling`.
- **DER-85:** `OmegaCodex.Bridge.quadCapacity_conserves` constructs a concrete model; `pairing_from_law` gives the conditional polarized pairing.
- **DER-9203:** `WitnessedDifference.ResolvedRepairCapacity.resolved_capacity_conserves` constructs capacity from separately resolved minima using a **supplied sum-of-squares rule**.
- **DER-9202:** `WitnessedDifference.SectorCapacity.repair_cost_squared_fails_capacity_conservation` rejects squaring the scalar total repair minimum as a general replacement.

The unestablished point is selection or upstream justification of the relevant premises—not absence of every construction. **OWE-15, IMG-03, and OWE-05 remain open.**

## 3. Counterexamples, qualifications, and unsupported claims

**Closure does not select quantum behavior.** L88 is correct: PR has rational probabilities \(0,1/2\), is non-signalling, and is already admitted. An extensive closure cannot remove it. With PR,
\[
x=D_0\oplus D_1,\quad y=K,\quad M=D_0\oplus\alpha
\]
gives \(G=D_K\), hence information sum \(2>1\). This is a concrete counterexample to “the admitted no-communication closure already implies IC.”

**Clock holonomy supplies no missing selection.** The fixed clock has \(h=-1\) in Results 001–003 and \(+1\) under Response 002B’s reversed orientation. Either orientation can coexist with PR or \(p_{3/5}\). Nonzero holonomy therefore neither excludes PR nor implies quantum behavior.

**Rational closure needs a coefficient qualification.** If “convex mixtures” in L88 means arbitrary real mixing while the family is claimed to remain rational, that claim fails: mixing PR and white noise with irrational weight \(t\) yields a cell \((1+t)/4\). Alpha explicitly restricts the rational family to rational mixtures; the short synthesis should preserve that restriction or enlarge the coefficient domain.

**External claim not established here.** L77’s arXiv `2610.06604` attribution and ResearchGate reference have no supplied proof, source body, or authenticated receipt. I cannot verify their existence, exact scope, or asserted multi-copy IC conclusion. They should remain attributed, unverified literature claims—not load-bearing theorem evidence.

## 4. At most two small formalization candidates

Subject to checking Alpha’s missing appendix first:

1. **Finite independent-parity performance lemma:** prove that independent binary errors with biases \(c_j\) have parity bias \(\prod_j c_j\). This isolates the probabilistic step beyond the reportedly existing decoder theorem, without introducing entropy.

2. **Rational sufficient-depth certificate:** formalize \(r>1,\ n(r-1)>1\Rightarrow18r^n>25\), together with the \(r=9/8,n=3\) certificate. Keep its connection to Shannon IC explicitly conditional on the analytic entropy bound.

**Provisional disposition:** retain the finite IC witness as a useful, explicitly priced operational extension; mark its general argument as written mathematics and its narrow numerical interval as unverified certificate evidence. Treat the benchmark reconstruction columns and quadratic-bound comparisons as substantial existing overlap. None closes the foundational admissions or establishes a physical law.