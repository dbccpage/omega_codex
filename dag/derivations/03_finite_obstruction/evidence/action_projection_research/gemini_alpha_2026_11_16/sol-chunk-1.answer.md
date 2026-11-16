## Chunk 1 review — provisional pending Astra’s four-chunk synthesis

**Bottom line:** The capacity audit is germane, but mostly reconstructs existing conditional results. Its central caution—quadratic geometry is not selected by primitive comparison alone—survives. However, its account of where the law is obtained is incomplete against the supplied current sources. The universal clock/Bell construction is mathematically meaningful as a **shared completion interface**, not a common mechanism or physical law. **World novelty is not established.**

I reviewed the supplied text and source bodies only. I did not run Lean, validate receipts, execute checks, inspect external callers, or search literature.

### Image and provenance limits

The supplied rendering does **not** expose legible formulas in **image1–image27 or image29–image54**. I cannot authenticate their contents, including the claimed sum-of-squares identity in **image49**. **Image28** has legible high-level headings, but its fine-print formulas and identifiers are not reliably readable. Below, mathematical checks use the separately supplied Alpha text, current source bodies, and the readable equation at **L47**, not guessed image contents.

The document’s historical commits [L3–4, L22] must also be distinguished from the current Omega crosswalk at `00bf1c089ed52576bce8cdb9d73acad1b8951fc0` and the supplied TFQ working-tree snapshots. Those snapshots are source evidence, not evidence of a fresh build.

## 1. Capacity route: substantial overlap, with important corrections

### What is already present

The main consequences claimed at **L4, L30–31, L40** overlap directly with **DER-84**, module **`OmegaCodex.Recovery`**:

- `pol_symm`, `pol_add_left`, `pol_add_right`, `pol_smul_left`, `pol_smul_right`, `pol_self`;
- `independent_iff_pol_zero`, `reciprocity_of_law`;
- `bit_clause_scaled_of_law`;
- `chsh_sq_le_eight_scaled_of_bitClause`;
- `chsh_sq_le_eight_scaled_of_law`.

These are not new Gemini results.

The hypotheses matter. Pairing additivity follows from `CapacityConservation`; the defined independence/reciprocity result additionally assumes **`Nonneg cap`**. The CHSH route additionally supplies additive/subtractive probes, **global** bounds \(f(w)^2,g(w)^2\leq\operatorname{cap}(w)\), and capacities of the selected stagings bounded by \(d^2\). It is inaccurate to summarize the full result as “capacity conservation alone implies the observed CHSH ceiling.”

For interpreting the scaled theorem as rational correlations, require \(d\ne0\), conventionally \(d>0\). The integer polynomial theorem itself does not perform that interpretation.

### Concrete correction: Recovery does derive the law conditionally

The statement that the law is “not derived inside” Recovery [L30] is overly broad. The supplied body contains:

**`OmegaCodex.Recovery.law_of_upper_half`**
\[
\texttt{UpperHalf cap}\ \land\ \texttt{Doubling cap}
\Longrightarrow \texttt{CapacityConservation cap}.
\]

Thus a correct account is:

> Recovery proves consequences from the law and also derives the law from two other named structural premises. It does not establish those premises from primitive comparison.

This distinction preserves the open obligation without erasing an existing derivation.

### Concrete correction: Bridge supplies actual models of the law

**DER-85**, module **`OmegaCodex.Bridge`**, contains:

- `quadCapacity_conserves`;
- `quadCapacity_nonneg`;
- `quadCapacity_reciprocity`;
- `gram_capacity_conserves`;
- `gram_pairing_is_polarization`;
- `pairing_from_law`.

Here `quadCapacity_conserves` proves the law for the **defined** sum-of-coordinate-squares capacity, using **`WitnessedDifference.GaussianIntQuantumReadout.parseval_two_point_identity`**, identified by DER-85 with DER-62. This is an actual model construction, not merely an assumed abstract law. It does **not** prove that this capacity is uniquely selected.

The document’s uninspected-file boundary [L22, L28, L35, L42] was a limitation of that reconstruction. It is not a current conclusion that DER-85 and OWE-15 have unknown contents. The supplied **OWE-15**, `WDP-CAPACITY-CONSERVATION-ADMISSION-BRIDGE`, explicitly retains **`capacity_conservation_admission`** as open.

### Current upstream progress omitted by the reconstruction

Two particularly germane current additions refine [L33, L42]:

- **DER-9202**, **`WitnessedDifference.SectorCapacity.finite_sign_invariant_capacity_iff_diagonal`**, characterizes finite integer capacities satisfying the parallelogram law **and independent coordinate-sign invariance** as calibrated diagonal quadratic capacities.
- **DER-9203**, **`WitnessedDifference.ResolvedRepairCapacity.resolved_capacity_conserves`**, constructs such a capacity from separately resolved cycle minima, followed by a **supplied square-and-sum readout**.  
  `resolved_pairing_is_dot_of_signed_charges` identifies its polarization.

DER-9203 therefore supplies a concrete repair-data-to-capacity route. It does **not** derive the choice to square, sector resolution, prices, or physical relevance. **IMG-03 remains IMAGINED**, and OWE-15 remains open.

Accordingly, “the parallelogram admission is the first unestablished premise” [L33] is defensible only **within the declared TFQ norm route**, not as a route-independent account of everything missing from primitive difference.

## 2. TFQ norm route: valid conditional mathematics, not primitive reconstruction

The current **TFQ-2621**, DAG ID **`FQ-CHSH-NORM-ADMISSION-COMPARISON`**, and module **`CHSHNormAdmission`** support the narrow claim at **L29**:

- `dual_sum_difference_bound`;
- `chsh_sq_le_eight`;
- `chsh_le_two_sqrt_two`;
- `reconstructed_polarization`;
- `inner_product_implies_parallelogram`.

The relevant law is for a **supplied real normed vector space**, with supplied bounded linear effects. Mathlib’s existing `InnerProductSpace.ofNorm` supplies the reconstruction; the source expressly disclaims a new reconstruction theorem.

There are two qualifications:

1. **No literal inter-repository adapter is supplied.** A real squared-norm law and Recovery’s integer-valued capacity law have the same algebraic shape, but that does not itself instantiate one theorem in the other. Such a bridge needs an explicit carrier/scalar transfer and compatible probes. The cross-repository arrows [L29–33] should not imply that this adapter was inspected.
2. A general capacity satisfying the parallelogram identity need not define an inner-product norm. **`OmegaCodex.Bridge.indefinite_capacity_conserves`** gives
   \[
   C(x,y)=x^2+4xy+y^2,
   \]
   while `weak_positivity_does_not_give_pairing` records positivity on the two axes and their sum, but negativity on their difference. Even global nonnegativity permits degeneracy unless definiteness is added.

The TFQ norm formulation avoids the second problem because norm positivity is already supplied.

Its exact countermodels are also existing work: **`CHSHNormAdmission.l1_pr_witness`**, `linfty_pr_witness`, and `l1_fails_parallelogram`. They show that bounded linear effects on arbitrary admitted norm geometries do not enforce the quantum ceiling.

## 3. Checking the mathematical mechanisms

### Pointed-cone reflection: sound within its stated category

Using Alpha’s separately supplied Result 001, let
\[
K=A\mathbb Q_+^n,\qquad L=K\cap(-K).
\]
Then \(L\) is the lineality subspace, \(K/L\) is pointed, and
\[
[b]\in K/L\quad\Longleftrightarrow\quad b\in K,
\]
because adding or subtracting an element of \(L\) preserves \(K\).

A positive rational-linear map into a pointed cone kills \(L\), hence factors uniquely through the quotient. This supports the universal construction summarized at **L3**, **for declared finite rational linear lifting problems and positive linear maps**.

For clocks, \(A=[d,-d]\) gives \(K=L=\operatorname{im}d\), so the quotient has zero positive cone and feasibility becomes \([w]=0\). For Bell tables, the marginal image of nonnegative assignment weights is the relevant cone.

This is a useful common mathematical interface. It proves neither identical obstruction classes nor shared physical causation. Arbitrary nonlinear comparison problems are not covered merely by calling them “finite.”

### Bell signed lift: exact overlap, with a necessary caution

Alpha’s \(q_c=(1+cS)/16\), where deterministic CHSH values are \(S=\pm2\), has the asserted positivity threshold \(c\le1/2\). But **negativity of one chosen signed section is not, by itself, proof that every positive extension fails**. The deterministic CHSH bound supplies necessity.

Current **DER-9159**, module **`WitnessedDifference.SignedBellReconstruction`**, already includes:

- `report_section`;
- `isotropic_positive_iff`;
- `isotropic_minimum`;
- `section_negativity_need_not_be_minimal`.

The last theorem is an important counterexample to overreading [L3]: the canonical section for the all-correlations-one report has negative mass \(3/8\), although a positive joint exists. The current repository result is stronger than merely exhibiting a signed lift.

### L46–50: valid bound, but a different sufficient hypothesis

The readable **L47** asserts column bounds
\[
n_{0y}^2+n_{1y}^2\le D^2.
\]
They do imply the CHSH numerator bound \(S_{\rm num}^2\le8D^2\): apply the two-variable square inequality to each column and then to their signed column sums.

However, these column bounds are **not Recovery’s bit clause**. Recovery controls
\[
(n_{00}+n_{10})^2+(n_{01}-n_{11})^2\le4D^2.
\]
The all-agree table, with every entry \(1\) and \(D=1\), satisfies Recovery’s clause but violates both column bounds. Thus the orthogonal-axis/Bessel account [L46–48] is a stronger, separately admitted specialization—not an exact restatement of the current proof.

I cannot check whether **image49** gives the correct polynomial identity.

## 4. Evidence, interpretation, and novelty disposition

- **Theorem-level claims:** The supplied source bodies support the conditional algebraic statements above. Their kernel acceptance was not independently checked here.
- **Bounded computations:** `OmegaCodex.Bridge.conservation_on_grid` covers the declared 625-pair grid. It is not an unrestricted uniqueness theorem. Universal claims such as `quadratic_readout_conserves` are separate quantified statements.
- **Receipt error:** The Bridge digest printed at **L27** is malformed as a SHA-256. The supplied current source digest is  
  `845086c9417948e890d2eafa5f60cd3ac2131daeec5ec7fa229a9ac71b7d195f`.  
  Matching supplied strings is not independent receipt validation.
- **Interpretation:** The cosmological hierarchy and “distinctive feature” assertions [L5] are framing or comparative claims, not consequences of these theorems. **OWE-05** remains open; primitive carrier admissions have not disappeared.
- **Current progress relative to Gemini:** **DER-9161**, `WitnessedDifference.BellFragmentBoundary.common_boundary_iff_positive_joint` and `separate_feasibility_loses_compatibility`, formalizes the Bell fragment boundary. It is the explicitly authorized **uncommitted slice**, not an already merged result. Its reported checks were not replayed here.
- **Deferred:** IC, general boundary composition, and taxonomy claims summarized at L3 require their later chunks.

### Smallest possible new formalization candidate

**One contingent candidate:** formalize the finite-rational pointed-cone reflection lemma, including positivity equivalence and unique factorization. No exact current module/theorem for that universal statement is supplied here. Check remaining chunks and repository coverage before creating it. This would be a possible **new repository artifact**, not established mathematical novelty.

**Provisional disposition:** retain the shared completion calculus and conditional capacity bounds; correct the missing Recovery/Bridge derivations; incorporate DER-9202/9203; reject promotion to uniquely selected Born geometry, primitive physical laws, or a clock–Bell coupling.