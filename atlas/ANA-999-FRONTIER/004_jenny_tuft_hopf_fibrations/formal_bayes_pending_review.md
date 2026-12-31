# Lean and Bayesian appendices: source review

Scope: PDF 226:23 through 233:30, including all five displayed Lean kernels and sections C.1-C.9. All eight pages were rendered and inspected. The bibliography starts at 233:31 and is not substantively audited in this pass; entries on pp.234-235 were only read to locate references. The source PDF and raw transcription are unchanged. The provisional ledger now maps all scientific/code fragments in this segment; the accompanying mapping pass updates the source-preserving graph. Semantic atomic completeness remains open.

This review separates the author's conditional Lean statements, the physical interpretations attached to them, and the numerical Bayesian calculation. The reconstructed source is `lean4/GaugeAuthorForcingCore.lean`; the independent checks are `lean4/GaugeFormalBayesChecks.lean`. Neither certifies the full physical theory.

## 1. What the Lean replay establishes

At 226:24-33 the manuscript reports a self-contained Lean 4.32.2 file, zero errors and no unfinished proofs. The displayed code, after the transcription normalizations below, compiles without external library imports on the installed Lean 4.35.0. Its six quoted axiom reports match: four use no axioms, the product witness uses propext, and the integer second-difference identity uses propext and Quot.sound. Four additional declarations were also audited, for ten in total.

This is positive evidence for the displayed conditional kernels. It is not a replay of the author's original file bytes or of Lean 4.32.2, which is not installed here. No author-supplied source hash, build log or repository commit accompanies the PDF. The reconstruction restores indentation, normalizes curly primes to identifier apostrophes, removes manuscript line numbers and the displayed header commentary, and explicitly restores inferred missing symbols in the product and existential statements. The `prodRing` result type is clipped at the right edge on p.228 and is reconstructed from the declaration and its fields. Page 230 also has clipped long comment/proof lines. These are recorded reconstruction decisions, not silent evidence that the PDF is executable as printed.

The rendered p.229 itself lacks visible inequality, existential and conjunction symbols in the product theorem statement; the absence is not just a defect in extracted text. The witnesses and proof branches make the intended statement clear. Publish a UTF-8 source artifact and pin its compiler version and hash. This is a local reproducibility repair; it does not require changing the valid conditional mathematics.

Axiom auditing reports global logical dependencies, not whether theorem parameters have been established for a physical interpretation. For example, a proof of `P → P` does not establish P. This distinction follows Lean's treatment of propositions as function types and its transitive axiom report. Sources: [Lean propositions and proofs](https://lean-lang.org/theorem_proving_in_lean4/Propositions-and-Proofs/), [Lean proof validation](https://lean-lang.org/doc/reference/latest/ValidatingProofs/).

## 2. Holonomy: a correct implication with a deliberately weak abstraction

At 227:25-228:3, `HolonomySetup` supplies three arbitrary types, a distinguished phase, a predicate `Chi`, and the hypothesis that every charge satisfies that predicate at the distinguished phase. There is no group, character homomorphism, loop composition, continuity, connection, charge unit or discrete lattice in this type.

The proof is correct: trivial phases on every loop imply that every charge is admissible; consequently one inadmissible charge rules out universally trivial phases. The hypothesis is merely that the admissible set is proper. It does not assert discreteness or quantization and does not prove the converse.

The independent module instantiates the exact source structure with real charges, Boolean phases, one loop, and `Chi q phase := phase = false ∨ 0 ≤ q`. At phase true, admissibility is exactly the whole nonnegative half-line. The charge -1 is excluded, so the author's theorem applies, while every positive real charge remains admissible. This is a countermodel to reading the abstract hypotheses as a discrete-charge condition; it is not a physical holonomy representation or a counterexample to the valid implication.

Repair price: retain this logical kernel, then construct the actual circle/group character model, state which characters are well-defined, and prove the physical charge restriction independently. Earlier charge-phase-descent checks remain relevant; changing a theorem's name does not supply these bridges.

## 3. Ring splitting is not bundle factorization

At 228:7-229:28, the minimal algebraic identities suffice for both stated results: an idempotent in a structure without zero divisors is zero or one, and a product of two nontrivial such ring structures has zero divisors. The reconstruction checks the proofs. No cohomology computation appears in the module.

The final sentence of the comment at 229:10-12 moves from “no ring splitting” to “no bundle factorization.” That implication is not the theorem's conclusion. A product of bases is generally related to a tensor-product cohomology construction under appropriate Künneth assumptions, not to the direct product of rings used by this witness. A factorization of a principal product-group bundle over one fixed base is yet another construction. The earlier foundation review explains the component-cocycle and fiber-product argument; this appendix does not discharge that obligation.

Repair price: keep the checked ring fact, supply the actual cohomology-ring identification, specify the proposed notion of factorization, and prove the bridge appropriate to that notion. Do not label the direct-product zero-divisor witness a proof of physical inseparability.

## 4. Classification is assumed; physical completeness is not proved

At 229:32-230:36, `HoCat` has arbitrary objects and maps, identities and composition. Category laws are not fields, and the proof indeed does not need them. `BundleFunctor` adds pullback identities. `Classifies` supplies a universal element, a classification function and both inverse laws. Those assumptions already assert a bijective classification.

The `classifying_unique` proof correctly constructs inverse maps between two objects satisfying this same classification property. `U1_forcing` at 230:38-46 is an application of that result to two supplied instances. Calling an arbitrary object `CPinf` does not define complex projective topology; calling a hypothesis `hMilnor` does not prove its specialization. The appropriate actual classification theorem, admissible category, bundle construction and functorial identifications remain imports. Homotopy-equivalent classifying objects do not thereby come with a chosen metric, connection, curvature, action or particle spectrum.

The “completeness itself” theorem at 230:50-231:8 is exactly the witness `h.classify b` and the assumed equation `h.pull_classify b`. It correctly proves existence from that assumption. It does not derive the assumption, identify every physical field with an element of `F.Bun X`, or classify connections and matter configurations. The source comments explicitly interpret `Bun X` as principal-bundle isomorphism classes, which is less information than a bundle equipped with a specified connection and fields.

The independent module constructs a one-object, one-map, one-bundle model satisfying the exact source structures. It also checks that forgetting a Boolean field label from a pair is non-injective. These are tests of the abstraction's expressive limits, not purported physical models. A separate Boolean-to-unit example shows that surjectivity alone cannot justify the uniqueness law assumed by `Classifies`.

Repair price: label representability/completeness as supplied until proved in the intended category; distinguish surjectivity from unique classification; define the map from physical configurations to the classified mathematical data and account for information it forgets. The code's use of a named external mathematical hypothesis is legitimate. The unsupported step is promoting this conditional theorem to an unconditional physical forcing result.

## 5. The second-difference identity is correct, but its physical scope is limited

At 231:18-28, the integer identity at indices 1, 2 and 3 is correct. It removes an affine function from that one second difference. The application to logarithmic spectra and arbitrary normalizations needs real parameters and arbitrary indices/spacing. The independent module proves the corresponding real identity for `f : ℝ → ℝ`, arbitrary center x and spacing h by ring algebra.

That extension is a small mathematical repair. Neither version proves that a physical scale is gauge, determines an absolute normalization, fixes a spectral coefficient, or licenses comparing differently normalized physical quantities. The source's assertion that the absolute-scale question is “resolved” is stronger than this identity.

## 6. Bayesian inputs are not an auditable data set

The Bayes formula at 231:35-39 is the usual binary-hypothesis identity when its probabilities or likelihood densities are defined consistently. The prior 10^-6 is a supplied choice; no sampled population of theories or empirical base-rate calculation justifies its exact value here. A generic alternative must be specified before its likelihood can be evaluated. “The theory is correct” is not by itself a data-generating model.

At 232:4-34 the appendix repeats that every input is fixed by integer topology, with no measured scale or tuning. The numerical appendix explicitly supplied v = 246220 MeV and conversion constants. The earlier replay and independent alpha bound also contradict universal precision agreement. Integer-valued choices do not by themselves remove selection freedom: choosing among discrete constructions can still depend on data. No preregistered prediction ledger or selection audit is supplied. This review does not claim to have established the historical presence of post-hoc tuning.

The seven listed category counts are 6 + 3 + 6 + 4 + 1 + 1 + 1 = 22, not 30. Both facts are checked in Lean. Eight additional constraints, if intended, must be named and justified rather than silently counted.

There is no thirty-row residual table, complete covariance matrix, observational definition for each composite constraint, or demonstration of independence. Exact SI defining constants do not supply independent noisy Gaussian tests; a measured scale used as input is not an independent prediction of itself. A theoretical helicity/group identification also needs an observational likelihood before it can receive a Gaussian residual. Ratios can share measurements and correlations. Aggregation alone does not prove independence.

The mean residual 0.10 ± 0.03 is not reproducible from the appendix. Signed mean, mean absolute residual and root-mean-square residual are different statistics; the text does not provide the vector needed to distinguish them. The earlier formula replay already gives large conditional discrepancies for alpha and charged-lepton masses. These cannot be reconciled with the stated mean by merely counting more unspecified observables.

Repair price: specify a versioned data vector, predicted observables, units and schemes, covariance, model discrepancy, calibration inputs, selection procedure and alternative model. Recompute a conditional evidence calculation only after those ingredients exist. A probability that the full theory is true has not been established.

## 7. The displayed likelihood expression needs a model and corrected algebra

At 232:35-57, the expression is
B = (sigma_alt/sigma_TUFT)^N exp(-sum(r_i^2)/2),
then sum(r_i^2) is replaced by N times the square of the mean.

If r is expressed in experimental-standard-deviation units and the two hypotheses are centered Gaussians with standard deviations 0.1 and 1 in those units, their density ratio contains the exponent
-sum(r_i^2)/(2*0.1^2) + sum(r_i^2)/(2*1^2)
= -(99/2) sum(r_i^2).
The alternative contributes its own exponential term. The independent Lean theorem derives the ratio from Mathlib's existing normalized Gaussian density; it does not introduce a new distribution implementation. If instead r is normalized by sigma_TUFT, the exponent becomes -(1 - sigma_TUFT^2/sigma_alt^2) sum(r_i^2)/2. That is a different definition of r from experimental sigma units and must be stated. A locally flat alternative can motivate another approximation, but it is not the stated Gaussian alternative without further assumptions. The density convention is documented by [NIST's normal distribution reference](https://itl.nist.gov/div898/handbook/eda/section3/eda3661.htm).

Replacing a sum of squares by the square of a mean drops dispersion. Lean checks the general sum-of-squared-deviations identity and the simple residual pair (0, 0.2): its mean is 0.1, but its sum of squares is 0.04 rather than 0.02. Without an RMS definition or a bound on dispersion, the replacement has no justified numerical error bound.

The evaluation 10^30 exp(-0.15) is arithmetically compatible with the displayed assumptions, but those assumptions and the formula have not been established for the data. Taking sigma_TUFT = 0.10 from a small observed residual is also not an independent experimental error model.

## 8. Posterior, category totals and significance

At 233:3-6, use the paper's rounded B = 8.6*10^29 and prior 10^-6 exactly. Then
1 - posterior = 999999 / (86*10^28 + 999999),
which is strictly between 10^-24 and 2*10^-24. Lean proves this and refutes the printed 1.2*10^-17 gap. The stated lower bound 0.99999999999999998 still follows conditionally from those supplied inputs; this arithmetic correction makes the conditional value closer to one. It does not validate the Bayes factor or the physical conclusion.

The illustrative category exponents at 233:7-16 sum to 30.4. If treated as multiplicative independent Bayes contributions, their product is 10^30.4, not the displayed 8.6*10^29. More basically, under the paper's displayed formula with a scale ratio of ten and nonnegative sum of squares, a category of n constraints has B ≤ 10^n. The lepton, quark, boson, gluon and neutrino exponents 4.0, 7.1, 6.3, 3.6 and 2.5 exceed their respective listed counts 3, 6, 4, 1 and 1. The bound and these comparisons are checked in Lean. “Illustrative” permits a schematic example, not using inconsistent contributions as independent numerical evidence for the reported total.

At 233:19-24, a Bayes factor is not intrinsically a Gaussian significance. A conversion requires a specified frequentist statistic, null distribution and tail convention, or a separately defined posterior-tail convention. None is supplied for the 6.6-sigma statement. The caveats about correlations and hidden flexibility are appropriate topics, but aggregation and integer inputs do not prove that either problem has been removed.

The final posterior and near-term-falsifiability claims at 233:25-30 inherit these unresolved inputs and earlier experimental-response gaps. Repair the arithmetic locally, then withdraw the unconditional probability claim until an auditable likelihood analysis exists.

## Continuation

The source mapping records 131 provisional assessments over 321 scientific/code fragments, with 45 layout fragments separately classified, including the p.226 header left between the two partial-page passes. It links all ten reconstructed author declarations and all 22 independent declarations, preserving their scope limits. Eight earlier completeness/statistical assessments now retain their prior versions alongside these appendix findings. Continue the bibliography from 233:31. Earlier introductory and fragment-coverage gaps, physical specialization of the formal results, the fresh Rust dependency build and final source-faithful readable edition remain open. No new numerical implementation was needed for these exact checks.

