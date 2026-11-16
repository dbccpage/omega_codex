## Chunk 3 review — provisional pending Astra’s all-chunk review

**Bottom line.** The germane content is the distinction between signed and positive reconstruction, the shared-boundary Bell-fragment calculation, the ordered-cone formulation, and the countermodel showing that compositional closure does not select quantum behavior. The Bell-fragment mathematics is **already captured by the authorized, uncommitted DER-9161 slice**; it should not become a duplicate formalization proposal. The generic cone and wiring statements may offer additional formalization targets, but their absence from both repositories has not been established.

I reviewed only the supplied material. I did not execute code, check Lean proofs, validate receipts, or search either repository or the literature. Repository comparisons below use the supplied current evidence at base commit `00bf1c089ed52576bce8cdb9d73acad1b8951fc0`, with DER-9161 explicitly uncommitted. **World novelty is not established.**

### Equation-image limitation

The supplied equation-image renders are unreadable in this call. This applies to **all image references in L94–L135**, including the principal formulas `image180`–`image189`, `image209`–`image212`, `image224`–`image227`, `image233`–`image239`, and `image241`–`image261`. I therefore use the separately supplied Alpha text’s explicit TeX below, not a guessed transcription. Image-to-TeX fidelity remains unverified; image-only notation in L135 cannot be certified.

## 1. Composition and probe completeness: sound, but explicitly relative

The Alpha text supplies
\[
R_S=\{b\in\mathbb Q^B:\exists i\in\mathbb Q^I,\ Eb+Fi=e,\ Gb+Hi\ge g\}.
\]
Its relational composition and associativity argument are mathematically sound: both bracketings reduce to the same existential conjunction after renaming private variables. This is a **theorem about the admitted constraint language**, not physical compositional sufficiency [L96–L104].

Important qualifications:

- **Finite coordinates are not finite value carriers.** These systems have finitely many rational variables but generally infinitely many assignments. Alpha expressly acknowledges this; the synthesis’s “finite carriers” language must not obscure it.
- Singleton-probe completeness holds because the relations are subsets of rational boundary assignments and every rational singleton is permitted. Different relations therefore have a permitted distinguishing point.
- “Minimality” means that every summary sufficient for all these feasibility observations must distinguish unequal relations. It establishes neither shortest encoding nor absolute primitive minimality.
- The Behavior/Reconstruction tag prevents semantic conflation only if composition respects its declared typing. A tag alone does not justify an operational interpretation.

The restricted-context example is correct: without constants or value-sensitive constraints, singleton relations \(\{0\}\) and \(\{1\}\) cannot be distinguished by products, permutations, forgetting, and unconstrained caps alone. Conversely, an integer-valued **final** probe does not impose integer-only observational power when rational affine contexts remain: \(u=3b,\ u=1\) detects \(b=1/3\) [L104].

This is useful specification work. No exact generic contextual-equivalence theorem is identified in the supplied repository crosswalk; that is not evidence that neither repository contains one.

## 2. Bell fragmentation: exact overlap with current DER-9161

The supplied Alpha formula
\[
q_\pm(a,b_0,b_1)=
\frac{1+ca(b_0\pm b_1)+rb_0b_1}{8}
\]
does give the stated marginals. For \(0\le c\le1\), checking the two cases \(b_0=b_1\) and \(b_0=-b_1\) gives exactly
\[
r\in[2c-1,1],\qquad r\in[-1,1-2c]
\]
for the respective fragments. Their intersection is nonempty exactly when \(c\le1/2\). At \(c=3/5\), the intervals are \([1/5,1]\) and \([-1,-1/5]\), hence disjoint [L105–L111].

This is the mathematics currently owned by:

- **DER-9161**, module `WitnessedDifference.BellFragmentBoundary`;
- `first_fragment_interval`;
- `second_fragment_interval`;
- `common_boundary_iff`;
- `common_boundary_iff_positive_joint`;
- `separate_feasibility_loses_compatibility`.

The supplied current source uses integer numerator \(t\) and visibility \(p/d\), producing intervals \([2p-d,d]\) and \([-d,d-2p]\). Thus the correspondence is mathematical, not merely verbal. The supplied source SHA-256 is  
`ece58c4dcf81d44656a291e7cea864adec62aae01d48a6041204378e812c84b0`.

**Status matters:** DER-9161 is an authorized in-progress slice, not an already merged theorem. The supplied live report says five declarations were checked, with `propext` and `Quot.sound`, plus 502 fragment comparisons and 27 exact LP baselines. I have not independently validated those reports.

Its dependencies already cover the central obstruction:

- **DER-9160**, `WitnessedDifference.NoisyTriangleMarginals.positive_joint_iff`, supplies the triple-feasibility criterion.
- **DER-9159**, `WitnessedDifference.SignedBellReconstruction.isotropic_positive_iff`, supplies positive four-bit reconstruction exactly when \(2p\le d\).

The interface is a **candidate reconstruction distribution**, not a jointly observed \(B_0B_1\) measurement. Furthermore, full support of the observed pair tables does not imply full support of the chosen triple witnesses. No contradiction follows from the individually feasible fragments having empty shared-boundary gluing.

The empty relation retains infeasibility but cannot identify its cause. Separate origin-labelled certificates are sensible provenance, but their validity still requires checking them against retained inputs [L105–L111].

## 3. Signed reconstruction and the universal quotient: correct distinctions, limited unification

For
\[
K=A\mathbb Q_+^n,\qquad L=K\cap(-K),
\]
the claimed quotient property is sound: \(L\) is the lineality subspace, \(K+L=K\), and
\[
b\in K\iff b+L\in K/L.
\]
A positive linear map into a pointed cone kills \(L\), yielding unique factorization through the vector-space quotient [L128].

This is an **algebraic universal property**, conditional on the supplied ordered-vector-space structure. It does not select a physical cone.

The specializations expose a significant limitation of the proposed unification [L129–L135]:

- For clocks, \(A=[d,-d]\), so \(K=\operatorname{im}d=L\). The quotient cone is \(\{0\}\), and feasibility reduces to ordinary exactness.
- For Bell marginals, the image of nonnegative assignment weights lies in a coordinatewise nonnegative orthant, so \(K\) is already pointed and \(L=0\). Here pointedization performs no quotient collapse: the obstruction remains membership in the positive marginal cone.

Thus this is a common feasibility framework, **not proof that clock and Bell obstructions are identical**.

The rank-nine statement in L135 is consistent with the binary two-setting calculation: normalization, four single moments, and four pair moments supply nine independent linear coordinates. Current source `WitnessedDifference.SignedBellReconstruction.report_section` constructs a signed section after scaling by 16. Together with `binary_cell_from_moments`, this explains why linear compatibility can hold while positive reconstruction fails.

A necessary wording correction: the ordinary cokernel class vanishes **on the compatible Bell family**. The entire marginal-map cokernel need not vanish; in the redundant sixteen-cell codomain, rank nine leaves a seven-dimensional cokernel.

Also, negativity of one selected signed lift is not generally proof that every positive lift fails. Current **DER-9159** explicitly supplies the counterexample `section_negativity_need_not_be_minimal`: the canonical section for the all-correlations-one report has negative mass \(3/8\), while a positive reconstruction exists. The isotropic impossibility claim is valid because the CHSH necessity argument is separately available [L125–L127].

## 4. Closure under wirings: valid with resource independence made explicit

The closure argument for the **full rational non-signalling family**, rather than the isotropic slice, is sound under the stated finite acyclic product-resource assumptions [L113]. A common topological order permits summing one party’s outputs backwards; non-signalling removes dependence on that party’s inputs at each step.

The resource assumption is essential. **Separately non-signalling marginals do not imply a jointly non-signalling resource.** For example, let Alice’s outputs from two nominal resources be
\[
A_1=R,\qquad A_2=R\oplus y,
\]
with \(R\) uniform and Bob’s outputs constant. Each resource marginal is non-signalling, but Alice’s combined parity reveals Bob’s input \(y\). This is a counterexample to any extension based only on marginal non-signalling. It is not a counterexample to the explicitly independent construction in Alpha.

Two further conclusions are correct:

- The isotropic slice is not closed under arbitrary local processing: discard outputs and return \(+1,+1\).
- This maps \(p_0\), with CHSH zero, to a deterministic table with CHSH two. Therefore raw CHSH is not an unrestricted wiring monotone [L113].

The product model containing clock holonomy and PR proves an **underdetermination theorem relative to the admitted operations**. In particular, closure cannot remove a generator already admitted. It does not establish physical admissibility of PR.

The displayed quantum comparison construction also checks out in the supplied TeX: Bob’s effects have determinant \((1-2c^2)/4\), equal to \(7/100\) at \(c=3/5\). Hilbert spaces, tensor composition, and the trace rule are **additional admissions**, not consequences of closure [L113].

## 5. Existing repository boundaries remain intact

The four obstruction combinations establish formal independence **because clock and Bell data may be chosen independently** [L129, L135]. They neither establish physical independence nor manufacture a coupling.

Relevant current boundaries are:

- **TFQ-0600**, `ProjectionObstruction.Factorization.ProjectionFactor.residual_not_coboundary_without_adapter`: a residual cannot be relabelled a cohomological obstruction without an adapter.
- **DER-195**, `WitnessedDifference.RelativeHolonomyBridge.hIntensity_does_not_factor_through_hCost`: a common holonomy datum does not make repair cost carry intensity.
- **DER-9203**, `WitnessedDifference.ResolvedRepairCapacity.resolved_capacity_conserves`: quadratic capacity already follows from separately resolved minima **with supplied sum-of-squares aggregation**. The choice to square is not derived.
- **DER-84**, `OmegaCodex.Recovery.law_of_upper_half`: there is an internal derivation of conservation from UpperHalf and Doubling. “Recovery contains no derivation of the law” would be overly broad.
- **OWE-05** and **IMG-03** remain open; admitting comparison carriers or a Hilbert-space comparison model does not discharge them.

## 6. Status ledger and at most two candidates

**Theorems, as written arguments:** relational associativity, probe-relative completeness, fragment intervals, cone pointedization, and conditional wiring closure.

**Bounded computation:** the reported Rust/LP fixture counts; these do not prove unrestricted physical laws.

**Additional admissions:** rational coordinates and probes, reconstruction interfaces, resource independence, causal wiring rules, Hilbert/trace structure, and IC [L94–L100, L113, L123].

**Interpretation/open questions:** physical-family selection, empirical justification, clock–Bell coupling, and absolute minimality [L130–L131].

Subject to checking both repositories, the two smallest worthwhile new candidates are:

1. **Pointed-cone quotient universal property**, narrowly proving lineality, pointedness, lift equivalence, and positive-map factorization [L128]. No physics attached.
2. **Two-box adaptive wiring closure**, with independent resources and one declared causal order, as a reusable finite-sum kernel toward the general closure argument [L113].

Do not reopen the Bell-fragment result as a new candidate: **DER-9161 already owns that active work.**