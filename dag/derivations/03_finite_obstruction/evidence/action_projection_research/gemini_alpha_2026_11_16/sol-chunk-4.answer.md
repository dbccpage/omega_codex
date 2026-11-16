## Chunk 4 review — provisional pending Astra’s all-chunk synthesis

**Bottom line:** This chunk is germane chiefly as an admission ledger and correction of historical overclaims. Much of its mathematical content overlaps current repository work. Its potentially useful addition is a **specified clock–quantum coupling model**, but the advertised numerical example cannot be audited from the unreadable equations and missing underlying source. Neither a new physical law nor world novelty is established.

I reviewed the supplied text, current crosswalk, and source bodies only. I did not execute code, check Lean proofs, validate hashes, or consult the linked literature.

### 1. Evidence and equation limitations

The formula images are unreadable in this rendering. In particular, I cannot transcribe the rotation, overlap, or correlation calculations in **image271–image278** [L144], the split-pair notation in **image300–image307** [L175], or the conflicting numerical outputs in **image320–image321** [L186]. The same limitation applies to the other formula rasters supplied here. Where I give formulas below, they come from readable Alpha text/current source or are explicitly my own mathematical analysis—not inferred image transcriptions.

**image265** is readable as a schematic contrasting an ambient arena with admitted clock/Bell comparisons. It supplies no equations or verification evidence.

The audit table is also textually broken at [L176] and [L178]: both displayed counterexamples terminate inside formulas. The supplied current Alpha text repairs those passages; the Gemini table alone does not.

## 2. Methodology is relevant, but is not itself a cosmological theorem

The distinction between **withholding a global representation by default** and **proving that none can exist** is sound and important [L139–L143]. Likewise, failure of an endpoint-potential reconstruction or positive hidden joint does not make the supplied observations inconsistent.

These are methodological rules and interpretations. They do not establish a physical cosmology. The opening characterization of “standard physical theories” as uniformly starting from an omniscient global arena is too broad [L141]; local, algebraic, and operational formulations already complicate that contrast.

The current ledger also prevents a stronger “everything from an inert mark” reading of the hierarchy [L148]:

- **OWE-05 / PG-R-GAP-DIAMOND-TO-ROOT** retains the endpoint-split admission and an open semantic license to supply the occurrence.
- **IMG-03 / STAGE-06-L1-TO-L2-COMPLEX-AMPLITUDE-LIFT** remains **IMAGINED**, not a completed amplitude emergence theorem.

Repository counts, stages, and replay engines are inventory/provenance claims, not mathematical evidence for the hierarchy’s physical interpretation.

## 3. Clock coupling: a legitimate additional model, not an automatic Bell law

[L144] correctly says that putting clock arrows and Bell contexts on one square does **not** produce a coupling. The next step, however, needs sharper assumptions.

For balanced coherent paths carrying normalized internal states \(u,v\), tracing out the internal clock multiplies the path off-diagonal by an overlap \(\gamma\). Under the usual interferometer assumptions, visibility is \(|\gamma|\). This requires a supplied coherent preparation, controlled clock evolution, inner product, reduction rule, and measurement—not merely unequal recorded clock totals.

For the claimed rational toy construction, a readable replacement theorem could be:

\[
U^{T}U=I,\qquad v^{T}v=1
\quad\Longrightarrow\quad
(U^{2}v)^{T}(U^{3}v)=v^{T}Uv.
\]

Over rational matrices and vectors, the overlap is rational. This is a conditional algebraic identity. It does not select \(U\), identify integer ticks with proper time, or justify an empirical response law. The particular numbers asserted in [L144] remain unaudited because **image273–image277** are unreadable and reference 3 is an `unknown_url` [L204].

Moreover, **interference visibility reduction does not universally multiply Bell correlations by one scalar**. A concrete control is phase damping of the Bell state \((|00\rangle+|11\rangle)/\sqrt2\). With real coherence factor \(\gamma\),

\[
E_{ZZ}=1,\qquad E_{XX}=\gamma,\qquad E_{YY}=-\gamma.
\]

Thus one correlator remains unchanged while others shrink. A claimed modulation of a particular baseline Bell correlation requires the specified path–clock–spin preparation, observables, and channel. The wording at [L144] is acceptable only with those qualifications; it is not a consequence of clock holonomy alone.

### Exact overlap with current work

The mathematical phase/readout issues are substantially developed already:

- **DER-173**, module `WitnessedDifference.RelativePhaseWitness`:
  `weights_do_not_determine_mix`,
  `weights_and_mix_do_not_determine_quad`,
  `interference_law`,
  `quadrature_law`,
  `three_readouts_decode_relative_phase`.
  The supplied source explicitly admits amplitude addition and squared-modulus readouts.
- **DER-195**, module `WitnessedDifference.RelativeHolonomyBridge`:
  `relHol6_eq_iff`,
  `min_cost_factors_through_relHol6`,
  `intensity_factors_through_relHol6`,
  `hIntensity_does_not_factor_through_hCost`.

DER-195 constructs a common relative-holonomy space at order six, but proves that minimum repair cost does not determine intensity. Its exact witnesses are phase triples \((0,0,2)\) and \((0,1,2)\), both with minimum cost \(2\), and intensities \(3\) and \(4\). Conversely, `min_cost_does_not_factor_through_intensity_order24` supplies equal intensity \(3\) with costs \(8\) and \(9\).

These are stronger, precisely scoped existing results relevant to [L180]. They are **not** physical clock–Bell coupling theorems.

## 4. Positivity versus support: correct distinction, overstated novelty

[L157] and [L165] identify a real limitation of support-only diagnostics: full support cannot encode a nonlocality distinction carried solely by probability magnitudes.

For the readable Alpha family at \(c=3/5\), every context cell is \(2/5\) or \(1/10\), hence strictly positive, while CHSH is \(12/5>2\). Full support therefore does not ensure a positive global joint.

Current overlaps are exact:

- **DER-9159**, module `WitnessedDifference.SignedBellReconstruction`:
  `report_section`, `isotropic_minimum`, `isotropic_positive_iff`,
  `section_negativity_need_not_be_minimal`.
  This already separates signed reconstruction from positive-joint feasibility and warns that negativity of one chosen signed section need not be minimal.
- **DER-9160**, module `WitnessedDifference.NoisyTriangleMarginals`:
  `positive_joint_iff`,
  `full_support_does_not_imply_positive_lift`.
- **DER-9161**, module `WitnessedDifference.BellFragmentBoundary`:
  `first_fragment_interval`, `second_fragment_interval`,
  `common_boundary_iff_positive_joint`,
  `separate_feasibility_loses_compatibility`.

DER-9161 is the explicitly authorized **uncommitted, in-progress slice**, not an already merged theorem and not an achievement attributable to Gemini. Its supplied live-check report must remain distinguished from checks performed in this review.

“Result 001 resolves a classic limitation of cohomological contextuality” [L165] is too strong. For \(K=A\mathbb Q_+^n\), membership in \(K\) records positive-lift feasibility exactly by construction. Passing to the pointed quotient preserves that test under the stated conditions; this does not by itself establish a new effective cohomological invariant or solve contextuality generally.

The “false positives” terminology also needs a declared target: vanishing despite contextuality is a **false negative for detecting contextuality**, or a false positive if vanishing is interpreted as predicting extendibility. State the implication rather than relying on the label.

## 5. Historical corrections: mostly valid, mostly not new

The readable current Alpha source supports the principal corrections at [L175–L181]:

- In a split pair \(r:E\to B\), \(s:B\to E\), \(rs=1_B\), \(r\) is the retraction, \(s\) its section, and \(sr\) is idempotent on \(E\). This is not automatically a global section of a presheaf.
- Phase invariance alone does not select the Born exponent: normalized \(|z_i|^p\) readouts work for every \(p>0\), on nonzero vectors.
- Entanglement does not imply failure of the particular measured Bell joint. The supplied entangled Bell preparation with all measurements equal to \(Z\) admits the stated two-atom assignment distribution.
- Nonsignalling and independent products do not exclude PR; the full nonsignalling comparison family is a countermodel.

Relevant existing boundaries include **DER-85**, module `OmegaCodex.Bridge`, particularly `quartic_rival_not_conserved` and `conjugate_state_divergence`.

More sharply, **DER-9201**, module `WitnessedDifference.RelativePhasePairing`, proves:
`common_quarter_turn`,
`two_comparisons_determine_cross_term`, and
`relative_quarter_turn_iff_diagonal`.
Common phase invariance leaves cross terms available; specified relative comparisons remove them within a **supplied Hermitian class**. That class already imports quadratic structure.

For retractions, current module `ProjectionObstruction.Factorization.ProjectionFactor` contains declarations in namespace `ProjectionObstruction.Factorization`, including `retract_idempotent`, `projected_identity`, and `leftover_with_still_picture` (**TFQ-0600**). These are finite Boolean projection facts, not continuum dynamics.

## 6. Current capacity source supersedes the “Result 004” synthesis

[L198] claims a completed Result 004, but the supplied current Alpha source contains **PROMPT 004 — ready to run**, not its answer.

The current route is more nuanced than “the law is only assumed”:

- **DER-84 / `OmegaCodex.Recovery.law_of_upper_half`** derives full conservation from `UpperHalf` and doubling.
- **DER-85 / `OmegaCodex.Bridge.quadCapacity_conserves`** constructs a quadratic model; `countCapacity_violates_law` supplies a rival failure.
- **DER-9203 / `WitnessedDifference.ResolvedRepairCapacity.resolved_capacity_conserves`** derives conservation from separately resolved minima followed by the **supplied square-and-sum readout**.
- `capacity_factoring_through_shared_root_total_is_zero` proves that the unresolved scalar total cannot carry a nonzero integer parallelogram capacity in the specified model.

Thus construction and conditional derivation exist. Selection of the readout remains distinct; **OWE-15** and **IMG-03** are not closed. “Exact geometric boundary” [L198] should not mean that the parallelogram premise is necessary for every isolated CHSH bound or sufficient to reconstruct all quantum structure.

## 7. Forensics, receipts, and one smallest candidate

The greedy-potential counterexample at [L186] is mathematically valid: the path edges
\((a,b,1),(c,d,1),(b,c,1)\) admit potentials \((0,1,2,3)\). A componentwise algorithm must reconcile relative gauges when components merge. Endpoint-only lookup also cannot distinguish parallel edges.

The reported `sorry` endings and type defects would invalidate the inherited snippets as proof receipts, but those listings are not supplied here. Likewise, hashes, exit codes, and axiom summaries [L190–L196] are reported receipts, not independently validated executions. Bounded enumeration must remain bounded; absence of `sorryAx` does not supply missing physical premises.

**One candidate only:** formalize the rational controlled-clock overlap identity above, with explicit orthogonality and normalization hypotheses. Keep a separate ledger for the quantum reduction/readout interpretation. This looks absent from the supplied modules, but repository-wide novelty remains unestablished.

**Provisional disposition:** retain the admission distinctions and concrete countermodels; cross-link existing results instead of presenting them as discoveries; quarantine the numerical coupling example and completed-Result-004 claim pending readable source and evidence.