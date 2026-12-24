# Gemini / Alpha source assessment

The final decision is to retain the finite mathematics with explicit corrections, integrate the approved Bell-fragment result as [DER-9161](../../../bell_fragment_boundary/README.md), and keep the remaining suggestions as research proposals. [Astra's complete final answer](astra-final.answer.md) follows four Sol 6.1 chunk reviews and a necessary equation/version supplement. The mathematical claims in these replies are not promoted to checked theorems by model agreement.

This evidence belongs to the [action and projection brief](../research_brief.md), owned by TFQ-0600, and to DER-9161. The exact implementation chain is [Atlas prose](../../../../../../atlas/documentation/claims_and_dag/atlas.md) → [claim DER-9161](../../../../../../atlas/documentation/claims_and_dag/atlas_claim_ledger.md#der-9161) → [DAG](../../../../../derivation_dag.json) → [derivation](../../../bell_fragment_boundary/README.md) → [Lean](../../../../../../fm/lean/Math/WitnessedDifference/BellFragmentBoundary.lean) / [Rust fragments](../../../../../../code/rust/checks/checks_g09/tests/test_bell_fragment_boundary.rs) / [Rust LP](../../../../../../code/rust/checks/checks_g03/tests/test_bell_fragment_boundary_lp.rs). OWE-05 is still OPEN_PROOF_OBLIGATION and IMG-03 is still PLANNED_STAGE. Their DAG node records are unchanged.

## What is useful, and what is already covered

| Proposal in the supplied source | Exact repository comparison | Assessment |
| --- | --- | --- |
| Two feasible Bell fragments can fail when they must share a boundary table | DER-9160 positive_joint_iff and DER-9159 isotropic_positive_iff; now DER-9161 first_fragment_interval, second_fragment_interval and common_boundary_iff_positive_joint | Implemented in this slice. Separate success bits lose a gluing distinction; retained feasible-boundary intervals detect it. |
| Signed lift versus positive joint; full support versus feasibility | DER-9159 SignedBellReconstruction and DER-9160 NoisyTriangleMarginals | Existing checked distinction; preserve positivity and report constraints in every comparison. |
| Capacity is merely assumed and has no upstream construction | DER-84 Recovery.law_of_upper_half; DER-85 Bridge.quadCapacity_conserves and gram_capacity_conserves; DER-9203 ResolvedRepairCapacity.resolved_capacity_conserves | The source summary is too broad. These are real conditional constructions. Selection of sector resolution and quadratic aggregation remains supplied. |
| Parallelogram, information-causality quadratic condition, and CHSH | TFQ-2621 at the cited revision: CHSHNormAdmission.rac_quadratic_bound_of_parallelogram and informationCausality_of_parallelogram | Existing conditional route. Real normed structure, bounded effects and other hypotheses are explicit. Its generic RAC clause is not the stronger orthogonal-column Bessel condition. |
| Tree random-access decoding gives a product bias | Alpha's reported decoder identities; pinned TFQM explicitly excludes formal Shannon-IC derivation | Useful candidate adapter: prove how independent error probabilities produce the deterministic decoder's success probability. No equivalent proof was identified in the inspected material; repository-wide semantic absence is not established. |
| A pointed-cone quotient connects clock and Bell feasibility questions | No exact generic adapter identified in the inspected sources; related DER-52 LocalCompatibility and existing Bell checks | Second candidate. Prove a typed feasibility-preserving interface. The standard quotient construction does not establish a new complete cohomological invariant. |
| A clock overlap of 3/5 rescales the whole Bell table | The rotation overlap is correct; no preparation/channel/readout adapter is supplied | Unsupported as stated. A dephasing example preserves ZZ while scaling XX, so a scalar overlap does not determine the entire table. |

The exact current Omega artifact lists and theorem bodies are preserved in [repository context](repository_context.md). The [exact cited TFQM source](tfqm_pinned_context.md) is separately pinned to 5938a7b5790900f4282162386898efcaea62b5b3. The earlier local TFQM working-tree CHSH file is untracked; it must not be attributed to that commit. We inspected legacy source without rebuilding or modifying its repository.

## Corrections that matter

The source's clock formula G261 mixes vertex potentials with edge increments. It should read t=t_plus-t_minus and dt=d(t_plus)-d(t_minus)=w. Its capacity audit overlooks Recovery's UpperHalf-plus-Doubling result and the concrete quadratic and resolved-repair constructions. Its printed Bridge SHA-256 is malformed. It also presents an answer to Prompt 004 as though that answer were already in the supplied Alpha notebook, which still marks that prompt ready to run.

The all-ones local correlation table separates two claims that the synthesis runs together: it satisfies the generic RAC quadratic clause but violates both unit orthogonal-column bounds. A positive cone preserves positive-lift feasibility; pointedization alone does not solve a cohomological classification problem or establish an efficient solver. A vanishing class of compatible data is also distinct from saying the whole Bell cokernel vanishes.

The independent-noise condition in the tree protocol is material. Equal correlated error coins can each have bias c while their parity has bias one instead of c squared. The current mathematical review accepts the independent-error argument and the rational 6561/6400 certificate; this slice does not mechanically verify the entropy argument or import it as a new DAG theorem.

These are corrections and limits of the supplied text, not edits to the original source. The full arguments and counterarguments remain in the model replies below. Relative links inside preserved source and model outputs retain their original context; the authored links here provide the repository navigation.

## Next candidates and remaining admissions

Astra ranks the independent-noise transcript-to-performance adapter first. A prospective Lean statement would connect a finite rational product law to parity bias equal to the product of the input biases, then connect that law to actual adaptive transcripts. Rust would compare exact heterogeneous-bias enumeration and shallow transcripts, with correlated coins, input-dependent noise and resource reuse as negative controls. The first slice should stop before real entropy and any all-task IC claim.

Second is the typed rational pointed-cone reflection: lineality, pointed quotient, feasibility equivalence and unique positive-linear factorization. Rust would distinguish subspace, pointed and mixed-lineality examples, including controls that remove target pointedness or forget the cone. These are proposals for review, not additional authorized implementations or claims of world novelty. The initial focused searches do not establish that equivalent infrastructure is absent elsewhere.

DER-173 and DER-195 already show how specified phase-sensitive readouts can resolve relative components that magnitude-only reports lose. DER-9201 works within a supplied Hermitian class. This slice supplies neither that class nor a clock/action-to-amplitude rule. DER-9203 squares separately resolved minima and sums them; the choice of that aggregation is still an admission. OWE-05, OWE-15 and IMG-03 receive no closure from this assessment.

The operational IC construction belongs to a known research line: [Pawlowski et al.](https://arxiv.org/abs/0905.2292). The cited [Pompili–Weilenmann preprint](https://arxiv.org/abs/2610.06604) exists and reports postquantum correlations satisfying IC; only its abstract-level claim was checked here. The exact marginal-extension formulation also has established antecedents in [Abramsky–Brandenburger](https://arxiv.org/abs/1102.0264). These primary-source lookups bound novelty claims; they are not full literature reviews or proof replays.

## Source custody and complete review sequence

The user supplied a Gemini share and then a Google Doc. The browser download preserves [original Markdown bytes and 333 equation images](source.md). The [source manifest](source_manifest.json) records the URLs, hash, extraction method, inspected source hashes, and exact TFQM pins. [Numbered narrative](source_numbered.md) supplies L citations. The first four Sol calls reported the raster formulas unreadable. Read-only DOM recovery from the Gemini share then supplied [400 TeX annotations](gemini_math_annotations.json), also [rendered with G indices](equations.md). Those indices are not asserted to match the Google Doc image IDs. A supplementary Sol call and the final Astra call received the recovered equations and exact cited TFQM revision. Initial limitations and subsequent corrections are retained.

[Underlying Alpha current results](alpha_current_results.md) · [follow-up evidence](followup_evidence.md) · [custody verification and usage](review_integrity.json).

| Stage | Model / reasoning | Input | Output and custody |
| --- | --- | --- | --- |
| sol-chunk-1 | gpt-6.1-sol / high | [Prompt](sol-chunk-1.prompt.md), [request](sol-chunk-1.request.json), [input manifest](sol-chunk-1.input_manifest.json) | [Answer](sol-chunk-1.answer.md), [raw response](sol-chunk-1.response.json), [receipt](sol-chunk-1.receipt.json) |
| sol-chunk-2 | gpt-6.1-sol / high | [Prompt](sol-chunk-2.prompt.md), [request](sol-chunk-2.request.json), [input manifest](sol-chunk-2.input_manifest.json) | [Answer](sol-chunk-2.answer.md), [raw response](sol-chunk-2.response.json), [receipt](sol-chunk-2.receipt.json) |
| sol-chunk-3 | gpt-6.1-sol / high | [Prompt](sol-chunk-3.prompt.md), [request](sol-chunk-3.request.json), [input manifest](sol-chunk-3.input_manifest.json) | [Answer](sol-chunk-3.answer.md), [raw response](sol-chunk-3.response.json), [receipt](sol-chunk-3.receipt.json) |
| sol-chunk-4 | gpt-6.1-sol / high | [Prompt](sol-chunk-4.prompt.md), [request](sol-chunk-4.request.json), [input manifest](sol-chunk-4.input_manifest.json) | [Answer](sol-chunk-4.answer.md), [raw response](sol-chunk-4.response.json), [receipt](sol-chunk-4.receipt.json) |
| sol-equation-supplement | gpt-6.1-sol / high | [Prompt](sol-equation-supplement.prompt.md), [request](sol-equation-supplement.request.json) | [Answer](sol-equation-supplement.answer.md), [raw response](sol-equation-supplement.response.json), [receipt](sol-equation-supplement.receipt.json) |
| astra-final | gpt-6-astra / xhigh | [Prompt](astra-final.prompt.md), [request](astra-final.request.json) | [Answer](astra-final.answer.md), [raw response](astra-final.response.json), [receipt](astra-final.receipt.json) |

All six calls completed and their requests, responses, visible answers and model identities were checked. Each requested a 128,000-token output cap. Actual aggregate usage was 442,442 input tokens and 33,973 output tokens, including provider-reported reasoning tokens. No Anthropic call was made. Dollar settlement was not obtained; token accounting is preserved without presenting an estimate as a charge.

The formal slice's independent [validation record](../../../bell_fragment_boundary/validation.json) is separate from this model assessment. Astra's source snapshot lacked the generated Atlas page path; the explicit chain at the top of this document supplies that navigation and the repository validators checked it. No original reply was rewritten to remove that limitation.
