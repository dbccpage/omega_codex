# ORPNI-001 claim ledger

Status labels: `PROVED` — kernel-checked; for imported owners the canonical statement lives in the named Aleph module and is exercised by `lean/ObserverNonidentifiability.lean` (compiled against an assembled closure at the pinned toolchain); for bridges, the statement is new in this artifact. `CHECKED` — executed finite verification. `REFUTED` — established counterexample. `CONJECTURE` — unresolved. `UNVERIFIED` — not independently checked.

| Claim | Existing Aleph declaration | New bridge needed | Status |
|---|---|---|---|
| `ker q ⊆ ker f` holds exactly when `f` factors through the realized image of `q` | `Aleph.«0.0.0.0.3.Obstruction»` : `ReportKernel`, `RealizedReportFiber`, `realized_fiber_decode_iff` (imported) | kernel-inclusion phrasing `kernel_subset_iff_realized_decode` | PROVED |
| A witnessed `O` pair blocks total reconstruction, for every carrier, report and demand (no carrier terms needed) | same owner : `O_blocks_factors` (imported) | scoping bridge `no_decoder_needs_no_carrier_terms` | PROVED |
| Observational indistinguishability is not identity | `Aleph.«0.0.0.0.2.Reports»` : `pi_erases_occasion` (imported) | none | PROVED |
| Realized-image reconstruction and subtype-image reconstruction exist where total reconstruction is impossible | `Aleph.«0.2.1.3.2.ImageFactorBridge»` (owner referenced; chain outside the closure) | fenced restatement block `Orpni001.Fenced`, composed from imported obstruction pieces | PROVED (fenced block, owners cited) |
| One-sided transcript evidence does not identify the reverse view; both reverse values remain admissible | `Aleph.«0.2.3.1.7.ObserverRelativeNonidentifiability»` : `no_decoder_over_uncoupled_class`, `Residual`, `identifiable_iff`, `transcript_residual_not_identifiable`, `M0`, `M1`, `transcript_agree`, `reverse_answer_disagree` (imported) | none | PROVED + CHECKED |
| A forward change neither entails nor precludes a reverse change, and conversely | same owner : `forward_change_settles_neither_reverse`, `reverse_change_does_not_entail_forward_change` (imported) | none | PROVED |
| Adding the coupling law restores identifiability on the same transcript; its absence is load-bearing | same owner : `Coupled`, `M1_coupled`, `M0_not_coupled`, `coupled_transcript_identifiable` (imported) | none | PROVED |
| A discriminating one-bit B-side receipt separates the fixed pair; a constant receipt does not; three reverse values defeat every one-bit receipt | same owner : `one_bit_receipt_separates_pair`, `constant_receipt_fails`, `one_bit_cannot_separate_three` (imported) | none | PROVED + CHECKED |
| Decoding an augmented two-model report forces the augmentation to separate the models; separation suffices | `Aleph.«1.2.0.0.34.MirrorNonIdentification»` : `decoding_requires_fiber_constancy`, `decodes_iff_fiber_constant`, `extra_observation_completion`, `constant_extra_fails` (imported) | two-model bridges `two_model_decoding_requires_separation`, `two_model_decoding_of_separation` | PROVED |
| Reconstruction by admitted operations is joint refinement with the operations' records | `Aleph.«1.2.0.0.41.ReportDescent»` : `Answers`, `answers_iff_joint_descent`, `memory_separates` (imported; biconditional proved constructively on `Fin n`); `Aleph.«0.0.0.0.4.Refinement»` : `Joint`, `joint_eq_iff` (imported) | generic choice-free direction `answers_require_joint_fiber_constancy` + `memory_reconstruction_requires_joint_descent` | PROVED (generic direction; Fin `n` biconditional stays at the owner) |
| Multi-observer non-identifiability: the demand factors through the joint of two reports iff constant on each report's fibers | `Aleph.«0.0.0.0.3.Obstruction»` : `realized_fiber_decode_iff`; `Aleph.«0.0.0.0.4.Refinement»` : `joint_eq_iff` (imported) | `demand_factors_joint_iff` | PROVED |
| A witnessed obstruction is repaired by the joint report: it factors the demand and separates the witnessed pair | `Aleph.«0.0.0.0.4.Refinement»` : `joint_adequate`, `adequate_preserves` (imported) | `correction_after_obstruction` | PROVED |
| Equal presentations stay equal at every horizon under a step-closed presentation; erased distinctions stay erased downstream | `Aleph.«1.2.0.0.46.SummarySufficiency»` : `summaryClosed_iter`, `summaryClosed_readout_iter` (imported) | `erased_stays_erased` | PROVED |
| The magnitude summary irreversibly erases the relative phase; the erased distinction is required after one Hadamard step | same owner : `hadamard_magnitude_summary_insufficient`, `signed_summary_sufficient` (imported) | none | PROVED + CHECKED |
| Sampled presentations do not certify constancy of the underlying state; constancy is an added Term | `Aleph.«0.2.3.1.7.ObserverRelativeNonidentifiability»` : `sampled_presentations_do_not_certify_constancy` (imported) | none | PROVED |
| Conditional minimum completion exists for `Nat` cost and is not unique in general | same owner : `exists_minimum_completion_of_exists_completing`, `minimum_completion_not_unique` (imported) | none | PROVED |
| Existence of a completing extension in a permitted family; a cost that separates completing extensions | none — owner header records these as open (C9) | none | CONJECTURE |
| Cohomological/irreducibility/metric reading of the residual | none — C6/C8 fences in the owner header | none | CONJECTURE (explicitly fenced) |
| Any claim about the DOWN application's implementation, reciprocity, or product behavior | none | none — empirical | UNVERIFIED (source note boundaries preserved) |

## Boundary of the PROVED status

Imported-owner rows: the canonical statement is kernel-checked in its own Aleph module at main `e47dfa4f`, and this experiment's artifact imports and exercises it (compile receipts in the change log). Bridge rows: kernel-checked inside `lean/ObserverNonidentifiability.lean` under `leanprover/lean4:v4.33.0`, axiom census `{propext, Quot.sound}` with `Classical.choice` only in the fenced subtype-decoder converse (matching its owner). The experiment file compiles against an assembled closure of 23 Aleph modules fetched at main `e47dfa4f`; wiring it into a Lake target remains open follow-up work.


Correction (final repair): joint-report adequacy is constancy on joint fibers, strictly weaker than constancy on fibers of each report separately; `correction_after_obstruction` is trivial adjunction (demand as coordinate), not substantive repair.
