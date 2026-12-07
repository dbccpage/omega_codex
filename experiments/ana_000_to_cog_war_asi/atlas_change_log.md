# Atlas change log

## Observer-context editions

- Checked the same-assertion benchmark, the evaluation/authorization ladder, the process-witness edition of Paper 009, and the suppression edition of Paper 011. The [derivation record](../dag/derivations/observer_context_2026_11_15/README.md) gives the four tickets, the Lean 4.35.0 modules, and the Rust/Python replay. `dag/derivation_dag.json` and [the claim ledger](atlas_claim_ledger.md) are unchanged: the new checks are archive editions, as Papers 009–012 were, and a single inserted node would break the counted inventory.

## Report fibers under finite update words

- Checked the [forward](atlas_claim_ledger.md#claim-aud-826ce1e0f74c388f6504) and [reverse](atlas_claim_ledger.md#claim-aud-40872f5f371345e6eb80) implications in active Lean. The finite Rust checker returns a singleton counterexample when an update splits a report fiber. The [derivation record](../dag/derivations/report_fibers_update_words/README.md) supplies replay commands and scope.

## Whole-fiber acceptance

- Checked [soundness](atlas_claim_ledger.md#claim-claim-ced0b094ac7ea135), [maximality](atlas_claim_ledger.md#claim-claim-ced0b094ac7ea135-50cef474744f), and [the empty-fiber boundary](atlas_claim_ledger.md#claim-aud-0624bdc038028c60f51f) in active Lean. The [derivation record](../dag/derivations/whole_fiber_acceptance/README.md) links the finite Rust mechanization and replay.

## Finite-prefix budget

- Replayed the [spending invariant](atlas_claim_ledger.md#claim-src-8aba19f457abd35a) and the [bound on interleaved lifts](atlas_claim_ledger.md#claim-src-8aba19f457abd35a-849312acf7ff) in active Lean. The [derivation record](../dag/derivations/finite_prefix_budget/README.md) links the Rust trace checker and its tests.

## Pairwise satisfiability and global obstruction

- Checked the [Boolean triangle counterexample](atlas_claim_ledger.md#claim-src-7f91b6aec37519bf) in active Lean. The [derivation record](../dag/derivations/pairwise_global_obstruction/README.md) gives the pairwise and projection witnesses, the global contradiction, and the finite Rust replay.

## Future-equivalence partition

- Proved the [bounded-word semantics](atlas_claim_ledger.md#claim-der-future-partition-depth) and [stable stopping rule](atlas_claim_ledger.md#claim-der-future-partition-fixed) in active Lean. The [derivation record](../dag/derivations/future_equivalence_partition/README.md) gives the finite termination argument, the Rust implementation, and an independent comparison on 65,536 state-pair cases.

## Shortest distinguishing update words

- Proved that [first split depth is shortest distinguishing length](atlas_claim_ledger.md#claim-der-distinguishing-word-depth) and that [a shortest word cannot revisit a state pair](atlas_claim_ledger.md#claim-der-distinguishing-word-no-loop). The [derivation record](../dag/derivations/distinguishing_update_words/README.md) gives the Rust search and finite replay.

## Checked archive append and recall

- Replayed the [exact append](atlas_claim_ledger.md#claim-der-checked-archive-append) and [exact recall](atlas_claim_ledger.md#claim-der-checked-archive-recall) equivalences in Lean. The [derivation record](../dag/derivations/checked_archive_memory/README.md) links the Rust implementation and the exhaustive Boolean tests.

## Guarded update invariant

- Replayed the [finite-run invariant](atlas_claim_ledger.md#claim-claim-05cbc38cf43b99c0-03760525cf05), both guard branches, and the two Boolean overwrite consequences in active Lean. The [derivation record](../dag/derivations/guarded_update_invariant/README.md) links the Rust execution and finite comparisons.

## Memory-update correspondence

- Replayed [encoded update correspondence](atlas_claim_ledger.md#claim-claim-2322058092971fa6-0b2d40fc5cdb), [future report agreement](atlas_claim_ledger.md#claim-claim-2322058092971fa6), and the Boolean swap example. The [derivation record](../dag/derivations/memory_update_correspondence/README.md) links the finite Rust contract checker and comparisons.

## Minimum exact future memory

- Replayed the [memory-state lower bound](atlas_claim_ledger.md#claim-src-5e11d42aef8597a1) and the [construction from a stable partition](atlas_claim_ledger.md#claim-der-stable-partition-memory). The [derivation record](../dag/derivations/future_memory_capacity/README.md) links the Rust encoder, decoder, update tables, and capacity comparisons.

## Exact scalar minimax on finite record fibers

- Replayed the [attained minimax certificate](atlas_claim_ledger.md#claim-der-integer-fiber-minimax) in integer units with doubled predictions and radii. The [derivation record](../dag/derivations/integer_fiber_minimax/README.md) links the Rust generator, independent verifier, and finite comparisons.

## Adaptive binary query depth

- Proved the [bounded feasibility recurrence](atlas_claim_ledger.md#claim-der-adaptive-query-feasibility) and the four-world separation between optimal adaptive depth two and fixed panel size three. The [derivation record](../dag/derivations/adaptive_query_depth/README.md) links the exact finite Rust solver and independent comparisons.

## Sharp finite bounded-loss transfer

- Replayed the [half-L1 identity](atlas_claim_ledger.md#claim-der-bounded-loss-half-l1), [scaled loss bound](atlas_claim_ledger.md#claim-der-bounded-loss-bound), and [attaining event](atlas_claim_ledger.md#claim-der-bounded-loss-attainment). The [derivation record](../dag/derivations/bounded_loss_variation/README.md) links the finite Rust implementation and tests.

## Stochastic simulation and risk transfer

- Proved [nonnegative simulated mass](atlas_claim_ledger.md#claim-der-stochastic-simulation-nonnegative), [mass preservation](atlas_claim_ledger.md#claim-der-stochastic-simulation-mass), and [parameterwise risk transfer](atlas_claim_ledger.md#claim-der-stochastic-risk-transfer) using exact integer numerators for a supplied stochastic kernel. The [derivation record](../dag/derivations/stochastic_risk_transfer/README.md) links the Lean proof, Rust validator, and finite comparisons.

## Deficiency certificates from weighted events

- Proved a [kernel-independent lower bound](atlas_claim_ledger.md#claim-der-deficiency-event-lower) and [optimality from matching bounds](atlas_claim_ledger.md#claim-der-deficiency-matching-bounds). Binary erasure has an exact lower bound of one half and an attaining fair coin. The [derivation record](../dag/derivations/deficiency_event_certificates/README.md) links the Rust verifier and three certificate families.

## Deficiency primal slack certificates

- Proved the [coordinate slack equivalence](atlas_claim_ledger.md#claim-der-deficiency-absolute-slack), [soundness of the uniform slack constraints](atlas_claim_ledger.md#claim-der-deficiency-slack-sound), and [construction of feasible slacks from a kernel within tolerance](atlas_claim_ledger.md#claim-der-deficiency-slack-complete). The [derivation record](../dag/derivations/deficiency_primal_certificate/README.md) links the Rust checker and the exact finite comparisons.

## Deficiency LP optimality certificates

- Proved [the equality encoding](atlas_claim_ledger.md#claim-der-deficiency-lp-surplus), [scaled weak duality](atlas_claim_ledger.md#claim-der-deficiency-lp-weak-duality), and [optimality at zero gap](atlas_claim_ledger.md#claim-der-deficiency-lp-zero-gap). The [derivation record](../dag/derivations/deficiency_lp_certificates/README.md) links the sparse Rust formulation, exact checker, and fixtures.

## Exact finite deficiency solver

- Added a Rust two-phase simplex solver that submits its result for independent certificate replay. Lean checks [optimality after replay](atlas_claim_ledger.md#claim-der-deficiency-solver-replay), [exact pivot accounting](atlas_claim_ledger.md#claim-der-deficiency-solver-budget), and [the feasibility bound from total mass](atlas_claim_ledger.md#claim-der-deficiency-solver-feasible-error). The [derivation record](../dag/derivations/deficiency_simplex/README.md) gives the budget and verification scope.

## Composition of finite experiment simulations

- Proved [preservation of stochastic rows](atlas_claim_ledger.md#claim-der-deficiency-compose-stochastic), [agreement with sequential simulation](atlas_claim_ledger.md#claim-der-deficiency-compose-sequential), [contraction of variation](atlas_claim_ledger.md#claim-der-deficiency-compose-contraction), and [the sum bound for composed errors](atlas_claim_ledger.md#claim-der-deficiency-compose-error). The [derivation record](../dag/derivations/deficiency_composition/README.md) links the exact Rust checker and fixtures.

## Decision witnesses for finite deficiency

- Checked the [dual payoff range](atlas_claim_ledger.md#claim-der-deficiency-decision-range), [payoff shift identity](atlas_claim_ledger.md#claim-der-deficiency-decision-shift), [simulation upper bound](atlas_claim_ledger.md#claim-der-deficiency-decision-upper), and [dual lower bound](atlas_claim_ledger.md#claim-der-deficiency-decision-lower) in Lean. The [derivation record](../dag/derivations/deficiency_decision/README.md) gives the converse for a certified optimum and links the exact Rust extractor.

## Prior-weighted finite deficiency

- Proved the [weighted slack equivalence](atlas_claim_ledger.md#claim-der-deficiency-prior-slack), [uniform upper bound](atlas_claim_ledger.md#claim-der-deficiency-prior-uniform), [fixed-prior payoff range](atlas_claim_ledger.md#claim-der-deficiency-prior-payoff), and [binary lower bound](atlas_claim_ledger.md#claim-der-deficiency-prior-binary-lower) with [attainment](atlas_claim_ledger.md#claim-der-deficiency-prior-binary-attainment). The [derivation record](../dag/derivations/prior_weighted_deficiency/README.md) links the exact weighted LP and witness replay.

## Least-favorable prior for finite deficiency

- Proved [weighted dual column feasibility](atlas_claim_ledger.md#claim-der-deficiency-least-favorable-dual), [weighted primal budget aggregation](atlas_claim_ledger.md#claim-der-deficiency-least-favorable-primal), and [preservation of normalized objectives](atlas_claim_ledger.md#claim-der-deficiency-least-favorable-gap). The [derivation record](../dag/derivations/least_favorable_prior/README.md) gives the attaining prior and links the checked Rust conversion.

## Task compression and experiment recovery

- Checked [fiberwise task recovery](atlas_claim_ledger.md#claim-der-compression-task-recovers), [a nonconstant preserved task](atlas_claim_ledger.md#claim-der-compression-task-nonconstant), and [injectivity for universal point recovery](atlas_claim_ledger.md#claim-der-compression-point-injective). The four-point experiment has [reverse error at least one half](atlas_claim_ledger.md#claim-der-compression-reverse-lower), attained by a [stochastic recovery](atlas_claim_ledger.md#claim-der-compression-reverse-stochastic) with [equal error at every parameter](atlas_claim_ledger.md#claim-der-compression-reverse-attains). [Derivation and Rust replay](../dag/derivations/task_compression_deficiency/README.md).

## Point-mass recovery for finite report partitions

- Proved the [point-mass variation identity](atlas_claim_ledger.md#claim-der-point-fiber-variation), [fiber lower bound](atlas_claim_ledger.md#claim-der-point-fiber-lower), [uniform-fiber error](atlas_claim_ledger.md#claim-der-point-fiber-uniform), [comparison across fiber sizes](atlas_claim_ledger.md#claim-der-point-fiber-order), and [optimality across denominators](atlas_claim_ledger.md#claim-der-point-fiber-optimal). The [derivation record](../dag/derivations/point_fiber_deficiency/README.md) gives the exact deficiency and links the Rust constructor and independent LP comparisons.

## Fixed-prior point recovery

- Proved the [weighted fiber lower bound](atlas_claim_ledger.md#claim-der-point-prior-fiber-lower), [attainment at a prior maximizer](atlas_claim_ledger.md#claim-der-point-prior-fiber-attainment), and [global optimality](atlas_claim_ledger.md#claim-der-point-prior-optimal). The [derivation record](../dag/derivations/prior_point_fiber_deficiency/README.md) gives the normalized deficiency and links the exact Rust comparisons.

## Exact recovery after deterministic reporting

- Proved that [a shared recovery forces conditional proportionality](atlas_claim_ledger.md#claim-der-report-sufficiency-necessity) and checked [the conditional replay equation](atlas_claim_ledger.md#claim-der-report-sufficiency-replay). Rust constructs the exact recovery or returns a pair of parameter rows and a fine coordinate witnessing failure. [Derivation and verification](../dag/derivations/report_sufficiency/README.md).

## A lower bound on report recovery error

- Proved [the signed error estimate](atlas_claim_ledger.md#claim-der-report-recovery-bound-signed), [the contraction gap bound](atlas_claim_ledger.md#claim-der-report-recovery-bound-gap), and [the quantitative bound from two parameters](atlas_claim_ledger.md#claim-der-report-recovery-bound-pair). Rust evaluates a failed conditional comparison as a rational lower bound on uniform reverse deficiency. [Derivation and verification](../dag/derivations/report_recovery_lower_bound/README.md).

## An upper bound from conditional recovery

- Checked [the scaled conditional residual](atlas_claim_ledger.md#claim-der-report-recovery-upper-scaled), [the sum over report fibers](atlas_claim_ledger.md#claim-der-report-recovery-upper-fibers), [equal variation in both residual directions](atlas_claim_ledger.md#claim-der-report-recovery-upper-balanced), and [the finite worst-case bound](atlas_claim_ledger.md#claim-der-report-recovery-upper-maximum). Rust constructs and replays the reference kernel. [Derivation and verification](../dag/derivations/report_recovery_upper_bound/README.md).

## Strongest two-row recovery bound

- Proved [linearity on sign-stable intervals](atlas_claim_ledger.md#claim-der-report-pair-search-linear), [the bound by interpolated endpoint values](atlas_claim_ledger.md#claim-der-report-pair-search-segment), [the endpoint maximum bound](atlas_claim_ledger.md#claim-der-report-pair-search-maximum), and [invariance under reversal of sign](atlas_claim_ledger.md#claim-der-report-pair-search-sign). Rust searches the finite set of report breakpoints for the strongest pair bound. [Derivation and verification](../dag/derivations/strongest_pair_recovery_bound/README.md).

## Exact binary report recovery deficiency

- Proved the [finite testing mixture inequality](atlas_claim_ledger.md#claim-der-binary-report-mixture), [payoff increment budget](atlas_claim_ledger.md#claim-der-binary-report-budget), [prefix identity](atlas_claim_ledger.md#claim-der-binary-report-prefix), and [gap transfer for a supplied envelope](atlas_claim_ledger.md#claim-der-binary-report-gap) in Lean. The written proof derives the [exact binary deficiency](atlas_claim_ledger.md#claim-der-binary-report-exact). Rust computes it by breakpoint search and compares it with certified LP optima. [Derivation and verification](../dag/derivations/binary_report_deficiency/README.md).

## Classification bounds for report recovery

- Proved [report pooling](atlas_claim_ledger.md#claim-der-report-classification-pool) and the [correct-label recovery bound](atlas_claim_ledger.md#claim-der-report-classification-recovery). Rust computes the gap in exact prior and row-mass units. For the one-report triangle, Lean checks the [one-quarter classification cap](atlas_claim_ledger.md#claim-der-report-classification-triangle-cap), [one-third recovery lower bound](atlas_claim_ledger.md#claim-der-report-classification-triangle-lower), and [uniform-law attainment](atlas_claim_ledger.md#claim-der-report-classification-triangle-attains). [Derivation and verification](../dag/derivations/report_classification_deficiency/README.md).

## Exact recovery under balanced erasure

- Checked that [a balancing prior](atlas_claim_ledger.md#claim-der-balanced-erasure-incidence) certifies the [optimal lower bound](atlas_claim_ledger.md#claim-der-balanced-erasure-lower) and that [uniform recovery attains it](atlas_claim_ledger.md#claim-der-balanced-erasure-attains). Rust checks the hypotheses and returns the uniform kernel with exact error. [Derivation and verification](../dag/derivations/balanced_erasure_recovery/README.md).

## Reduced recovery LP for uniform supports

- Checked the [overlap identity](atlas_claim_ledger.md#claim-der-support-erasure-overlap), [capped refill](atlas_claim_ledger.md#claim-der-support-erasure-cap), [mass restoration](atlas_claim_ledger.md#claim-der-support-erasure-mass), [capped error formula](atlas_claim_ledger.md#claim-der-support-erasure-error), and [support overlap comparison](atlas_claim_ledger.md#claim-der-support-erasure-support). The written reduction yields a smaller exact LP. Rust solves it, independently checks its primal and dual certificate, and replays the returned law on the original rows. [Derivation and verification](../dag/derivations/uniform_support_erasure/README.md).

## Fixed-prior recovery for uniform supports

- Checked [weighted overlap](atlas_claim_ledger.md#claim-der-prior-support-erasure-overlap), the [threshold bound](atlas_claim_ledger.md#claim-der-prior-support-erasure-bound), and [attainment](atlas_claim_ledger.md#claim-der-prior-support-erasure-attains). Rust sorts inclusion weights and returns the exact fixed-prior error and the selected uniform recovery kernel. [Derivation and verification](../dag/derivations/prior_support_erasure/README.md).

## Fixed-prior recovery of arbitrary erased rows

- Checked the [breakpoint identity](atlas_claim_ledger.md#claim-der-prior-erasure-marginal-interval), [weighted slope](atlas_claim_ledger.md#claim-der-prior-erasure-marginal-slope), and [allocation threshold](atlas_claim_ledger.md#claim-der-prior-erasure-marginal-optimum). Rust fills the marginal intervals exactly and returns a minimizing kernel and weighted error. [Derivation and verification](../dag/derivations/prior_erasure_marginals/README.md).

## Minimax recovery by overlap layers

- Checked that [arbitrary fills reconstruct a law with sufficient overlap](atlas_claim_ledger.md#claim-der-minimax-erasure-layer-repack), [capping preserves overlap after refill](atlas_claim_ledger.md#claim-der-minimax-erasure-layer-clip), and [overlap determines row error](atlas_claim_ledger.md#claim-der-minimax-erasure-layer-error). Rust solves the exact layer LP and replays the recovered law against the original rows. [Derivation and verification](../dag/derivations/minimax_erasure_layers/README.md).

## Least-favorable priors from the erasure layer LP

- Checked the [overlap cap from layer dual prices](atlas_claim_ledger.md#claim-der-erasure-least-favorable-overlap) and [weighted lower bound under padding](atlas_claim_ledger.md#claim-der-erasure-least-favorable-prior). Rust returns the extracted prior and minimax law after independently matching their fixed-prior and minimax values. [Derivation and verification](../dag/derivations/least_favorable_erasure/README.md).

## Fixed-prior recovery within report fibers

- Checked [conditional scaling](atlas_claim_ledger.md#claim-der-prior-fiber-recovery-scale), [decomposition](atlas_claim_ledger.md#claim-der-prior-fiber-recovery-sum), and [attainment](atlas_claim_ledger.md#claim-der-prior-fiber-recovery-minimum). Rust solves the conditional problems exactly and assembles their minimizing kernel. [Derivation and verification](../dag/derivations/prior_fiber_recovery/README.md).

## Minimax recovery within report fibers

- Checked the [overlap price bound](atlas_claim_ledger.md#claim-der-minimax-fiber-recovery-coordinate), [fiber normalization price](atlas_claim_ledger.md#claim-der-minimax-fiber-recovery-normalization), and [replayed overlap allowance](atlas_claim_ledger.md#claim-der-minimax-fiber-recovery-allowance). Rust solves the coupled overlap LP and independently replays the extracted prior. [Derivation and verification](../dag/derivations/minimax_fiber_recovery/README.md).

## Bounding the value of cross-fiber recovery

- Checked the [column repair](atlas_claim_ledger.md#claim-der-cross-fiber-dual-repair), its [minimal increase](atlas_claim_ledger.md#claim-der-cross-fiber-dual-minimal), and the [unrestricted score bound](atlas_claim_ledger.md#claim-der-cross-fiber-dual-bound). Rust extends the verified restricted dual to certify an interval for unrestricted recovery. [Derivation and verification](../dag/derivations/cross_fiber_dual_bound/README.md).

## Exact recovery by pricing omitted kernel columns

- Checked [zero-extension](atlas_claim_ledger.md#claim-der-priced-recovery-extension), [detection of a missing column](atlas_claim_ledger.md#claim-der-priced-recovery-missing), [full dual feasibility](atlas_claim_ledger.md#claim-der-priced-recovery-feasible), and [optimality](atlas_claim_ledger.md#claim-der-priced-recovery-optimal). Rust adds violated recovery columns and verifies the resulting unrestricted optimum. [Derivation and verification](../dag/derivations/priced_recovery_columns/README.md).

## A replayable decision certificate for priced recovery

- Checked [payoff clipping](atlas_claim_ledger.md#claim-der-priced-recovery-witness-clip), [report score preservation](atlas_claim_ledger.md#claim-der-priced-recovery-witness-report), and the [fine identity score](atlas_claim_ledger.md#claim-der-priced-recovery-witness-identity). Rust returns an attaining decision witness and independently replays it with the recovery kernel. [Derivation and verification](../dag/derivations/priced_recovery_certificate/README.md).

## Least-favorable priors from a matching recovery certificate

- Checked the [weighted decision bound](atlas_claim_ledger.md#claim-der-recovery-prior-certificate-weighted), the [matching-gap argument](atlas_claim_ledger.md#claim-der-recovery-prior-certificate-optimal), and [support on worst rows](atlas_claim_ledger.md#claim-der-recovery-prior-certificate-support). Rust exposes the replayed prior and row errors and compares the weighted optimum with the general recovery LP. [Derivation and verification](../dag/derivations/recovery_prior_certificate/README.md).

## Optimal recovery kernels from a matching decision certificate

- Checked the [report slack identity](atlas_claim_ledger.md#claim-der-recovery-optimality-slack), [kernel support](atlas_claim_ledger.md#claim-der-recovery-optimality-support), [residual payoff equivalence](atlas_claim_ledger.md#claim-der-recovery-optimality-coordinate), [coordinate localization](atlas_claim_ledger.md#claim-der-recovery-optimality-localization), and [decision-gap equalities](atlas_claim_ledger.md#claim-der-recovery-optimality-squeeze). Rust checks whether a supplied stochastic kernel is minimax using the verified certificate's constraints. [Derivation and verification](../dag/derivations/recovery_optimality_conditions/README.md).

## Exact minimax mixtures along a recovery segment

- Checked [residual interpolation](atlas_claim_ledger.md#claim-der-recovery-segment-residual), [upward](atlas_claim_ledger.md#claim-der-recovery-segment-up) and [downward](atlas_claim_ledger.md#claim-der-recovery-segment-down) crossings, [affine pieces](atlas_claim_ledger.md#claim-der-recovery-segment-affine), [row-bound convexity](atlas_claim_ledger.md#claim-der-recovery-segment-convex), and [piece clipping](atlas_claim_ledger.md#claim-der-recovery-segment-clip). Rust computes all minimax mixture weights exactly. [Derivation and verification](../dag/derivations/recovery_optimal_segment/README.md).

## Recovery bounds after perturbing an experiment

- Checked [row stability](atlas_claim_ledger.md#claim-der-recovery-perturbation-row), [weighted stability](atlas_claim_ledger.md#claim-der-recovery-perturbation-weighted), the [decision-gap bound](atlas_claim_ledger.md#claim-der-recovery-perturbation-decision), and the [transported bracket](atlas_claim_ledger.md#claim-der-recovery-perturbation-bracket). Rust validates the old certificate and replays its decision and recovery sides on the new rows. [Derivation and verification](../dag/derivations/recovery_perturbation_bounds/README.md).

## Signed payoff changes in recovery certificates

- Checked [payoff oscillation](atlas_claim_ledger.md#claim-der-recovery-directional-oscillation), [optimal report-score change](atlas_claim_ledger.md#claim-der-recovery-directional-report), and the [directional gap bound](atlas_claim_ledger.md#claim-der-recovery-directional-gap). Rust transports the original decision certificate using the signed changes in its payoff scores. [Derivation and verification](../dag/derivations/recovery_directional_perturbation/README.md).

## Adaptive queries within a correction window

- Checked the [timed recurrence](atlas_claim_ledger.md#claim-der-correction-window-recurrence), [branch time](atlas_claim_ledger.md#claim-der-correction-window-branch), [constant query elimination](atlas_claim_ledger.md#claim-der-correction-window-constant), [strict deadline](atlas_claim_ledger.md#claim-der-correction-window-deadline), [enclosure monotonicity](atlas_claim_ledger.md#claim-der-correction-window-earlier), and [branch margin](atlas_claim_ledger.md#claim-der-correction-window-safe). Rust returns a minimum-time plan or a refusal under the supplied enclosure. [Derivation and verification](../dag/derivations/correction_window_enclosure/README.md).

## Indistinguishable worlds and permanent query refusal

- Checked [shared evaluation](atlas_claim_ledger.md#claim-der-query-obstruction-eval), [pair refusal](atlas_claim_ledger.md#claim-der-query-obstruction-refusal), [fiber midpoints](atlas_claim_ledger.md#claim-der-query-obstruction-midpoint), [panel replay](atlas_claim_ledger.md#claim-der-query-obstruction-replay), and the [full-panel converse](atlas_claim_ledger.md#claim-der-query-obstruction-converse). Rust finds and verifies the incompatible pair from a supplied table and permission mask. [Derivation and verification](../dag/derivations/query_obstruction_witness/README.md).

## Adaptive planning with state-changing interventions

- Checked [bounded feasibility](atlas_claim_ledger.md#claim-der-intervention-planning-recurrence), [successor membership](atlas_claim_ledger.md#claim-der-intervention-planning-successor), [forbidden actions](atlas_claim_ledger.md#claim-der-intervention-planning-forbidden), and [worst-branch cost](atlas_claim_ledger.md#claim-der-intervention-planning-cost). Rust finds a minimum-cost plan for the finite action model and separately verifies its reachable branches. [Derivation and verification](../dag/derivations/action_dependent_query_planning/README.md).

## Horizon-independent refusal for intervention planning

- Checked [closed refusal](atlas_claim_ledger.md#claim-der-intervention-refusal-closed), [complement closure](atlas_claim_ledger.md#claim-der-intervention-refusal-complement), and [descending rank feasibility](atlas_claim_ledger.md#claim-der-intervention-refusal-rank). Rust returns a least action horizon disregarding cost or a replayable closed refusal. [Derivation and verification](../dag/derivations/intervention_refusal_certificate/README.md).

## Minimum worst-case cost without a prescribed intervention horizon

- Checked the [finite-plan lower bound](atlas_claim_ledger.md#claim-der-intervention-cost-lower) and [exactness of ranked cost labels](atlas_claim_ledger.md#claim-der-intervention-cost-exact). Rust computes and replays an optimal-cost certificate for every nonempty belief. [Derivation and verification](../dag/derivations/intervention_cost_certificate/README.md).

## Intervention planning with multiple possible successors

- Checked the [deterministic embedding](atlas_claim_ledger.md#claim-der-intervention-support-deterministic), [feasibility under support restriction](atlas_claim_ledger.md#claim-der-intervention-support-restrict), and [refusal under support expansion](atlas_claim_ledger.md#claim-der-intervention-support-refusal). Rust uses reachable successor masks in every planner and certificate replay. [Derivation and verification](../dag/derivations/intervention_transition_support/README.md).

## Lifting intervention plans through a state abstraction

- Checked [successor coverage](atlas_claim_ledger.md#claim-der-intervention-abstraction-successor), [bounded transfer](atlas_claim_ledger.md#claim-der-intervention-abstraction-feasible), and the [distortion allowance](atlas_claim_ledger.md#claim-der-intervention-abstraction-tolerance). Rust checks the abstraction, solves on the projected belief, and replays the resulting tree. [Derivation and verification](../dag/derivations/intervention_abstraction/README.md).

## Exact intervention quotients

- Checked [successor images](atlas_claim_ledger.md#claim-der-exact-intervention-quotient-child), [permission equivalence](atlas_claim_ledger.md#claim-der-exact-intervention-quotient-permission), and [bounded feasibility equivalence](atlas_claim_ledger.md#claim-der-exact-intervention-quotient-feasible). Rust checks exactness and uses the quotient to solve bounded plans and unrestricted minimax cost. [Derivation and verification](../dag/derivations/exact_intervention_quotient/README.md).

## Computing the coarsest exact intervention quotient

- Checked [one-step preservation](atlas_claim_ledger.md#claim-der-coarsest-intervention-quotient-split), [stable realization](atlas_claim_ledger.md#claim-der-coarsest-intervention-quotient-stable), [round bounds](atlas_claim_ledger.md#claim-der-coarsest-intervention-quotient-limit), and [preservation across rounds](atlas_claim_ledger.md#claim-der-coarsest-intervention-quotient-coarsest). Rust computes and checks the resulting value-preserving quotient. [Derivation and verification](../dag/derivations/coarsest_intervention_quotient/README.md).

## Distinguishing certificates for intervention quotients

- Checked [value exclusion](atlas_claim_ledger.md#claim-der-intervention-distinction-value), [outcome exclusion](atlas_claim_ledger.md#claim-der-intervention-distinction-outcome), [first-split witnesses](atlas_claim_ledger.md#claim-der-intervention-distinction-first), and [exclusion at every round](atlas_claim_ledger.md#claim-der-intervention-distinction-round). Rust reports and replays the first distinction for states that cannot be merged. [Derivation and verification](../dag/derivations/intervention_distinguishing_certificates/README.md).

## State-changing interventions within a correction window

- Checked the [integral deadline](atlas_claim_ledger.md#claim-der-intervention-window-deadline), [prefix cost](atlas_claim_ledger.md#claim-der-intervention-window-prefix), and [margin preservation](atlas_claim_ledger.md#claim-der-intervention-window-margin). Rust solves and independently replays intervention plans within the supplied enclosure. [Derivation and verification](../dag/derivations/intervention_correction_window/README.md).

## Intervention planning with per-action error enclosures

- Checked [action endpoints](atlas_claim_ledger.md#claim-der-intervention-enclosure-segment), [monotone updates](atlas_claim_ledger.md#claim-der-intervention-enclosure-update), [monotone plan validity](atlas_claim_ledger.md#claim-der-intervention-enclosure-plan), and [recurrence equivalence](atlas_claim_ledger.md#claim-der-intervention-enclosure-recurrence). Rust handles a certified post-action bound independently on each reachable branch. [Derivation and verification](../dag/derivations/intervention_enclosure_updates/README.md).

## Exact starting-error limit for bounded interventions

- Proved [branch trimming](atlas_claim_ledger.md#claim-der-intervention-threshold-child), [action intersection](atlas_claim_ledger.md#claim-der-intervention-threshold-action), [finite choice](atlas_claim_ledger.md#claim-der-intervention-threshold-choice), [exact feasibility](atlas_claim_ledger.md#claim-der-intervention-threshold-feasible), and [the largest integer](atlas_claim_ledger.md#claim-der-intervention-threshold-integral). Rust computes the limit once for the supplied belief and budgets. [Derivation and verification](../dag/derivations/intervention_enclosure_threshold/README.md).

## Earliest feasible deadline for bounded interventions

- Proved [time monotonicity](atlas_claim_ledger.md#claim-der-intervention-deadline-monotone), [verification at the preceding tick](atlas_claim_ledger.md#claim-der-intervention-deadline-adjacent), [refusal at the ceiling](atlas_claim_ledger.md#claim-der-intervention-deadline-ceiling), [bisection correctness](atlas_claim_ledger.md#claim-der-intervention-deadline-bisection), and [attainment by a valid tree](atlas_claim_ledger.md#claim-der-intervention-deadline-plan). Rust reconstructs a plan and checks its deadline by replay and threshold evaluation. [Derivation and verification](../dag/derivations/intervention_enclosure_deadline/README.md).

## Earliest feasible deadline for bounded interventions

- Proved [time monotonicity](atlas_claim_ledger.md#claim-der-intervention-deadline-monotone), [verification at the preceding tick](atlas_claim_ledger.md#claim-der-intervention-deadline-adjacent), [refusal at the ceiling](atlas_claim_ledger.md#claim-der-intervention-deadline-ceiling), [bisection correctness](atlas_claim_ledger.md#claim-der-intervention-deadline-bisection), and [attainment by a valid tree](atlas_claim_ledger.md#claim-der-intervention-deadline-plan). Rust reconstructs a plan and checks its deadline by replay and threshold evaluation. [Derivation and verification](../dag/derivations/intervention_enclosure_deadline/README.md).

## Coboundary defect and cochain exactness

- Reviewed [the one-way face obstruction](atlas_claim_ledger.md#claim-src-9892de7110229795-791b95fb85cf) and [the claimed converse](atlas_claim_ledger.md#claim-src-f8e0fbd71895c92b-4040b602699a). Lean proves alternating cancellation and checks a closed cochain with no potential. Rust constructs and replays edge potentials or closed walks with nonzero circulation. [Derivation and verification](../dag/derivations/cochain_exactness/README.md).

## Delayed delivery and coboundary defect

- Reviewed the [latency claim](atlas_claim_ledger.md#claim-src-74fd71947d3d8c09) and the [hold and reordering claim](atlas_claim_ledger.md#claim-src-7753ecc0d5638106-aea1fb812d6b). Lean proves the signed mismatch identity and refutes a schedule-only guarantee. Rust evaluates the exact defect from supplied face values and timestamps. [Derivation and verification](../dag/derivations/delayed_cochain_defect/README.md).

## Closure under simplicial rewiring

- Reviewed the [dynamic rewiring claim](atlas_claim_ledger.md#claim-src-1818bd9496b9774a). Lean proves the exact closure conditions and checks two attachments with different outcomes for one fixed cochain. Rust audits retained and added cells using exact face sums. [Derivation and verification](../dag/derivations/cochain_rewiring/README.md).

## First stopping tick for joint reports

- Reviewed [the product carrier](atlas_claim_ledger.md#claim-src-40834c44558ba2ce) and [the joint horizon](atlas_claim_ledger.md#claim-src-40834c44558ba2ce-fb8b448ab51a). Lean proves the first-trigger bound and its attainment. Rust detects and verifies the earliest refusal or repeat in a supplied prefix. [Derivation and verification](../dag/derivations/joint_report_stopping/README.md).

## Strict ranking by reports

- Reviewed [the grounding condition](atlas_claim_ledger.md#claim-claim-1edb6726b872dd29) and [the collision obstruction](atlas_claim_ledger.md#claim-claim-1736711fab091c33). Lean proves that a finite report-only ranking exists precisely on distinct reports. Rust returns the index rank or a replayable collision. [Derivation and verification](../dag/derivations/report_grounded_ranking/README.md).

## Shared ranking across report traces

- Proved that [combined precedence constraints](atlas_claim_ledger.md#claim-der-shared-report-rank-traces) admit one report ranking exactly when they are acyclic. Lean checks [pairwise compatibility with joint failure](atlas_claim_ledger.md#claim-der-shared-report-rank-pairwise). Rust constructs and verifies a rank or directed cycle. [Derivation and verification](../dag/derivations/shared_report_ranking/README.md).

## Report order descent and first failed comparison

- Reviewed [the descent step](atlas_claim_ledger.md#claim-claim-3ca53159baaf3fa0-6202cbd96635) and [the archived horizon](atlas_claim_ledger.md#claim-claim-8b5fb2358c37c614). Lean checks factorization, strictness, the source-index bound, and the [correction about repeated reports](atlas_claim_ledger.md#claim-src-c0eda08e045012ff). Rust validates the finite quotient and finds the first failed comparison. [Derivation and verification](../dag/derivations/report_order_descent/README.md).

## Combined report and budget bound for admission

- Reviewed [the archived composite claim](atlas_claim_ledger.md#claim-src-1ed7c37b2ee1d286) and [the charging premise](atlas_claim_ledger.md#claim-src-1b212c011820574e-b78711ed27d7). Lean proves the [combined source-tick bound](atlas_claim_ledger.md#claim-der-combined-admission-min) and its attainment. Rust checks both constraints on each transition. [Derivation and verification](../dag/derivations/combined_admission_horizon/README.md).

## Admission with interleaved charged and uncharged steps

- Reviewed [the charged-event bound](atlas_claim_ledger.md#claim-src-e2cd9a93ffdeb380) and [the purification-only scope](atlas_claim_ledger.md#claim-src-0093444aa805daa9-1a7e0371dca8). Lean proves the [mixed bound](atlas_claim_ledger.md#claim-der-mixed-admission-min) and its sharpness, and checks a zero-budget counterexample when uncharged steps are unrestricted. Rust replays both allowances. [Derivation and verification](../dag/derivations/mixed_admission_budget/README.md).

## Latency endpoint agreement and warm-up

- Reviewed [the endpoint criterion](atlas_claim_ledger.md#claim-src-4b4cea315c40b21f) and [the alternating trace](atlas_claim_ledger.md#claim-src-ae0ce5016168b745-4ab0c72a2a56). Lean proves periodicity on full windows and constancy under all clipped comparisons with positive fixed lag. Rust replays directed comparisons with either warm-up rule. [Derivation and verification](../dag/derivations/latency_endpoints/README.md).

## Coverage of time-varying endpoint comparisons

- Reviewed [the withdrawn refusal bound](atlas_claim_ledger.md#claim-src-ae0ce5016168b745). Lean proves that [comparison connectivity forces equality](atlas_claim_ledger.md#claim-der-latency-coverage-iff) and supplies a changing-lag counterexample. Rust computes the comparison components and checks the exact classification against binary labellings. [Derivation and verification](../dag/derivations/latency_comparison_coverage/README.md).

## Bounded staleness and seed report coverage

- Reviewed [the withdrawn staleness bound](atlas_claim_ledger.md#claim-src-1128dc13bb507001). Lean proves the [seed product bound](atlas_claim_ledger.md#claim-der-latency-deadline-product) and checks [three admitted steps at staleness three](atlas_claim_ledger.md#claim-der-latency-deadline-counterexample). Rust replays the source ancestry. [Derivation and verification](../dag/derivations/latency_detection_deadline/README.md).

## Serial hold-and-sync admission horizon

- Reviewed the [count bound](atlas_claim_ledger.md#claim-src-7f7d352a1dd7fa71-2cec724a4995), [refusal timing](atlas_claim_ledger.md#claim-src-7f7d352a1dd7fa71-d099dcd0af70), and the [archived count and time](atlas_claim_ledger.md#claim-src-a53ca55f8873fba2-b035ee266bb1) and [terminal](atlas_claim_ledger.md#claim-src-a53ca55f8873fba2-287b8dd33f81) entries. Lean proves the [sharp serial horizon](atlas_claim_ledger.md#claim-der-hold-sync-bound) under explicit decision deadlines. Rust replays stable windows and finds an improving candidate with an unstable interior. [Derivation and verification](../dag/derivations/hold_sync_horizon/README.md).

## Uniform-lag synchronous promotion horizon

- Reviewed the [deadline](atlas_claim_ledger.md#claim-claim-d79e5c9f466ccb38-c47e3d2dbc05), the [uniform coverage argument](atlas_claim_ledger.md#claim-src-7f7d352a1dd7fa71-a8b26d6b23f2), and the [terminal condition](atlas_claim_ledger.md#claim-src-337ea009047a412d-c9627110f469). Lean proves the [sharp destination-tick bound](atlas_claim_ledger.md#claim-der-uniform-sync-bound) and checks the effect of warm-up. Rust verifies the first non-admission with skipped, clipped, and undefined views. [Derivation and verification](../dag/derivations/uniform_sync_horizon/README.md).

## Finite-stream seed product under heterogeneous staleness

- Reviewed the [earlier-copy premise](atlas_claim_ledger.md#claim-src-7f7d352a1dd7fa71-4c14f8759a1e), [seed coverage](atlas_claim_ledger.md#claim-src-7f7d352a1dd7fa71-011650ebbe73), and [joint count](atlas_claim_ledger.md#claim-src-7f7d352a1dd7fa71-754d828c1d9e). Lean proves the [exact finite-stream product](atlas_claim_ledger.md#claim-der-seed-palette-product) and its carrier corollary. Rust checks the seed ancestry and computes the product and first collision. [Derivation and verification](../dag/derivations/finite_stream_seed_product/README.md).

## Declared coverage under live rewiring

- Reviewed the [declared coverage obligation](atlas_claim_ledger.md#claim-src-3c5ea8e8dabfb68f-1bfef6892354), [live projection](atlas_claim_ledger.md#claim-src-473c2dec15c8137c-42b874a40e7b), and [view age claim](atlas_claim_ledger.md#claim-src-39299689c08a7609-eae60c486899). Lean proves [when a live zero transfers universally](atlas_claim_ledger.md#claim-der-declared-coverage-transfer) and checks the older-view counterexample. Rust reports declared and live outcomes from the same evidence. [Derivation and verification](../dag/derivations/declared_coverage_audit/README.md).

## First covered report change and joint stopping

- Reviewed the [change and return argument](atlas_claim_ledger.md#claim-src-c4beac074641a319-9662021ab420), [terminal scope](atlas_claim_ledger.md#claim-src-c4beac074641a319-7260037844a6), and [product collision horizon](atlas_claim_ledger.md#claim-src-39299689c08a7609). Lean proves detection at the [first changed destination](atlas_claim_ledger.md#claim-der-first-covered-change-first) with eligible views. Rust replays the archived two-node example and a local return that still passes the joint test. [Derivation and verification](../dag/derivations/first_covered_change/README.md).

## Entailment of declared comparisons

- Reviewed the [common-source condition](atlas_claim_ledger.md#claim-src-7f7d352a1dd7fa71-c371f5242875) and linked the [declared coverage obligation](atlas_claim_ledger.md#claim-src-3c5ea8e8dabfb68f-1bfef6892354) to [exact comparison entailment](atlas_claim_ledger.md#claim-der-comparison-entailment-exact). Lean gives the per-stream path criterion and the separate delivery condition. Rust returns every unforced required equality and a component labeling. [Derivation and verification](../dag/derivations/declared_comparison_entailment/README.md).

## Agreement and mismatch evidence

- Reviewed the [required mismatch route](atlas_claim_ledger.md#claim-src-e4b537d234908ad4-4dc77111d3c7), [undefined-view route](atlas_claim_ledger.md#claim-src-e4b537d234908ad4-961c55fed6bb), and [omitted mismatch statement](atlas_claim_ledger.md#claim-src-c884fd15b8708a0f-00842a6b1f53). Lean checks [when a mismatch is forced](atlas_claim_ledger.md#claim-der-mixed-comparisons-mismatch) and its effect on the defect. Rust classifies each required pair from the supplied equalities and inequalities. [Derivation and verification](../dag/derivations/comparison_evidence/README.md).

## Parity of binary comparison evidence

- Reviewed the [alternating lag-two correction](atlas_claim_ledger.md#claim-rev-6b2a7bfefed6d7a75df9). Lean proves [exact binary consistency](atlas_claim_ledger.md#claim-der-binary-parity-consistency) and the [forced comparison criterion](atlas_claim_ledger.md#claim-der-binary-parity-exact). Rust constructs a model or returns an independently checkable odd closed walk. [Derivation and verification](../dag/derivations/binary_comparison_parity/README.md).

## Comparison evidence over a finite report alphabet

- Reviewed the [positive endpoint defect criterion](atlas_claim_ledger.md#claim-claim-b2b0058c76dcadf6). Lean proves the [quotient coloring equivalence](atlas_claim_ledger.md#claim-der-finite-comparisons-coloring), exact forcing criteria, and the three-label diamond example. Rust checks arbitrary finite palettes by exact search. [Derivation and verification](../dag/derivations/finite_comparison_alphabet/README.md).

## Minimum joint comparison defect

- Reviewed the [declared overlap indicators](atlas_claim_ledger.md#claim-src-5443f65f7a9d8317), [directed mismatch sum](atlas_claim_ledger.md#claim-src-61f70c68729da937), and [promotion condition](atlas_claim_ledger.md#claim-src-8e7ac73b16fc34b2). Lean proves the [defect budget equivalence](atlas_claim_ledger.md#claim-der-joint-defect-budget). Rust finds the exact minimum across shared assignments and replays the pairwise feasibility counterexample. [Derivation and verification](../dag/derivations/joint_comparison_defect/README.md).

## Weighted indicator and profile defects

- Reviewed the [archived defect formula](atlas_claim_ledger.md#claim-src-0709a9f58e8786ef) and [synchronous gate](atlas_claim_ledger.md#claim-src-e4b537d234908ad4). Lean checks the [weighted profile zero criterion](atlas_claim_ledger.md#claim-der-weighted-defect-profile-zero) and the two-profile reduction. Rust minimizes both exact rational objectives. [Derivation and verification](../dag/derivations/weighted_profile_defect/README.md).

## Parity and exact gluing defect of the archived 18-ray table

- Reviewed the [archived exact defect claim](atlas_claim_ledger.md#claim-claim-375050d54a50db73), [earlier matching](atlas_claim_ledger.md#claim-src-d9c47dd4b204a528-a0cb93efb299), and [one-click scope](atlas_claim_ledger.md#claim-rev-837c3bde65799ba18ab6). Lean proves the [parity obstruction](atlas_claim_ledger.md#claim-der-archived-ray-archived-odd) and both witnesses. Rust checks the row permutation and exhaustively replays the declared choices. [Derivation and verification](../dag/derivations/archived_ray_parity/README.md).

## Rational CHSH repair and contextual fraction

- Corrected the [archived isotropic mixture](atlas_claim_ledger.md#claim-src-333067e8b20cedbb-70bbad120ae8) and verified the [unweighted repair cost of \(4/5\)](atlas_claim_ledger.md#claim-der-rational-chsh-isotropic-distance). Closed the [earlier contextual-fraction equality](atlas_claim_ledger.md#claim-der-rational-chsh-asymmetric-mass) at \(47/125\) and verified that model's unweighted repair cost of \(94/125\). Rust replays the certificates on both fixtures and 1,001 rational inputs in the proved domain. [Derivation and verification](../dag/derivations/rational_chsh_gluing/README.md).

## Binary graph boundaries and the exact one-click condition

- Verified the [archived all-ones obstruction](atlas_claim_ledger.md#claim-der-context-boundary-archive-nonboundary) and proved the [optimal boundary distance](atlas_claim_ledger.md#claim-der-context-boundary-minimum) for every finite context graph. A [four-vertex star](atlas_claim_ledger.md#claim-der-context-boundary-star-exact) shows why solvable parity conditions alone do not settle exact one-click gluing. [Derivation and verification](../dag/derivations/context_graph_boundary/README.md).

## Exact one-click defect under restricted support

- Proved the [matching formula](atlas_claim_ledger.md#claim-der-one-click-matching-exact). The minimum is the number of contexts minus twice the largest matching of mutually allowed rays. A [symmetric restriction](atlas_claim_ledger.md#claim-der-one-click-matching-archive-three) on the archived graph increases its minimum from one to three while keeping a legal choice at every context. Rust checks optimality against direct enumeration on all 4,096 incidence masks on four contexts. [Derivation and verification](../dag/derivations/one_click_matching/README.md).

## State-dependent Born support of the archived 18 rays

- Corrected the [archive's full-support inference](atlas_claim_ledger.md#claim-src-77ac43bc4c090495-eea04a56b525). Lean checks [five matchings](atlas_claim_ledger.md#claim-der-archived-born-panel) and their [1,024 transversals](atlas_claim_ledger.md#claim-der-archived-born-transversals). Every support satisfying the [rank condition](atlas_claim_ledger.md#claim-der-archived-born-rank-defect) retains minimum defect one. Lean and Rust check the Gaussian-rational Born case, and the written positive-operator argument covers arbitrary complex states for these projectors. [Derivation and verification](../dag/derivations/archived_born_support/README.md).

## Deterministic gluing on finite support covers

- Proved [zero minimum iff global support](atlas_claim_ledger.md#claim-der-finite-gluing-zero-global) and [when one containing context suffices for a restriction](atlas_claim_ledger.md#claim-der-finite-gluing-local-projection). The solver distinguishes empty local supports from positive minima. Rust matches exhaustive enumeration on all 4,096 binary support triples on a three-context cycle. [Derivation and verification](../dag/derivations/finite_support_gluing/README.md).

## Exact probabilistic gluing repair

- Verified the [standard-form objective](atlas_claim_ledger.md#claim-der-prob-gluing-lp-exact) and the [zero-budget criterion for a positive extension](atlas_claim_ledger.md#claim-der-prob-gluing-lp-zero). Rust returns and replays a joint law and its dual certificate. The generic solver reproduces both archived CHSH repair optima. [Derivation and verification](../dag/derivations/probabilistic_gluing/README.md).

## Deterministic gluing under running intersection

- Proved [global support](atlas_claim_ledger.md#claim-der-join-gluing-supported) and [zero minimum overlap defect](atlas_claim_ledger.md#claim-der-join-gluing-zero) for running-intersection forests with directional parent-to-child support transfer. Rust validates the certificate and constructs the assignment. The tests check all 4,096 binary support triples on a chain and replay the cyclic obstruction. [Derivation and verification](../dag/derivations/running_intersection_gluing/README.md).

## Probabilistic gluing under running intersection

- Proved [separator agreement is necessary](atlas_claim_ledger.md#claim-der-prob-join-necessary) and [suffices on the declared running-intersection order](atlas_claim_ledger.md#claim-der-prob-join-forest). The conditional coupling preserves both marginals, including zero-mass fibers. Rust constructs an exact factored joint law that allows atom lookup without allocating a global table. [Derivation and verification](../dag/derivations/probabilistic_running_intersection/README.md).

## Exact priced repair on an odd-parity binary cycle

- Proved the [sharp priced repair](atlas_claim_ledger.md#claim-der-odd-cycle-minimum) using single-loss complementary assignments on cycles of arbitrary length. Corrected the [archived CHSH overlap sentence](atlas_claim_ledger.md#claim-src-20baa374e3af3853-d59cc37bf462). Rust constructs the sparse joint witness and reproduces both archived CHSH repair costs. [Derivation and verification](../dag/derivations/odd_cycle_repair/README.md).

## Exact joint feasibility on symmetric binary cycles

- Proved the [exact prefix interval](atlas_claim_ledger.md#claim-der-cycle-feasibility-interval-exact) for reachable odd-parity probabilities and the [complete cycle criterion](atlas_claim_ledger.md#claim-der-cycle-feasibility-criterion). Rust constructs a factored law on feasible inputs and returns the positive minimum odd mass when no joint law exists. [Derivation and verification](../dag/derivations/binary_cycle_feasibility/README.md).

## Exact priced repair for symmetric binary cycle tables

- Identified the [minimum odd mass](atlas_claim_ledger.md#claim-der-cycle-repair-parity-distance) with the clipped deficit of the nearest odd template and proved the [complete priced optimum](atlas_claim_ledger.md#claim-der-cycle-repair-optimum). Rust returns a closest odd template and a factored joint law for the minimally repaired table. [Derivation and verification](../dag/derivations/complete_cycle_repair/README.md).

## Exact contextual fraction on symmetric binary cycles

- Proved the [maximum local weight](atlas_claim_ledger.md#claim-der-cycle-fraction-optimum) and constructed an attaining split with a normalized residual that has uniform singleton marginals. Rust replays the decomposition on all 125 quarter-grid triangle profiles and reproduces both archived CHSH contextual fractions. [Derivation and verification](../dag/derivations/cycle_contextual_fraction/README.md).

## Exact joint feasibility on binary cycles with arbitrary singleton marginals

- Proved the [exact anchor-mass interval](atlas_claim_ledger.md#claim-der-biased-cycle-intervals) and the [cycle closing criterion](atlas_claim_ledger.md#claim-der-biased-cycle-criterion) for arbitrary rational binary edge tables with consistent singleton marginals. Rust either constructs the factored joint law or returns the interval excluding the required closing mass. [Derivation and verification](../dag/derivations/biased_cycle_feasibility/README.md).

## Edge-disagreement criterion for binary cycles

- Proved the [exact disagreement interval](atlas_claim_ledger.md#claim-der-biased-parity-interval) and [invariance of joint feasibility at fixed edge disagreement rates](atlas_claim_ledger.md#claim-der-biased-parity-invariance) for locally consistent binary cycles. Rust computes the attained minimum closing disagreement without building the joint law. [Derivation and verification](../dag/derivations/biased_cycle_parity_reduction/README.md).

## Exact probabilistic repair by cover components

- Proved that [component minima add](atlas_claim_ledger.md#claim-der-component-repair-partition-cost) and [optimality is determined by the component projections](atlas_claim_ledger.md#claim-der-component-repair-projections-optimal). Rust discovers cover components, returns independently replayable certificates, and stores the attaining law as a product of the component laws. [Derivation and verification](../dag/derivations/componentwise_probabilistic_repair/README.md).

## Exact probabilistic repair for two contexts

- Proved the [exact separator formula](atlas_claim_ledger.md#claim-der-prob-sep-exact) for the sum of the two entrywise \(L_1\) repair costs. Rust preserves the left table, reweights the right fibers, and returns an attaining factored joint law. A fixture checks the value against the full exact LP and replays both marginals directly. [Derivation and verification](../dag/derivations/two_context_probabilistic_repair/README.md).

## Fractional separator bounds for a finite cover

- Proved the [weighted repair lower bound](atlas_claim_ledger.md#claim-der-prob-packing-repair) and the [price upper bound on fractional packing](atlas_claim_ledger.md#claim-der-prob-packing-prices). Rust optimizes the supplied pairs and independently replays both witnesses. A triangle gives a fractional bound of three, an integral bound of two, and an exact full repair cost of four. [Derivation and verification](../dag/derivations/fractional_separator_packing/README.md).

## Exact repair on a cover with a common separator

- Proved that [a separator optimum lifts to a joint optimum](atlas_claim_ledger.md#claim-der-prob-common-sep-optimum) and checked [the supporting-slope certificate](atlas_claim_ledger.md#claim-der-prob-common-sep-verified). Rust solves the weighted separator objective and returns a factored joint law. The ternary fixture checks the unweighted optimum against the full rational LP and exhibits coordinatewise medians whose sum is zero. [Derivation and verification](../dag/derivations/common_separator_probabilistic_repair/README.md).

## Exact repair with local tables on a running-intersection cover

- Proved [equality of feasible repair budgets](atlas_claim_ledger.md#claim-der-prob-forest-repair-budget) for joint laws and normalized tables on a certified running-intersection order. Rust solves the weighted local-table LP, independently replays its certificate and reconstructs a factored joint witness. [Derivation and verification](../dag/derivations/running_intersection_local_repair/README.md).

## Exact repair on a supplied decomposition into bags

- Proved [equality of bag and joint repair budgets](atlas_claim_ledger.md#claim-der-prob-bag-repair-budget) when each observed context lies in an assigned bag of a running-intersection forest. Rust validates the assignments, scores each projected observation, and recovers both archived CHSH optima with exact certificate replay. [Derivation and verification](../dag/derivations/bag_decomposed_probabilistic_repair/README.md).

## Constructing probabilistic repair bags by elimination

- Proved that [variable elimination yields a running-intersection plan and a host for every observation](atlas_claim_ledger.md#claim-der-prob-elimination-cover). Rust generates the bags from a supplied order, checks their size bound, and uses them to reproduce the archived \(94/125\) CHSH repair with certificate and joint-marginal replay. [Derivation and verification](../dag/derivations/elimination_bags_probabilistic_repair/README.md).

## Fill-free elimination

- Added the checked statements, their dependencies, and the executable evidence. [Derivation](../dag/derivations/fill_free_elimination/README.md).

## Proof, evidence, and outstanding obligations

- Added the checked statements, their dependencies, and the executable evidence. [Derivation](../dag/derivations/proof_knowledge_obligations/README.md).

## The minimum recursive improvement trace

- Added the checked statements, their dependencies, and the executable evidence. [Derivation](../dag/derivations/minimum_rsi/README.md).
