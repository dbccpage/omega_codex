# OWE-10601 · Which earlier terms would select the scalar quantum walk?

[Grade 5 acceptance tests and results](grade5_targets.md)

**Grade 5 · Open proof obligation · Six-month research program**

[Current campaign results, counterexamples and replay commands](campaign.md)

Can the earlier reconstruction select one Gaussian-rational amplitude per site on a cycle, the translation-invariant nearest-neighbour update, the squared norm and the wrapped graph distance? Each choice has observable consequences. The first experiment is to hold the proposed common terms fixed and try to change just one of them.

## Starting evidence and terms

DER-12602 gives finite propagation and excludes scalar mixing on periods p ≥ 5 under its tap and norm conditions. The small-period controls at p=3 and p=4 do mix. DER-14702 gives zero cycle rank for scalar shift histories and a two-component unitary Pythagorean walk with a nonzero diamond class. Its spinor result supplies a powerful comparison once the two walks have been put on the same interface. [Current DAG statement](https://github.com/dbccpage/omega_codex/blob/bb729bda59a7a25071440f5d85a99ef2e1c3296a/dag/derivation_dag.json#L128635)

OWE-01 supplies `S0_lean_core_host`. OWE-10601 supplies terms to DER-12602 and DER-14702. Their consequences can test a reconstruction but using their architecture as an upstream premise would be circular. Distinguish site topology, internal dimension and coefficient field, update, norm, and metric. List any extra term used to select a representative up to relabelling, phase or units.

The completed Agent 1 effort worksheet records row 486 as Grade 5 (frontier, open-ended). Its recorded basis is reproduced here from `agent-1-graded.tsv` (SHA-256 `e39066eb3d18de05ddf1caf8220537ebe95b2b249b05dbbb203cbd1f436d7458`). The repository worksheet supplies the corresponding assignment. [Assignment row 486](https://github.com/dbccpage/omega_codex/blob/bb729bda59a7a25071440f5d85a99ef2e1c3296a/dag/derivations/integration/effort_review_4x550/agent-1.tsv#L487) · [Grading rubric](https://github.com/dbccpage/omega_codex/blob/bb729bda59a7a25071440f5d85a99ef2e1c3296a/dag/derivations/integration/effort_review_4x550/README.md#grading-scale)

> The scalar-versus-spinor contrast is established on chosen architectures, while the earlier terms supply no selection of this carrier, norm, update and metric.

**Proof and replay owners.** [Scalar result and small-period controls](https://github.com/dbccpage/omega_codex/blob/bb729bda59a7a25071440f5d85a99ef2e1c3296a/dag/derivations/09_information/scalar_walk_no_mixing/README.md) · [Scalar proof](https://github.com/dbccpage/omega_codex/blob/bb729bda59a7a25071440f5d85a99ef2e1c3296a/lean4/WitnessedDifference/ScalarWalkNoMixing.lean) · [Spinor and graph owners](https://github.com/dbccpage/omega_codex/blob/bb729bda59a7a25071440f5d85a99ef2e1c3296a/lean4/WitnessedDifference/ScalarWalkStepCohomology.lean) · [Exact Rust fixtures](https://github.com/dbccpage/omega_codex/blob/bb729bda59a7a25071440f5d85a99ef2e1c3296a/code/rust/src/checks/checks_g02/tests/test_scalar_walk_no_mixing.rs)

## Before the first proof attempt

Start at `10601-A`. Freeze the cycle, time steps, preparations, interventions, site-mass readout and permitted changes of coordinates. At period five, the localized scalar right shift gives (0,1,0,0,0). The coin with rows (3/5,4/5) and (−4/5,3/5), followed by opposite shifts, gives (0,9/25,0,0,16/25). These are distinguishable dynamics. For a rank test use J(f)=(f,0) and V=U⊕U. Then VᵗJ=JUᵗ for every allowed scalar preparation and time. A preparation or intervention that reaches the hidden sector changes that comparison. Audit minimal reachable dimension separately. [Search tasks and return terms](../integration/grade5_directed_search/README.md)

For a nonempty finite scalar support with extreme tap separation d>0, the lag-d coefficient of U†U has one extreme product when p>2d. Attempt the contradiction with unitarity on a nonzero coefficient domain with no zero divisors and an injective involution. Preserve the period-three/four aliasing controls. This approach concerns no-mixing on a supplied architecture.

- **Comparing different tasks.** A scalar cycle and an unrestricted integer spinor line do not yet provide a separating pair on one interface. Align period, inputs, site observations, time and conservation first.
- **Unintended uniqueness.** A positive scalar multiple of a conserved norm is conserved too. Treat normalization and the length of an edge as separate terms and distinguish equality from equivalence up to scale.
- **A small-period success generalizes badly.** Keep the p=3 and p=4 counterexamples in every test run, and prove any use of p≥5 at the precise coefficient-separation step.

## Weekly milestones

Plan for 26 weeks, Monday 23 November 2026 through Sunday 23 May 2027. Dates are Friday review targets. Each row describes evidence to bring to that review. At week 8 decide whether a source term selects the architecture or whether to pursue the matched-model comparison.

| Week | Review by | Expected evidence |
| --- | --- | --- |
| 1 | 2026-11-27 | Freeze preparations, time, observation and intervention operations, candidate models and equivalence. Trace sites, field, dimension, norm and edge length to a source or a supplied term (10601-A). |
| 2 | 2026-12-04 | Define the common experiment at fixed p: localized input, displacement, site mass, total mass, and time. Specify precisely how to embed that input in the two architectures. |
| 3 | 2026-12-11 | Reproduce the p=3 rational three-tap mixer and the p=4 complex two-tap mixer. Save their exact adjoint products and the offset collisions. |
| 4 | 2026-12-18 | Build the ten period-five columns with exact arithmetic and check both adjoint products. Record the scalar and coined mass vectors for the same localized input (10601-B). |
| 5 | 2026-12-25 | Identify the earlier operation that could generate a cycle of sites. Exhibit its action and stabilizer, or record the missing action and treat the cycle as supplied. |
| 6 | 2027-01-01 | Translate periodicity and time translation into a common state interface. Check that the existing periodic spinor update descends to that interface. |
| 7 | 2027-01-08 | Embed f as (f,0) in U⊕U and compare the complete allowed site-mass traces. Check both model memberships and name an intervention that would break the comparison (10601-C). |
| 8 | 2027-01-15 | Decide whether an earlier rule actually selects rank one or the Gaussian rationals. If all available rules admit the alternative, pursue a two-model theorem and price any new selector. |
| 9 | 2027-01-22 | Derive the unique extreme-lag product for p>2d. Check p>4r for radius r and p≥5 for r=1 against the existing small-period exceptions (10601-D). |
| 10 | 2027-01-29 | Drop linearity or use a wider radius and keep translation symmetry. Produce an update that falls outside the three-tap form while satisfying the retained terms. |
| 11 | 2027-02-05 | Recover the adjoint and point-mass test from the declared inner product. Identify where complex conjugation and a positive scale enter. |
| 12 | 2027-02-12 | Compare the wrapped shortest-path metric with a positive rescaling. Determine which earlier observation could distinguish their unit edge lengths. |
| 13 | 2027-02-19 | At midpoint report a proved implication or a matched pair for each architecture choice. Highlight any row where the two models are still subject to different rules. |
| 14 | 2027-02-26 | On a supplied cycle, prove the distance formula from a specified nearest-neighbour adjacency and unit edge lengths. Keep the source of adjacency visible. |
| 15 | 2027-03-05 | In the real quadratic class impose q(−y,x)=q(x,y) to get A=C and B=0. Record positivity and scale separately. A phase times a shift also conserves a fourth-power sum (10601-E). |
| 16 | 2027-03-12 | Translate the proposed earlier selector into a Lean signature. Reject any field whose type already contains the target architecture. |
| 17 | 2027-03-19 | For the coined return at step two, flip one component sign. Test equality of current site masses and compare the next step. State whether that preparation or intervention is allowed (10601-G). |
| 18 | 2027-03-26 | Build the active graphs through step two. Compare time/site/component vertices with time/site vertices after coarsening. Trace which return amplitudes share an output before assigning a phase reading (10601-G). |
| 19 | 2027-04-02 | Trace a candidate positive derivation backwards through its dependencies. On the negative route, prove both model interpretations satisfy the same chosen source signature. |
| 20 | 2027-04-09 | Stress-test representation changes: shift the origin, reverse the cycle and relabel the coin states. State what the candidate theorem determines up to those changes. |
| 21 | 2027-04-16 | Add bounded exact tests to the scalar-walk checker for the chosen countermodel or selector. Include a malformed adjoint that conserves the selected input but fails on another. |
| 22 | 2027-04-23 | Have the Lean proof cover general p under its stated bound. Use Rust to detect wrong coefficient signs, wrap indices and support counts. |
| 23 | 2027-04-30 | Replay the scalar and spinor tests and the existing mutation controls. Record commands, source revisions and proof dependencies. |
| 24 | 2027-05-07 | List the coefficients generated by allowed preparations and operations. Compare a larger ambient field on those experiments, then test a metric rescaling independently (10601-F). |
| 25 | 2027-05-14 | Write a claim-by-claim bill of what an earlier rule determines, what remains variable and an experiment or theorem that distinguishes each case. |
| 26 | 2027-05-21 | Deliver the reconstruction of all four named terms, or the strongest mixed result with explicit compatible models and the first missing selector. Retain DER-12602 and DER-14702 on their actual terms. |

## Six-month decision

A positive answer derives the architecture from a named earlier signature and states its equivalences. A negative answer exhibits models of that same signature disagreeing on a claimed consequence. A numerical mixing example is valuable calibration; the comparison becomes an obstruction only once the common terms are verified.
