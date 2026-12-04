# OWE-10 · What generates new vertices and realizes an infinite refinement?

[Grade 5 acceptance tests and results](grade5_targets.md)

**Grade 5 · Open proof obligation · Six-month research program**

[Current campaign results, counterexamples and replay commands](campaign.md)

A rule can describe every finite refinement and still fail to produce either a fresh vertex or a state realizing an entire compatible history. Find the operations in the earlier reconstruction that deliver both, or characterize precisely which carrier-growth and realization terms must be supplied.

## Starting evidence and terms

DER-56 gives the two lifts `a` and `a+N` over a residue modulo `N`, and the threshold of `d+1` distinct vertices for a nondegenerate `d`-simplex. DER-55 proves identities on supplied simplices. DER-67 specifies a dyadic refinement. DER-177 and the OWE-10 tower follow-up already give compatible threads, including the inverse-of-three thread that no integer realizes. Reproving the inverse limit for the type of all threads would leave the question about the original states untouched. [Current DAG statement](https://github.com/dbccpage/omega_codex/blob/bb729bda59a7a25071440f5d85a99ef2e1c3296a/dag/derivation_dag.json#L13315)

The DAG lists `infinite_completion_terms`. OWE-08 and OWE-47 motivate the bridge. OWE-08 still leaves independent slot allocation open. OWE-47 distinguishes the selection of integer threads, their topology and the circle route. Keep the stage generator, observations, topology and map from actual states separate. Conditional work may proceed while OWE-08 stays open.

The completed Agent 1 effort worksheet records row 463 as Grade 5 (frontier, open-ended). Its recorded basis is reproduced here from `agent-1-graded.tsv` (SHA-256 `e39066eb3d18de05ddf1caf8220537ebe95b2b249b05dbbb203cbd1f436d7458`). The repository worksheet supplies the corresponding assignment. [Assignment row 463](https://github.com/dbccpage/omega_codex/blob/bb729bda59a7a25071440f5d85a99ef2e1c3296a/dag/derivations/integration/effort_review_4x550/agent-1.tsv#L464) · [Grading rubric](https://github.com/dbccpage/omega_codex/blob/bb729bda59a7a25071440f5d85a99ef2e1c3296a/dag/derivations/integration/effort_review_4x550/README.md#grading-scale)

> The finite simplex identities and dyadic lifts leave the origin of larger carriers and of a compatible infinite completion undetermined (requires OWE-08, OWE-47).

**Proof and replay owners.** [N23–N26 statement](https://github.com/dbccpage/omega_codex/blob/bb729bda59a7a25071440f5d85a99ef2e1c3296a/dag/derivations/08_finite_to_continuum/owe_10_n23_n26_profile_preorder_and_continuum_admission.md) · [Finite terms and probe controls](https://github.com/dbccpage/omega_codex/blob/bb729bda59a7a25071440f5d85a99ef2e1c3296a/dag/derivations/08_finite_to_continuum/owe_10_finite_terms.md) · [Existing tower and closure results](https://github.com/dbccpage/omega_codex/blob/bb729bda59a7a25071440f5d85a99ef2e1c3296a/dag/derivations/08_finite_to_continuum/owe_10_tower_selection.md) · [Lean tower owner](https://github.com/dbccpage/omega_codex/blob/bb729bda59a7a25071440f5d85a99ef2e1c3296a/lean4/FiniteToContinuum/Owe10TowerSelection.lean) · [Integer-thread countermodel](https://github.com/dbccpage/omega_codex/blob/bb729bda59a7a25071440f5d85a99ef2e1c3296a/lean4/FiniteToContinuum/DyadicDualThreads.lean)

## Before the first proof attempt

Start at `10-A`. The N23/N25 owner leaves the carrier and parts of the target unspecified. Quote what it actually states. Label each proposed profile relation or closure statement and name its observation family, state type X and codomain. An unspecified target returns to specification. Open three separate questions about observable growth, tower selection and realization in X. [Search tasks and return terms](../integration/grade5_directed_search/README.md)

Reuse `mixed_prefix` and `mixed_first_extra_branch` for a tower that triples after a chosen cutoff. Binary fibers also admit the four-element Boolean group, which lacks an element of order four. For realization, 11 produces (1,3,3,11) modulo (2,4,8,16). A single integer realizing every inverse-three prefix would satisfy 3m=1. Use `integer_control` and `inverse_three_prefix_limit` to keep these quantifiers visible.

- **Finite agreement looks like completion.** Test every proposed closure principle on the integer carrier. A rule that accepts every finite prefix can still miss a complete thread.
- **A convenient tower chooses the answer.** Hold all stages through a chosen level fixed, then switch the multiplier from two to three. Ask exactly which source operation detects the switch.
- **Counting names as vertices.** Demand an observation distinguishing each new vertex from each earlier vertex. Test duplicated labels and the OWE-08 split lift before assuming independent allocation.

## Weekly milestones

Plan for 26 weeks, Monday 23 November 2026 through Sunday 23 May 2027. Dates are Friday review targets. Each row describes evidence to bring to that review. Track growth, tower selection and realization independently at the week 13 review.

| Week | Review by | Expected evidence |
| --- | --- | --- |
| 1 | 2026-11-27 | Quote the N23/N25/N26 owner. Separate its conditional results and gaps from proposed typed targets for profiles, growth, closure and realization. Seek agreement on X and its observations before searching a target (10-A). |
| 2 | 2026-12-04 | Reproduce the two- and three-vertex obstructions. Write the observable certificate that would distinguish a genuinely fresh vertex from a new label. |
| 3 | 2026-12-11 | Try both a cyclic stage of order four and the Boolean square. Exhibiting two-element fibers prices branching. Test whether a source rule also selects the stage structure (10-C). |
| 4 | 2026-12-18 | Check the inverse-of-three prefix by hand and with exact modular arithmetic. Keep the integer and full-thread carriers side by side for all later tests. |
| 5 | 2026-12-25 | Locate the first earlier operation that could extend a carrier. Express it as a rule taking a reachable presentation to another reachable presentation. |
| 6 | 2027-01-01 | Try the rule on the split dynamics and on overlapping probes from the existing finite-terms study. Record exactly which independence term each trial uses. |
| 7 | 2027-01-08 | Follow a candidate through two consecutive extensions. Show old observations commute with inclusion and the new point is distinguishable at the fine stage. |
| 8 | 2027-01-15 | Review the construction for arbitrary repetitions. If fresh vertices enter through `Fin (n+1)` in the conclusion by construction, report the missing generation law and continue on conditional terms. |
| 9 | 2027-01-22 | Recover from DER-67 the named-generator rule that forces doubling under strict growth. Make a ledger of which earlier terms imply that rule. |
| 10 | 2027-01-29 | Apply the existing arbitrary-cutoff mixed-tower result to the proposed generator. Show which source term excludes the first extra branch, or keep that tower. |
| 11 | 2027-02-05 | State the stage maps out of the original state carrier X. Let each actual state yield compatible residues. Prove that this defines the map X → Thread. |
| 12 | 2027-02-12 | Audit N23 separately. For the proposed observation family compare equality of profiles with mutual comparability and identify where reflexivity and transitivity enter. |
| 13 | 2027-02-19 | Report three independent verdicts for growth, tower selection and realization. Attach the first missing law or a witness to each. Mark any proposed N23/N25 specification still awaiting a source. |
| 14 | 2027-02-26 | State full realization as surjectivity of the map from X. Test the statement on integer X and on the full thread carrier using the same bonding maps. |
| 15 | 2027-03-05 | Use the existing inverse-of-three theorem to reject a rule that infers surjectivity solely from finite prefix realization and separation. |
| 16 | 2027-03-12 | Use stable_coordinates_have_limit to locate the limit. Check singleton_cones_iff_onto and the natural-thread inclusion premise of closed_iff_onto. Identify the map returning a state of X (10-D/E). |
| 17 | 2027-03-19 | Try to lift a nested family of nonempty prefix constraints to one state. Identify any use of choice, compactness or closure of the actual image. |
| 18 | 2027-03-26 | Test the best candidate on a proper dense image with a complete answer space. Record whether its limit belongs to X or only to the completion. |
| 19 | 2027-04-02 | Fix the topology before using character duality. Compare the discrete dyadic group and its circle embedding on the same finite stages, following OWE-47. |
| 20 | 2027-04-09 | State whether the target reached is a set-level inverse limit, a topological completion, or a geometric continuum. Give the additional map required for each stronger reading. |
| 21 | 2027-04-16 | Formalize the strongest new implication on the actual state carrier, or both sides of a separating pair, reusing `Owe10TowerSelection`. |
| 22 | 2027-04-23 | Stress-test independent mutations: repeat a vertex, identify both fine lifts, change one multiplier, and replace global realization with prefix surjectivity. |
| 23 | 2027-04-30 | Recheck the finite simplex result and the proposed N25 closure target from week 1. List each missing source term even if realization on the selected tower succeeded. |
| 24 | 2027-05-07 | Replay the focused Lean declarations and regenerate the bounded residue examples. Archive exact failures along with the passing cases. |
| 25 | 2027-05-14 | Have a reviewer select an arbitrary cutoff and propose a mixed tower beyond it. State why the candidate rule detects it, or accept it as a surviving model. |
| 26 | 2027-05-21 | Deliver a theorem or explicit missing term for each of growth, tower selection and full realization. Trace what OWE-4778 and OWE-6309 may use from the result. |

## Six-month decision

For the proposed program, return an operation producing fresh vertices, an earlier rule selecting the tower, and a realization theorem on the original state carrier X, or a precise residual for each. The source owner leaves the full OWE discharge criterion open. A finite-positive result plus a verified proper dense image records an obstruction to surjectivity on that carrier. Record a separate status for the topological reading.
