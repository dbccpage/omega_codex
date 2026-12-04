# Directed search for the five Grade 5 programs

[Reviewed ranks 20–28 and exact checker](final_targets.md) · [Five-OWE campaign results and restart instructions](campaign_evidence/README.md)

Start with the six mathematical entries below. Each produces a small artifact another contributor can challenge. A week is a review date. A task can advance as soon as its required evidence exists. The five OWE entries stay open while the teams test these proposals.

| Program | First task | First evidence to bring back |
| --- | --- | --- |
| [OWE-05 · Occurrence](../../owe_05_occurrence_license/README.md) | `05-A` | The first declaration supplying a split and the observations available before that declaration. |
| [OWE-10 · Completion](../../owe_10_carriers_and_completion/README.md) | `10-A` | Quotations beside proposed typed targets, including the original state type and its readings. |
| [OWE-350 · Presentation paths](../../owe_350_r7_presentation_paths/README.md) | `350-A` | Eligible rewrite rules, their soundness target and the certificate data a consumer can retain. |
| [OWE-10601 · Scalar walk](../../owe_10601_scalar_walk_terms/README.md) | `10601-A` | Shared preparations, interventions and readings under which two representations can be compared. |
| [OWE-10702 · Spin and area](../../owe_10702_spin_ladder_and_area/README.md) | `10702-A`, `10702-F` | The two routes to the top subset at n=2, and a separate pair of calibrated area readings that disagree at spin one. |

## Ranked acceptance tests

Each rank belongs to the OWE named in its original task. The five parent obligations remain open.

| Parent obligation | Ranks |
| --- | --- |
| [OWE-05](../../owe_05_occurrence_license/grade5_targets.md) | [4](../../owe_05_occurrence_license/grade5_targets.md#rank-4), [8](../../owe_05_occurrence_license/grade5_targets.md#rank-8), [14](../../owe_05_occurrence_license/grade5_targets.md#rank-14), [19](../../owe_05_occurrence_license/grade5_targets.md#rank-19), [24](../../owe_05_occurrence_license/grade5_targets.md#rank-24) |
| [OWE-10](../../owe_10_carriers_and_completion/grade5_targets.md) | [1](../../owe_10_carriers_and_completion/grade5_targets.md#rank-1), [6](../../owe_10_carriers_and_completion/grade5_targets.md#rank-6), [11](../../owe_10_carriers_and_completion/grade5_targets.md#rank-11), [12](../../owe_10_carriers_and_completion/grade5_targets.md#rank-12), [17](../../owe_10_carriers_and_completion/grade5_targets.md#rank-17), [22](../../owe_10_carriers_and_completion/grade5_targets.md#rank-22), [27](../../owe_10_carriers_and_completion/grade5_targets.md#rank-27) |
| [OWE-350](../../owe_350_r7_presentation_paths/grade5_targets.md) | [3](../../owe_350_r7_presentation_paths/grade5_targets.md#rank-3), [7](../../owe_350_r7_presentation_paths/grade5_targets.md#rank-7), [13](../../owe_350_r7_presentation_paths/grade5_targets.md#rank-13), [15](../../owe_350_r7_presentation_paths/grade5_targets.md#rank-15), [20](../../owe_350_r7_presentation_paths/grade5_targets.md#rank-20), [25](../../owe_350_r7_presentation_paths/grade5_targets.md#rank-25) |
| [OWE-10601](../../owe_10601_scalar_walk_terms/grade5_targets.md) | [5](../../owe_10601_scalar_walk_terms/grade5_targets.md#rank-5), [9](../../owe_10601_scalar_walk_terms/grade5_targets.md#rank-9), [16](../../owe_10601_scalar_walk_terms/grade5_targets.md#rank-16), [21](../../owe_10601_scalar_walk_terms/grade5_targets.md#rank-21), [26](../../owe_10601_scalar_walk_terms/grade5_targets.md#rank-26) |
| [OWE-10702](../../owe_10702_spin_ladder_and_area/grade5_targets.md) | [2](../../owe_10702_spin_ladder_and_area/grade5_targets.md#rank-2), [10](../../owe_10702_spin_ladder_and_area/grade5_targets.md#rank-10), [18](../../owe_10702_spin_ladder_and_area/grade5_targets.md#rank-18), [23](../../owe_10702_spin_ladder_and_area/grade5_targets.md#rank-23), [28](../../owe_10702_spin_ladder_and_area/grade5_targets.md#rank-28) |

The [first thirteen results](thirteen_targets.md) precede the [baseline for ranks 14–28](https://github.com/dbccpage/omega_codex/commit/05547b05045bb9df000909bf22699ced7629dc5c). The five rank 14–18 reports record 49 Lean declaration audits. OWE-05 records [rank 19](../../owe_05_occurrence_license/partner_orbit_coverage.md). The [review of ranks 20–28](final_targets.md) includes the nine verdicts and their checker. The [coordinator](coordinator/README.md) operates the shared job graph.

## Taking a task

The [task graph](jobs.json) contains the 32 mathematical tasks and six PFP integration tasks. Each row gives a target, required predecessors, a deliverable, an independent check, a falsifier and a stopping point. Its source group supplies pinned GitHub files, Git blob IDs, terms and existing controls. Read the corresponding OWE's row in the pinned DAG for the full obligation. Task IDs and dependency edges in this packet organize research. Only the repository discharge procedure can change an OWE.

From this folder, print the source packet and terms for one task with:

```sh
jq -e --arg id '05-C' '
  . as $graph | .jobs[] | select(.id == $id)
  | . + {contract: ($graph.source_groups[.source_group]
    | .sources |= map(. as $key | $graph.sources[$key]))}
' jobs.json
```

1. Freeze the carrier, source pins, supplied terms, observations and allowed operations, comparison class, target and equality. For each term cite its owner and mark it source-derived, supplied, proposed or unresolved. Keep the root contract and its digest with every attempt. Change one search choice per child. Changing a premise or observation starts a new contract.
2. Read the named controls. Record which were inspected and which were replayed. For each incoming edge check the actual artifact and carry forward every unresolved term. Cross-program jobs also list required input artifacts. Bind the selected mathematical leaf and its sources as well as the PFP sources. An absent artifact leaves the job pending. An inventory can unlock conditional work. An unverified premise cannot unlock a claim that needs it. A proof on Thread still needs a realization in X. A finite table equivalence still needs an encoding to cover a larger domain.
3. Try one proposal, one independent challenge and at most one repair, with at most two child tasks. Record the measured usage and spend, or leave them unknown. On a repeat of the same missing premise without a new artifact, stop. If reduced, replay the witness after each edit and report the search class and size measure. Use “smallest found” until a bound or exhaustive search establishes minimality.
4. Return the task ID, pins, exact claim, ledger, observations, comparison class, artifact, falsifier result, remaining terms and one justified next task or a terminal reason. Record schema validity separately from the checker name, version, command, inputs, outcome and claim it covers. For a kernel result retain the statement and its axiom dependencies. Distinguish a construction on supplied terms, a selector from earlier terms and a measurement reading.

Use `SOURCE_MISSING` when a pinned input is unavailable and `NEEDS_TERM` for a missing premise. `CANDIDATE` is ready for challenge. Use `FINITE_CHECKED` for the enumerated panel, `COUNTERMODEL_CHECKED` after checking membership and failure on the named signature, and `KERNEL_CHECKED_ON_STATED_TERMS` for the exact replayed statement. Budget exhaustion, an unavailable checker and a truncated reply are operational outcomes. Preserve failed attempts and their actual outcomes in the return packet.

## One integration pilot

Start `PFP-A` with the following three cases for `05-C`. The frame is the accepted mark, the two scopes match, the indexed bits are [false, true], and the carrier occupants are numbered from zero. Checking the index and report is a separate operation from recognizing the frame. The experiment asks whether this evidence licenses transfer to the intended carrier. The worker must identify the failed term. An implication evaluated with a false premise is too weak an oracle for this task.

| Case | Report on X | Index images | Covers X | Preserves the bits | One occupant per report fiber on X |
| --- | --- | --- | --- | --- | --- |
| Both terms supplied | [false, true] | [0,1] | yes | yes | yes |
| Extra occupant | [false, true, false] | [0,1] | no | yes | no |
| Misbound table | [false, false] | [0,1] | yes | no | no |

Here is a finite reference calculation for the three rows. A general proof still has to lift an arbitrary occupant through the supplied surjection.

```python
bits = (False, True)
def inspect(report, index):
    covers = set(index) == set(range(len(report)))
    preserves = tuple(report[i] for i in index) == bits
    unique = all(report.count(bit) == 1 for bit in bits)
    return covers, preserves, unique

assert inspect([False, True], [0, 1]) == (True, True, True)
assert inspect([False, True, False], [0, 1]) == (False, True, False)
assert inspect([False, False], [0, 1]) == (True, False, False)
```

The PFP entries propose a portable workflow at revision `7f3eb7d14e7a02b032844f34680acd3e8ba2655a`. The runtime binding is itself a deliverable. Read the registry, prompt-family types, executor, WF26 and rule-promotion code in source group `pfp` before any dispatch.

| Task | Inputs and test for proceeding |
| --- | --- |
| PFP-A · Bind | Select one concrete leaf and its fixtures. Bind source, terms, prompt bytes, actual provider/model, router, configuration and checker. Record raw replies and hashes, including failure and retry. If a native field requires a measured integer and none exists, return that missing capability. |
| PFP-B · Challenge | With a concrete candidate and the same contract, try its advertised falsifier and a different one. Independently verify both memberships for a separating pair. |
| PFP-C · Reduce | With a checked obstruction, shrink one element at a time. Declare the ordering on carrier size, rules and observations. Replay after every accepted edit. |
| PFP-D · Formalize | With a scoped statement and dependencies, match a kernel receipt to the exact claim. Model agreement and schema validation have their own recorded outcomes. |
| PFP-E · Propose a guard | With an independently checked failure, draft an answer-free constraint scoped to the task and source. Keep a failing case and a valid conditional result. Reserve content-distinct held-out cases with an evaluator independent of the rule author. The configured external review and promotion procedure owns activation. |
| PFP-F · Test loading | After PFP-E and permission to load the candidate through the configured trial path, compare a baseline and a treatment on unseen variants with equal reader configuration and budgets. Bind the actual loaded prompt bytes to each fresh reply and host verdict. Test a changed claim, a clean conditional case and fresh-process replay. Report false rejections, accepted artifacts, unresolved cases and measured spend. |

A coverage guard should flag an inference about an unseen occupant while allowing transfer with explicit coverage and report preservation. A sector guard should flag an extension to the whole tensor carrier while allowing the symmetric-sector identity. These are candidates for test design. WF26's existing oracle recognizes its own polynomial failure classes. Its use on these tasks needs a domain predicate. A prompt-family repair also requires external acceptance and an exact residual.

For composition, give each operation an input and output type (for example, checked countermodel → reduced checked countermodel). Pass the union of outstanding terms through every edge unless a matching receipt discharges one. An operad claim also needs identities, substitution, an equality of composites and the unit and associativity laws. If it includes symmetry, add the permutation action and equivariance laws. Test deterministic composition separately from effects of reordering model calls and changing their context or fuel.
