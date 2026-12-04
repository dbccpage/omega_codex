# Grade 5 proof campaign

[November 22 midnight Eastern checkpoint, provider totals and branch reconciliation](2026-11-22-midnight.md)

All five original OWEs remain open. **OWE-10702(a) is proved on a declared finite carrier**. Integer subset flips give the raising and lowering multiplicities, the squared coefficient, and the symmetric-sector Casimir. The surface interpretation in part (b) still owes an independent measurement. The other four tracks each have a positive implication and a counterexample identifying terms that implication needs.

| OWE | Checked advance | Remaining source obligation |
| --- | --- | --- |
| [05 · Occurrence](../../../owe_05_occurrence_license/campaign.md) | Accepted indexed evidence transfers to the intended carrier given coverage and report binding. Labels support endpoint search. A partial report and a directed pair each can miss a third occupant. | A rule licensing the exhaustive carrier interpretation from receipt of the mark. |
| [10 · Completion](../../../owe_10_carriers_and_completion/campaign.md) | A finite cover of one prefix fiber can realize an entire thread. A target-independent repair retaining eventual readings plus explicit natural lifts constructs a right inverse into X. The integers match every prefix and fail both proposed repair terms. | A reachable growth rule, tower selector and realization on the original state carrier X. The owner also leaves the full closure criterion unspecified. |
| [350 · Presentation paths](../../../owe_350_r7_presentation_paths/campaign.md) | Both round trips hold for enumerated finite tables with decidable zero. Decoding recovers both maps, and re-encoding gives a derivable word equality on each sort. On the supplied point rules, R7 accepts a compiled program to a value exactly when its decoded map returns that value. | An earlier source for the eligible R7 rules and transport action, a bridge from native certificate equality to the finite word relation, and an encoding or obstruction for arbitrary set-valued presentations. |
| [10601 · Scalar walk](../../../owe_10601_scalar_walk_terms/campaign.md) | A hidden sector can preserve every allowed site-mass trace. Orthogonality of a long enough finite Gaussian circulant forces singleton scalar support. The period-five examples distinguish present observations from the next state. | Earlier terms selecting the carrier, update, norm, metric and permitted preparations or interventions. |
| [10702 · Spin and area](../../../owe_10702_spin_ladder_and_area/campaign.md) | Every finite calibration panel leaves a rival area law. Comparing equal Casimir totals on realized spin panels selects the root reading if summed squared readouts must agree. | A source or independent measurement authorizing that equal-signal comparison on piercing records. |

Each of the 32 mathematical task IDs has a receipt with its exact scoped statement, remaining terms, checker command and source fingerprints. The source review records incoming and outgoing DAG edges and tests other possible owners. The integration pilot separately verifies the coverage inference on finite cases. [Receipt index](index.json) · [Earlier-source search](source_routes.md) · [Coverage pilot and live results](pilot/README.md) · [Six PFP stage receipts](pilot/registration/README.md) · [Provider findings](provider_findings.md) · [Provider accounting at checkpoint](provider_checkpoint.json)

## Replay

From the repository root use the pinned Lean toolchain and the Rust workspace. Start with the specific module and test in the OWE report. Before starting a build, compare existing receipts and check for active jobs on the machine. The index verifier checks task coverage, links between the DAG claim and its evidence, and content hashes. Lean 4.33.0 checked the nine campaign modules. Of the 109 displayed theorem dependency reports, the finite-list realization proof uses `Classical.choice` as well as `propext` and `Quot.sound`. The other 108 use at most `propext` and `Quot.sound`. Seventeen new Rust tests cover the five focused targets. Each report gives the command and the class of inputs tested. All six path-selected repository gates passed, including the full default Lake build (1,039 jobs). [Native gate receipts](native_gates.json)

The 32 mathematical receipts bind the source bytes at [ae563ae6](https://github.com/dbccpage/omega_codex/commit/ae563ae653144ecd9e24df9798a16fe4c1cd8631). Run the verifier from a checkout of that revision. Later edits and relocations cause its source checks to fail on the current tree.

```sh
python3 dag/derivations/integration/grade5_directed_search/campaign_evidence/verify.py
```

Run the coordinator tests from the current checkout.

```sh
python3 -m unittest discover -s dag/derivations/integration/grade5_directed_search/coordinator -t .
```

## Continue the campaign

The weekend campaign uses one private spend journal. The shared state directory is `/workspace/shared/grade5-campaign-live`. A replacement checkout on this environment can use the existing mount. Credentials can come from environment secrets or an explicit private env file supplied with `--env-file` before the subcommand. The runner binds each attempt to its provider, request and checked inputs.

For an authorized continuation, run the current coordinator from the repository root and pass the receipt revision’s checkout as the evidence root. Use the same private journal to retain its reservations and cumulative spending limit.

```sh
python3 -m dag.derivations.integration.grade5_directed_search.coordinator --repo /path/to/ae563ae6-checkout --state-dir /workspace/shared/grade5-campaign-live run --resume --openai-budget-usd 50
```

The continuation command imports the checked mathematical records and discovers jobs whose prerequisites are satisfied. Local evidence can carry a precise outstanding term into a downstream conditional check. Review disagreements and newly proposed terms in the appropriate OWE report before extending a claim. The coverage pilot uses its independent host grader. The cumulative ceiling includes previous OpenAI calls, incomplete outputs, challenges, repairs and unresolved charges. Fugu usage is accounted separately.

```sh
python3 -m dag.derivations.integration.grade5_directed_search.coordinator --state-dir /workspace/shared/grade5-campaign-live status
python3 -m dag.derivations.integration.grade5_directed_search.coordinator --state-dir /workspace/shared/grade5-campaign-live inspect 5
```

`checkpoint` exports a coherent private audit copy. `handoff` acquires both exclusive locks and transfers the live directory by atomic rename on the same mounted filesystem. The private authority file at `/workspace/shared/grade5-campaign-authority.json` identifies that journal. Reconnect the shared storage when resuming paid work in a replacement environment. A backup supports inspection if the original storage is unavailable. Requests with uncertain delivery stay held for reconciliation. A measured terminal output-cap stop can receive a single bounded continuation with `consult --from-attempt`.

At the November 21 Eastern checkpoint, the ledger contained 17 requests. The 13 OpenAI requests account for an estimated $1.838061 out of the $50 ceiling, with zero unresolved OpenAI reservations. Two Fugu responses completed. Two other Fugu calls lost their connection with usage unknown. Four matched Sol pilot requests are included in the OpenAI total. Both the baseline and the guard answered both held-out panels correctly, with all four provider-recorded inputs verified. [Pilot](pilot/README.md) · [Per-request usage](provider_checkpoint.json)
