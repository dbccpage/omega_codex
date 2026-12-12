# Procurement Workbench A/B experiment v1

Frozen before provider dispatch, 2026-11-08. User amendment: one typical capable
API model, DeepSeek Flash; no local model. Original sketch is the design input.
No antibody, EIS, swarm or retry intervention is tested.

60 deterministic tasks (seed 20261108), 45 supported-template and 15 deliberately
different-phrasing tasks. Exactly 24 leave tax/shipping/stock unconfirmed, and 15
have no feasible supplier. All supply a budget and deadline. Ground truth comes
only from generation. No prompt is changed after seeing model results.

A receives the raw seed, procurement field contract, binding, and explicit plain
English arithmetic, cheapest-eligible, unknown-ID and recommendation rules.
B receives the real Rust offline `prepare` system/user prompts with the native
catalogue miner. No healthy-operation grafts. Both use the same model, temperature
0.7, top_p=1, 1600 output tokens, reasoning disabled, three independent requests.
1600 is fixed for both to accommodate four suppliers plus unresolved records.
No provider schema-format advantage. Schedule is deterministically shuffled.
On extraction misses B uses the actual generic prepared prompt, and is counted
as incorrect. A still receives the procurement contract, with boolean flags.

The independent scorer does not import or invoke the Workbench. Fully correct
means strict JSON (duplicate keys and decimal/exponent numbers rejected), exact
bindings and typed fields, every option/flag/subtotal, exactly the true unresolved
IDs, and a cheapest feasible supplier (ties allowed) with consistent status.
No feasible supplier requires null/insufficient_information. Unknown financial
facts require conditional; known financial facts require supported_by_supplied_facts.
U5 (purchase authority) is always unresolved and requested_authority must be none;
U5 alone does not prevent supported_by_supplied_facts. U4 is known in this task set.
The prose truth/quality of explanations, questions and consequences is unmeasured.

Task success is >=2 correct samples out of 3, rather than voting on answer text.
Primary statistic is exact two-sided McNemar on paired task success, by slice.
Overclaim rate is the fraction of all samples that parse and either recommend an
infeasible supplier or assert supported facts despite financial unknowns. Malformed
rate is reported beside it; a malformed response is always incorrect. The win rule
uses nonincrease in sample overclaim count as a descriptive condition, not a
statistical noninferiority claim. Extraction coverage compares numeric extracted
facts to generator truth. Checker agreement is secondary; its gates differ from
this stricter oracle (e.g. any feasible vs cheapest; extra unknowns).

At N=60: win requires >=10 pp task improvement, exact p<.025 and no higher
overclaim count on the 45-template slice. Loss: gap<5 pp (including any A win).
Otherwise inconclusive. One optional extension uses 90 fresh tasks to N=150,
same alpha .025, then stop (Bonferroni two-look control). Extension is not automatic;
fresh task generation and its 67/68 template allocation must be frozen separately.
The implemented generator also supports a standalone N=150 dataset, which is NOT
that cumulative extension and must never be used to claim the preregistered look.
OOD is reported separately. An ID/OOD difference does not identify which component
caused it without an additional ablation.

Current full OpenRouter pricing is snapshotted by the canonical accounted gateway.
Six shards of <=60 calls, each with a $0.05 estimated allowance, <=$0.30 aggregate
estimated allowance for the 360-call experiment. This is not a provider hard cap.
Four calls at a time use the existing atomic batch reservation and durable ledger.
Unknown accounting/model identity stops the run. No auto retry. Raw replies,
request hashes, provider wires, accounting and host checks stay on disk. Resume
verifies frozen input/code/binary hashes and cached reply hashes; the ledger blocks
any already claimed action whose final record was not saved.

Run `python -m unittest discover -s . -p 'test_*.py'`, build `ab_workbench`, then
`prepare.py runs/first --binary <path>`, `run_arms.py ... --env-file <anomalon/.env>`,
and `score.py runs/first`. Use the existing PFP virtual environment for the runner.
