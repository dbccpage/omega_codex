# swarm3: five seats on one frozen claim

Two proposers work in parallel: Sol seeks a direct proof and Astra starts with
counterexamples. A local evidence step records the supplied Rust and Lean. Sol
falsifies each candidate, and Astra integrates the findings into one new candidate.
Every changed final candidate gets its own evidence check and falsifier review.
The falsifier is advisory; neither model agreement nor passing generated programs
establishes correspondence to the frozen mathematical claim.

**Default runs do not execute generated code.** `-ExecuteCandidates` opts into local
compiler/test execution. The harness does not provide a sandbox: the child process
must be independently isolated from credentials, private files and unwanted network
access. Removing `OPENAI_API_KEY` from the child's environment does not isolate the
filesystem or the parent process. Until a separate restricted execution worker is
available, keep this option off for unreviewed model code.

No run changes a DAG status or merges anything. The review, exact finite findings,
remaining validation gates and proposed operations are in [review_293.md](review_293.md).

## Layout: one contract, many families

The runner knows no mathematics. The prompt it sends is two files joined:

| File | Holds |
|---|---|
| [contract.md](contract.md) | The same for every run: the four records (claim, evidence, run, authority), how to answer, the JSON record, the word rules. |
| `families/<name>.md` | One problem family: its setting, what is already known with each statement's evidence scope, and any family rules. |
| `problems/<family>_<topic>.md` | One frozen claim. Its line `FAMILY: <name>` picks the family file. |

Families now: [phase_kernels](families/phase_kernels.md) (finite cyclic sites, the
quantum intake), [learning_swarm](families/learning_swarm.md) (Stage 9 receipt-keeping
learning swarm, R4/R7/B-GOV), [self_improvement](families/self_improvement.md) (Stage 10
held-out adoption gates and Reach-checker-as-Reach, R7), and [none](families/none.md) (no
background; calibration runs).
To add a family, write `families/<name>.md` (lower case, digits and `_` only) and
start each of its problems with `FAMILY: <name>`. Do not touch `contract.md` or the
runner for a new family. A problem that names no family, two families, or a missing
family file is refused before any key is read.

`run.json` records `contract_sha`, `family` and `family_sha` beside `system_sha` (the
joined prompt). The provider cache key is `omega-swarm3-<family>`, so families do not
share a prefix.

The record vocabulary follows TFQM's make_it_better design (theory_of_finite_quantum_mechanics
PR #677, rev 4): claim, evidence, run and authority are kept apart; a narrowed
statement is a new version that never closes the original; running out of rounds is
not a refutation. The two controllers still differ in their verdict names; that
comparison, and the one with anomalon's Woland, is open.

## Offline checks

The Pester-free regression suite imports only helper functions with `-LibraryOnly`.
It reads no key, makes no API calls, and needs neither Rust nor Lean:

```powershell
powershell -NoProfile -File .\test_swarm3.ps1
powershell -NoProfile -File .\test_swarm3.ps1 -IncludeProcessTests
```

The second command additionally exercises harmless PowerShell child processes,
including nonzero exit and timeout controls. It runs the actual controller in
temporary copies with mocked API jobs: two-round completion, launch-budget
exhaustion, job startup failure, and an incomplete final falsifier. The fixtures
use a fake key and make no network requests. The suite also checks the family split:
the `FAMILY:` line parser, that every problem names an existing family file, and
that `contract.md` carries no family text.

Native replay on PowerShell 7.4.22/Linux passed 97 assertions in the default suite
and 126 with `-IncludeProcessTests`. On that host use `pwsh` in place of
`powershell`. Windows PowerShell 5.1 still needs its own replay. The source hashes,
baseline failure, commands, and results are in [review_293_replay.json](review_293_replay.json).
That replay is of 47439434; the atomic `run.json` write and its four assertions came
after it and have not been executed yet.

## A normal run

From this folder on the configured laptop:

```powershell
.\swarm3.ps1 -Problem .\problems\calibration_seed_false.md
.\swarm3.ps1 -Problem .\problems\phase_kernels_place_cost.md
```

These commands call the configured models and record candidate artifacts; native
execution is disabled. The false seed is a calibration: the desired mathematical
answer has an explicit witness, but the controller must still report candidate
status until an independent checker binds that witness to the claim.

The key is read from `OPENAI_API_KEY`, or the repository-relative `.env` file.
`-EnvFile` overrides that path. No user-specific absolute path is built in. Runs
and response caches are written under `runs/` and `cache/`, both git-ignored.

Options include `-Sol`, `-Astra`, `-Effort high`, `-FalsifierEffort medium`,
`-Rounds 2`, `-MaxLaunches 8`, `-Minutes 120`, `-ProcessSeconds 120`,
`-MaxOutputTokens 32000`, `-Out`, `-EnvFile`, and `-ExecuteCandidates`.
The repository's `lean-toolchain` pin is checked before a Lean proof is run.

Without cache hits, a completed R-round run uses `2R+4` calls: two proposers, two
initial falsifiers, R integrations, R-1 intermediate falsifiers and one final
falsifier. The default two rounds need eight calls. Integration reserves a final
falsifier call; an incomplete parallel batch is rejected before dispatch. Launches
are charged and persisted before dispatch, including failed requests. This is a
launch/time/output-token budget, not a dollar budget or a full input-token cap.

## Evidence and verdicts

`claim_v1.md` is frozen. A narrowed statement must identify itself as v2 and explain
the change. The single JSON record must be an object, with exact verdict/version
names, string scope and narrowing, and an array of string Lean declaration names.
Arrays wrapping a record and values coerced into strings are rejected. The record
names the exact selected Lean declarations to
audit. The harness prints their types and axiom dependencies itself, accepting only
`propext` and `Quot.sound`; the source profile is deliberately restricted to
standalone core Lean. It does not claim to audit all declarations or the semantics
of the natural-language statement.

When execution is enabled, Rust requires successful compilation, an independently
listed nonempty test inventory, successful test execution, and one complete summary
matching that inventory. Nonzero exit codes, duplicate success summaries, ignored
or filtered tests, stale binaries and timeouts do not count as a pass. These checks
are evidence bookkeeping; model-controlled executable output is not a trusted proof
of test meaning.

| Controller result | Meaning |
|---|---|
| `PROOF_CANDIDATE` | Selected Lean declarations and Rust execution passed; correspondence to the frozen claim is unverified. |
| `COUNTEREXAMPLE_CANDIDATE` | A model witness and passing candidate Rust are present; witness replay against the actual claim needs independent review. |
| `CHECKED_ONLY` | Rust ran successfully; its asserted scope is still model-reported. |
| `PROOF_GAP` | A proposed positive/negative verdict lacks the required executed candidate evidence. |
| `UNKNOWN` | Missing/invalid record or an unresolved model result. |

There is no automatic `ESTABLISHED` or verified `REFUTED` promotion. Stop reasons
include `ROUND_LIMIT`, `STALLED`, `BUDGET_EXHAUSTED`, and `INFRASTRUCTURE_ERROR`.
If a final integration cannot be checked and falsified, it remains pending; the
final field points only to a previously reviewed candidate, with matching candidate,
evidence and falsifier-request digests. FATAL findings are retained for the reviewer;
"reviewed" does not mean accepted.

The process exit code is 0 for a completed or stalled candidate workflow, 2 for an
exhausted budget, and 1 for infrastructure or unclassified failure. Exit 0 does not
mean that the mathematical claim has been established.

## Receipts, caching and limits

`run.json` records the harness digest, toolchain pin, configured budgets and full
SHA-256 digests for the frozen claim, prompt, candidates,
source files, requests, responses and evidence, plus process exit/status records,
reported token use, unknown usage, pending candidates and the stop reason.
A failed job startup has terminal status `dispatch_failed`; its launch remains
charged and its usage remains unknown. `run.json` is written to a temporary file
beside it and swapped in (`File.Replace`), so a crash leaves the previous or the new
receipt whole, never a torn one. Runs do not resume; a crashed run is restarted.
Partial evidence is saved if the deadline interrupts a check.

Only completed, nonempty Responses API replies enter the local cache. Envelopes
bind the exact request digest and raw response digest; partial/error/refusal output
cannot be reused as a completed candidate. Old Markdown-only caches are ignored.
`prompt_cache_key` may support provider caching; no cache hit or price is assumed.
Local cache hits make no API call, and actual returned cached-token use is recorded
for paid replies. Failed/incomplete requests may have usage that remains unknown.

Process timeouts are operational bounds. Windows child-tree termination is best
effort, and a non-Windows parent kill does not guarantee descendant termination.
Output is truncated/rejected after collection; this is not a hard streaming memory
cap. The runner supplies no filesystem, memory or network isolation. A separate
restricted executor and a verifier-owned claim/witness adapter remain the next
engineering steps before automatic promotion of any result.

## Stage 9 frozen 32-obligation held-out binding

- Canonical 32-obligation specification: [problems/learning_swarm_03_heldout_32_manifest.md](problems/learning_swarm_03_heldout_32_manifest.md)
- `manifest_file_sha256`: `107dc2764c6c27fbb1624135c84777498c10247a6f39fdbc0657c017952ef049`
- `adaptive_16_ids_sha256`: `d98f1e09d06e7bb8a07a183541cac53c595195cd0e1788242b504112054c29f3`
- `heldout_16_ids_sha256`: `3c4146c3940d2b1f692543d8d721476b4820108a71dfbc82ff277da6825f28dc`
- `manifest_32_ids_sha256`: `82ab771c77db0236b865413a591765c6e318226acb1ac59aac554711e00083a7`

## Stage 10 self-improvement specs

- Family: [families/self_improvement.md](families/self_improvement.md) (`R7`, `holds_on: ["S0_lean_core_host"]`, zero new open catalog terms)
- Problem 1 (`DER-14900`): [problems/self_improvement_01_adoption_gate_and_diagonal.md](problems/self_improvement_01_adoption_gate_and_diagonal.md)
- Problem 2 (`DER-14901`): [problems/self_improvement_02_reach_checker_as_reach.md](problems/self_improvement_02_reach_checker_as_reach.md)

