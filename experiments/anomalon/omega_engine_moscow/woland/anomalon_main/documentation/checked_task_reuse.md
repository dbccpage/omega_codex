# Typed task results and checked DDC reuse

AuthorityEffect: None.

An underdetermined task can return `QUERY_USER_MORE_INFO`. This is a checked
request for missing inputs, with mathematical acceptance `NOT_SOLVED`. It is
never a successful mathematical answer or permission to invent premises.
`omega_engine_pfp.use_cases.clarification.check_clarification` checks the exact
seed, declared required inputs, actually supplied JSON inputs and questions.
The caller selects the input contract; this function does not solve arbitrary
natural-language underdetermination. Explicit false and zero inputs are retained.

## Prompt versions and roles

| Selection | Identifier | Role |
| --- | --- | --- |
| `legacy-v1` | Historical prepared role prompt | Preserve old prompts, bindings and replay meaning. |
| `compact-v1` | `omega.woland.role-prompt.compact.v1` | Role-relevant context, complete task/operator guidance and a digest of the full action. |
| `compact-v2` | `omega.woland.role-prompt.compact.v2` | Retain current findings and typed answers; reference duplicated historical findings, observed procedures, certificates and raw wires by digest. |
| `--artifact-schema` | Host-supplied closed object schema | Builder/repairer proposes the actual object inside the PFP envelope. |
| Checked reuse acknowledgement | `checked-ddc-reuse-acknowledgement-v1` | Builder acknowledges the registered recipe and exact candidate digest; the host applies the checked bytes. |
| Homological object pilot | `omega.pfp.task-clarification.v1` | Ask for object model, coefficients and invariant when they were not supplied. |

Use `teamwork run --response-profile compact-v2` for the current bounded profile
and strict provider JSON
schema and disable reasoning through the existing decoding contract. Select a
provider/model supporting those parameters; unsupported routing refuses rather
than silently falling back. PFP still checks the actual completion bytes.
JSON/schema validity is not task acceptance. The legacy selection remains
available for historical behavior; no frozen prompt or receipt is rewritten.

`compact-v2` fixes the observed long-run prompt overflow. Every DDC step retains
its operation, input/output types, effects, residuals and evidence fields, plus
the complete original step digest. Certificate text and embedded historical
observed procedures become explicitly labelled digest references. Current
unresolved action findings remain in full. The final learning review receives
the actual learned answer and observed billing facts; duplicate historical
intelligence and raw wires remain referenced. A model must not claim to have
read omitted text. The full native readback and raw bytes remain on disk.

The v2 writing target is 150 characters per summary and 200 per finding/lesson,
below the unchanged hard schema ceilings. A provider can still violate those
ceilings; PFP retains and refuses its actual bytes.

`--artifact-schema` admits a closed object, with every property required. The
builder's bound object is deterministically JSON-encoded by the host. This does
not repair unbound prose, extract an object from fences, or label host-derived
text as a model answer. Exact raw model and vendor bytes remain retained.

## Register and apply a checked procedure

`omega.woland.checked-reuse-registry.v1` is an explicit, pinned data registry.
Each entry binds its source/target seeds and premises, contract bytes, declared
checker sources, original candidate, native DDC program and complete seed-only
DPO rule. Every other candidate field is protected. An unknown rule/recipe,
changed premise, stale checker/candidate, altered native program or reused
mathematical verdict is refused.

`teamwork reuse` takes `--registry`, `--registry-sha256`, `--recipe-id`, `--seed`,
`--premises`, `--contract-sha256`, a new `--output`, a new `--receipt`, and an
operator-selected `--check-command` placed last. The command receives literal
`{candidate}`, `{seed}`, `{premises_json}` and optional `{contract}` substitutions
in its argv. Replacement is one pass; braces in the actual seed remain data.
No shell is involved and the registry supplies no executable commands.

Both source and target are freshly checked. A failed target is preserved.
The checker emits the closed `FreshReuseCheck` fields except `output_sha256`;
the host supplies that digest from the actual captured stdout. Ambiguous
duplicate-key JSON is refused. The receipt preserves both original process
captures and an explicit registered forward/inverse finite-control witness.
That reversible control does not establish an OS sandbox or global isolation.

## Run the full Retinue on the reused candidate

A new `teamwork run` can select `--reuse-receipt`, its exact
`--reuse-receipt-sha256`, `--task-premises` and `--response-profile compact-v1`.
Its objective must be the registered target seed. Do not also select an artifact
schema: Jeremy returns the exact recipe/digest acknowledgement instead.

Both the OpenRouter file host and IDE host-artifact path revalidate current
registry/native/source/target bindings. The file host checks again after the
provider call. The full Retinue still contributes; its original-task checker
runs freshly after review. A model acknowledgement does not generate the reused
candidate or borrow a mathematical PASS. A reused clarification remains
`QUERY_USER_MORE_INFO` and `NOT_SOLVED`.

## Finish a checked question without inventing a solution

Select `--clarification-policy strict-query-v1` explicitly with `compact-v2`,
declared task premises, a typed artifact or checked reuse, and a source-bound
original checker. All planned reviewers still run. A strict query candidate can
then proceed to that original check even when reviewers repeat missing premises
as findings. Only exact checker stdout, its command/source/candidate bindings,
and a matching `accepted: true`, `QUERY_USER_MORE_INFO`, `NOT_SOLVED` record can
establish this disposition. A role's statement or process exit zero is
insufficient.

The workflow retains questions and advisory findings, completes DDC/Bezdomny and
the final learning review, and waits for external inputs. Workflow completion
does not mean the mathematics was solved or the findings were discharged.
Changing the actual candidate or code invalidates this disposition. Refused or
inconsistent captures keep normal repair behavior. The policy is omitted by
default, preserving previous stage order and prompt bindings.
Digestion retains this disposition and all advisory findings. Cleanup refuses
a checked question awaiting user inputs, including when the latest reviewer
reports no new defects.

This is explicit registered reuse. There is no universal automatic cache or
permission to apply a rule to an unregistered target/premise pair. Full remote
Retinue review still consumes model calls even when candidate construction uses
zero calls. Use the actual ledger to compare those costs.

## Native and billing boundaries

Native checkpoints retain real PFP bytes, unsigned original checker captures,
operator-bound reversible-operation sources and measured host verification
intervals. Explicit query/negative checker results dominate process exit zero.
Missing signatures, cognitive observations, independent samples or empirical
suites remain HOLD/BLOCKED. Diagnostic coverage or full Retinue attendance does
not establish admitted intergate traversal or native authorization.

A charged empty reply remains refused. Valid known usage settles separately
under the existing estimated policy; missing/invalid/excess liability stops
dispatch. Hard-mode settlement still requires its separate generation evidence.
Keep the same durable ledger across retries and resumes. The run ceiling must
be at most $0.05; estimated admission is not a vendor maximum-bill guarantee.

The [homological object checker](../tests/pilots/homological_objects/checker.py)
and [typed artifact schema](../tests/pilots/homological_objects/answer_schema.json)
are the small reproducible pilot. A named vegetable supplies neither a specific
chain complex nor its homology. Atomic composition alone does not select one.
