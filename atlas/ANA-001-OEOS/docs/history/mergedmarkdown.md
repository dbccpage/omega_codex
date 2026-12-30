# Omega Engine Operating System

OEOS is the host substrate under the Woland stage. The stage
(`omega_engine_woland.stage`, formerly the city) is where a swarm run occurs.
OEOS implements the ports the stage declares, including `HostPortV1` in
`adapters/oeos_host.py`.
`domain/arena.py` is solver admission, not that arena. OEOS does not absorb
the mathematics, products, swarm meaning, governance decisions, or
constitutional Engine. Python layers live on this package root.

`OEOS` is the canonical name. `OE-OS` is a legacy spelling retained only where
compatibility or historical quotation requires it.

## Ownership rule

OEOS owns machine effects and their containment:

- filesystem, content-addressed storage, network, database, and provider
  adapters;
- process, worker, quota, cancellation, sandbox, and resource profiles;
- composition roots, executable entrypoints, deployment, upgrade, and
  rollback;
- host capabilities for enumerated machine operations.

OEOS does not own or create:

- mathematical objects, facts, witnesses, or solver semantics;
- evidence promotion, evaluator decisions, or terminal verdicts;
- kernel `ActionLicense` values;
- Engine state-transition authority.

Host capabilities and kernel `ActionLicense` values are different closed types
with no conversion between them.

## Package map

| Path | Responsibility | Current status |
| --- | --- | --- |
| `omega_engine_operating_system/domain` | Closed task, capability, and hash-chain values | Implemented v1 reference kernel |
| `omega_engine_operating_system/application` | Task lifecycle, queue, cancellation, executor/verifier ports | Implemented; no concrete effects |
| `omega_engine_operating_system/infrastructure` | SQLite transaction, encrypted artifact CAS, and checkout lease | Implemented local V1 boundary |
| `omega_engine_operating_system/entrypoints` | Canonical authenticated loopback daemon/API and injected CLI | Implemented local V1 boundary |
| `omega_engine_operating_system/adapters/oeop` | Existing OEWAS reference adapter and catalog consumer | Reads the verified tracked capability catalog |
| `omega_engine_governance/contracts/contracts_oeos` | Proposed host contracts and deterministic v1 registry | Constitutional contract surface |
| `omega_engine_operating_system/_design_docs` | OEOS architecture decisions and design requirements | Documentation |
| `omega_engine_operating_system` | Neutral host and composition boundary | Governed task kernel implemented; live composition remains staged |

## Governed task kernel

`TaskEnvelopeV1` binds the repository and exact HEAD, encrypted request
reference, requested skills, action limits, idempotency key, and policy digest.
The application service persists each state change, hash-chained event, and
outbox intent atomically. Executor success enters `VERIFYING`; only an injected
independent verifier can produce `COMPLETED`. A bounded FIFO never evicts an
older task to admit a new one, and cancellation remains distinct from failure
or unknown worker status.

The loopback API factory exposes only:

- `POST /v1/tasks`
- `GET /v1/tasks/{id}`
- `GET /v1/tasks/{id}/events` as server-sent events
- `POST /v1/tasks/{id}/input`
- `POST /v1/tasks/{id}/cancel`
- `POST /v1/tasks/{id}/outcome`
- `GET /v1/capabilities`
- `GET /v1/doctor`

The former `omega_engine_operations.frontend.api.internal_api` control plane
and its direct Woland/SBE routes are removed. There is no compatibility app.
Current fixture composition is explicitly provider-free.

## Local security boundary

`EncryptedArtifactRefV1` carries only the plaintext SHA-256, encrypted-envelope
digest, artifact schema, protector identity, and exact byte length. The
encrypted CAS writes canonical envelopes atomically beneath ignored
`_intelligence/_oeos/artifacts`; replay checks the envelope digest, bound
metadata, protector authentication, recovered length, and recovered plaintext
digest. Raw prompts, responses, and worker streams are not task-record fields.

The live composition root accepts only the exact Windows DPAPI CurrentUser
protector. The authenticated test protector identifies itself as fixture-only
and is rejected at that seam. This is local encrypted custody, not a claim of
remote key management or multi-user isolation.

`LocalOeosDaemon` accepts only a task service carrying the OS-backed checkout
lease. Each start binds an operating-system-selected IPv4 loopback port and
generates a new 384-bit bearer token. Every HTTP request must supply one exact
bearer header before its body is read. The state file records only the token
digest, port, PID, epoch, and schema under a replayed current-user-only Windows
DACL; interactive API documentation routes are disabled.

For a mutating task, the checkout lease verifies the Git top-level, exact
GitHub origin identity, task HEAD, ignored OEOS state path, and empty porcelain
both before and after acquiring the exclusive byte-range lock. It holds that
lock through execution and independent verification. A read-only task receives
an explicit `READ_ONLY_NONCLAIM` and does not take the writer range. The adapter
contains only allowlisted Git measurements and has no cleanup, stash, reset,
checkout, branch, commit, or worktree operation.

The authoritative ownership baseline is
`final_omega_engine_system_architecture_20260812.md`. The eight-stage artifact
waist described by that architecture belongs to the whole Omega Engine system,
not to this package.

## Contract status

The 19 OEOS v1 host contracts extend
`urn:omega:constitution:base_host_contract:v1.0.0`, remain `proposed`, and have
`runtime_enforcement: false`. The committed registry binds their exact source
bytes, the exact inherited host-base bytes, the dependency graph, and the exact
validator source bytes. Compiling or verifying that registry grants no runtime,
evidentiary, licensing, or transition authority.

Three of those contracts define the program bridges for governed execution,
redacted DAG-derived experience memory, and AG Arena routing-policy proposals.
They do not transfer semantic, evaluation, or admission ownership into OEOS.

## Capability catalog

Agent and skill YAML frontmatter is the only declaration source for licences,
operad types, descriptions, invocation metadata, dependencies, triggers,
resources, and unbound executor metadata. The deterministic compiler enumerates
only Git-tracked direct entrypoints and writes these byte-identical files under
the `.agents`, `.claude`, and `.codex` operad roots:

- `capability_catalog.v1.json`, the closed digest-bound source projection;
- `operad_signature.json`, a compatibility operation projection;
- `agent_capability_slices.json`, a compatibility licence projection.

Run `.agents/operad/scripts/compile_operad_signatures.py --check` to perform a
read-only source-to-projection replay. The catalog records executor bindings as
`UNBOUND`; registration does not imply configuration, reachability, health, or
authorization. Each agent has a full-document source digest and a distinct
frontmatter-only licence digest, so body prose is integrity-visible but cannot
change its executable licence.

## Compatibility boundary

The OEWAS adapter predates the neutral OEOS raw-byte and semantic-ID domains.
Its identifiers and receipts are not silently reinterpreted. Its estate reader
now verifies the tracked capability catalog, while compatibility translation
continues to preserve the original domain labels.


