# Provider review repair

This working-tree repair addresses the review pinned to
`79fd9db728055deb001b7618e321f86e9ed4f97c`, starting from
`df84a59644c2a6837756273ccedd7b1233525407`. AuthorityEffect: None.

## Behavior and compatibility

All completion facades now delegate admission, dispatch and parsing to
`use_cases/completion.py`, returning the existing repository's
`Result[CompletionOutcome, ProviderFailure]`. Exception-based compatibility
facades re-raise the typed failure. They do not retry or switch models on a
refusal, timeout, programming error or cancellation. Existing cascade arguments
select the initial model only.

Budgeted admission checks the allowlist, normalized immutable conversation,
capabilities, current pricing observation and a transport's maximum liability
before reserving money. A frozen `AdmittedRequest` binds the request digest,
deployment, output ceiling, observation, reservation and attempt identity. HTTP
transports serialize that ceiling even when their constructor has another limit.

**The supplied live transports cannot establish an enforceable maximum vendor
bill. Budgeted live calls therefore refuse before HTTP with
`BUDGET_ENFORCEMENT_UNAVAILABLE`.** A token estimate or historical price does not
supply that guarantee. A custom transport must supply both `maximum_liability`
and `dispatch(admitted)`, and its declared bound is the composition owner's
responsibility. Positive loopback controls declare synthetic bounds; they do not
establish vendor billing behavior. Explicitly unbudgeted compatibility clients
use the same validation and codecs without promising a maximum spend.

Estimated micro-USD, reserved maximum liability, provider-reported USD and
settled micro-USD remain separate. Missing or invalid costs are unknown. Actual
zero is accepted. Reservations survive ambiguous dispatch outcomes; only a
valid, identity-bound settlement replaces a reservation with the billed cost.
Settlement rejects a bill above the admitted liability, conflicting identities
or conflicting repeated costs. Duplicate delivery returns the existing result.

`BudgetController` defaults to an in-memory ledger. For restart persistence,
inject `SqliteBudgetLedger(path, budget_id=...)` into the controller, or pass it
as `budget_ledger` to the public traced `live_gateway` factory. Reuse the same
budget ID and limit after restart. SQLite transactions serialize reservations
and settlements across controllers. The ledger stores identities, digests and
cost metadata; trace artifacts separately retain request/reply evidence. Domain
ports keep filesystem and native-host bindings outside the domain. Pricing and
financial arithmetic remain canonical Rust operations.

Requests must use either `messages` or `system`/`user`. Anthropic preserves the
same conversation used for admission and refuses unsupported roles or decoding
controls. Decoding mappings are copied and frozen. Registry `open_weights` must
be an exact Boolean; file loading moved to
`infrastructure.model_registry.load_model_registry(path)`. The old domain file
loader was removed. Response token counts require nonnegative exact integers.
The configured default model is honored, and custom/live factories use the
current pricing clock.

Sakana and OpenRouter compatibility clients use the common bounded HTTP path;
`prefer_openai_sdk` remains an accepted argument but does not select a separate
SDK execution path. Success and error bodies have the same byte ceiling, strict
JSON decoding rejects duplicate keys and nonfinite constants, and error bodies
are not included in public failure messages. Ollama presence checks require the
exact tag (`name` means `name:latest`).

## Verification and scope

The final Windows replay passed **471 Python/consumer cases** and **31 native
provider tests** (one additional subprocess helper is intentionally ignored as
a standalone test). All **seven mutation probes** were caught by named tests.
Measured production provider branch coverage is **71.27%** (506/710 branches);
the proposed 95% target has not been achieved.

The validation receipt, source hashes, coverage report, test logs and seven
mutation probes are in
[`evidence/provider_review_repair_20261010/`](../evidence/provider_review_repair_20261010/).
The focused suite includes provider tests and named Woland/Symbol Game consumers.
The application E2E uses the public traced gateway, actual Rust budget host,
real loopback HTTP, durable trace artifacts, a SQLite restart and duplicate
generation settlement. Its artifact protector is explicitly a test fixture,
not evidence of production encryption.

Provider changes and shared request/result/ingress changes select the complete
focused suite in the fast gate, without the file-count cut or a base-failure
waiver. A dedicated PR workflow builds the native host before running provider
and consumer contracts on Windows and Linux.

The local replay is Windows only. Hosted CI, Linux execution, live vendor calls
and the full monorepo suite were not executed. Branch coverage is a measurement,
not a claim that a proposed 95% target or full testing has been achieved. The
provider architecture scan has no findings; the broader architecture gate still
reports an unchanged education-strands dependency outside this repair. See the
receipt for exact counts, commands and that failure.
