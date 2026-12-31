# OEOS SHA-256 Event-Chain Binding — Verification Receipt

Bounded slice: **only** the SHA-256 event-chain binding from the OEOS
001 owed list (`STATUS.md`: "SHA-256/event-chain binding with pinned
tip" among the external adapters owed before any live use). Nothing
else in that list is implemented here.

## Pin

- Repository: `dbccpage/omega_codex`
- Base: live `main` at `b04d2b59c7b4e926f50ba468d59ea2d2a48b9b6a`
  (re-pinned at the start of this pass).
- Owner module at base: `omega_engine/os/OS.lean`, blob
  `e5ddc3af41a57069dee0e1785e44d11253ac797a`, 1,456 lines.
- Toolchain: Lean 4.35.0 (`leanprover--lean4---v4.35.0`), the
  toolchain used for every compile below.
- Gap verified at base: `OS.lean` defines no event-chain or digest
  type; it records cryptographic hashing as an external capability
  that fails closed (`ExternalKind.cryptoHash`; `AttemptId` docstring:
  "no content digest exists in this kernel (SHA-256 remains external
  and fail-closed)"). This slice closes exactly that gap, in a new
  module; `OS.lean` itself is unmodified.

## What was added

- `EventChain.lean` — Lean core-only module (`import OS`, namespace
  `OEOS`): `Digest`, fixed `genesis` (32 zero bytes), canonical
  encodings `encNat` / `encBudget` / `encodeEvent` / `encodeEntry`,
  the `Linked` chain relation over an abstract digest function,
  `chainHead` / `checkChain`, and the determination theorems below.
- `EventChainTests.lean` — kernel executable controls for the checker
  logic under a labelled **toy** digest function (not SHA-256).
- `event_chain_check.py` — the running checker. **SHA-256 is computed
  here, in the host layer**, by Python `hashlib` (OpenSSL-backed),
  over the canonical encoding specified in `EventChain.lean`. Lean
  core has no SHA-256; no Lean declaration in this slice computes or
  claims to compute SHA-256.
- `event_chain_fixtures.py` + `event_chain_fixtures/*.json` —
  generated fixtures (valid / tampered / reordered / truncated /
  wrong-genesis) over the `Tests.lean` happy-path event sequence.
- `test_event_chain.py` — host test suite driving the running checker
  as a subprocess.

## Evidence (commands actually run)

Lean, Lean 4.35.0, in a scratch tree containing base `OS.lean`:

- `lean --root=. -o OS.olean OS.lean` — exit 0 (2m50s; one pre-existing
  unused-simp-arg linter hint in `OS.lean`, untouched).
- `lean --root=. -o EventChain.olean EventChain.lean` — exit 0.
  Axiom audit (`#print axioms`, printed at compile time):
  - `OEOS.genesis_wellFormed` — `[propext]`
  - `OEOS.encNat_length` — no axioms
  - `OEOS.checkChain_sound` — no axioms
  - `OEOS.linked_chainHead` — no axioms
  - `OEOS.linked_digestAfter_last` — `[propext]`
  - `OEOS.linked_events_determined` — `[propext]`
  - `OEOS.linked_events_ne_of_digests_eq` — `[propext]`
  - No `sorryAx`, no `Classical.choice`, no added `axiom`/`admit`
    (token scan of both new Lean files: clean).
- `lean --root=. -o EventChainTests.olean EventChainTests.lean` —
  exit 0; all five toy-hash controls (`toy_valid_accepted`,
  `toy_tampered_refused`, `toy_reordered_refused`,
  `toy_truncated_refused`, `toy_wrong_head_refused`, each `by decide`)
  depend on **no axioms**.
- Regression: `lean --root=. --run Tests.lean` — **37/37 checks
  passed**, happy-path receipt printed, against base `OS.lean`.

Host checker (Python 3.12):

- `python3 event_chain_fixtures.py event_chain_fixtures` — fixtures
  written; valid head
  `4ec95f9b4f1cbddcd02c334d9be3c80768562d5a4f654d6d84db17ed9d2dcc69`.
- `python3 test_event_chain.py` — **6 tests, OK**: SHA-256
  empty-string vector pinned to the published value
  `e3b0c442…b7852b855`; valid accepted; tampered refused; reordered
  refused; truncated refused; wrong-genesis refused.
- Direct checker runs:
  - `valid.json` → `ACCEPT head=4ec95f9b…d2dcc69 events=5`, exit 0
  - `tampered.json` → `REFUSE head-mismatch`, exit 1
    (payload change: `finishExecution` costMicro 20 → 21, head kept)
  - `reordered.json` → `REFUSE head-mismatch`, exit 1
    (`preflight`/`start` swapped, head kept)
  - `truncated.json` → `REFUSE head-mismatch`, exit 1
  - `wrong_genesis.json` → `REFUSE wrong-genesis`, exit 1

Cross-layer encoding agreement (the contract both layers share):
a scratch Lean program printed `encodeEvent` bytes for all five
fixture events and one full `encodeEntry` (genesis + `start`); the
Python `encode_event` / `encode_entry` outputs are **byte-identical**
in all six cases (compared as integer lists, outputs recorded in the
pass transcript).

## What this establishes — and what it does not

Established: a recorded OEOS event sequence is bound to its head
digest — any change to a payload, any reordering, any truncation
changes the recomputed head and is refused by the running checker —
*relative to* SHA-256 collision resistance and to the checker
actually having run (it did, above). In the Lean layer, the binding
logic is proved over an abstract digest function.

Not established / explicit hypotheses:

- SHA-256 collision-freeness is **not proved**; in the Lean theorems
  it is the explicit hypothesis `hhash`. Likewise `henc`
  (entry encodings determine previous digest and event) is an
  explicit hypothesis of `linked_events_determined`, **not** a proved
  lemma about `encodeEntry` in this slice.
- `encNat` wraps values ≥ 2^64 modulo 2^64; encodings are unambiguous
  only for quantities below 2^64 (all OEOS ids and declared charges
  in the fixtures are far below this; no bound is enforced in code).
- A matching head does **not** establish that the events occurred,
  that any execution was verified, or that a task record is
  authentic. No verified status is claimed from record shape or from
  hashes alone.
- `OS.lean` is unchanged: in-kernel `ExternalKind.cryptoHash` still
  fails closed, and the chain is not yet integrated into the
  `step`/`replay` path or pinned to a live tip in any running system.

## Remaining fail-closed (unchanged, out of scope)

From the same owed list in `STATUS.md`, still owed and still
fail-closed: encrypted CAS; DPAPI (Windows) or equivalent key
protection; process isolation / sandbox; PostgreSQL persistence
shell (idempotency / outbox / recovery); loopback daemon / API.
Also owed: a native (in-repo Rust/Lean) event-chain verifier — an
estate SHA-256 owner exists at `code/rust/wdp/digest.rs`, but wiring
it to this encoding is a separate slice; the checker delivered here
is the host Python program named above.
