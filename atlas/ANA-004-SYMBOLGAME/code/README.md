# Symbol Game engine

A standalone game: choose vertex values so each edge difference matches its claim.
Rust owns every rule. Python validates shape and serves the API and page. No model
or network is needed. AuthorityEffect: None.

## Run

From this folder, with rustup, Python 3.12 and (for the page test) Node with Playwright:

```sh
python3 -m venv .venv && . .venv/bin/activate && pip install -r requirements.txt
cargo build --locked --release
python3 demo.py                                  # deterministic demonstration
uvicorn frontend.api.app:app                     # API and page on http://127.0.0.1:8000
```

## Check

CI runs these same commands (`.github/workflows/symbol-game-pr.yml`):

```sh
tools/check.sh rust            # format, lint, locked build, tests
tools/check.sh python demo     # tests and demonstration, on the engine built from this checkout
tools/check.sh contracts       # the 181 retired modules, rerun from git history
tools/check.sh lean            # supported theorems and what each rests on
tools/check.sh fixtures        # Lean answers the shared cases and 400 new ones; Rust must agree
cargo mutants                  # mutation testing, by hand (cargo-mutants 27.1.0)
```

The last two of `check.sh` need Lean and Mathlib: `cd ../lean && lake exe cache get`.
Versions are pinned in `rust-toolchain.toml` (1.100.1), `Cargo.lock`, `requirements.txt`,
`../lean/lean-toolchain` (v4.35.0) and `../lean/lake-manifest.json`. After a change to the
model or the cases, record new answers from `../lean` with
`lake env lean --run HostFixtures.lean < ../code/tests/fixtures/host_cases.jsonl`.

## Layout

| Path | Holds |
| --- | --- |
| `src/domain` | problem, moves, host, certificate finder, rewriting |
| `src/application` | replay, preview, prompt, completion |
| `src/infrastructure` | strict JSON and the one-request protocol |
| `frontend/` | contracts, session, controller, engine client, API, page |
| `tests/` | unit, integration, e2e; `reference.py` is a test-only checker |
| `tools/` | the checks, the case generator, the contract audit, the inventory |
| `correspondence.json` | each claim about Lean and Rust, and what kind of evidence it has |
| `axiom_ledger.json` | written by `../lean/AxiomLedger.lean`: what every theorem rests on |
| `contract_migration.json` | the retired contract modules and the ported sources |
| `symbol_game*/`, `symbol_host_runtime/` | the deposited crates. They do not build here (their sibling crates are absent) and are kept as sources to recover from |

`sg` reads one JSON request on stdin and writes one JSON response. `{"command":"schema"}`
prints the contracts. Sessions live in server memory; export one to keep it. The API
has no authentication, so keep it on localhost.

## The certificate finder

`{"command":"complete"}` returns proposals that finish the game: a cut to values of
least defect and a dual that certifies them. They pass the host's own checks on a copy
of the game before they are returned, and count only once submitted.

- **Problems it takes:** every problem the host accepts, connected or not. Weights must be
  positive and all numbers rational. It uses exact integers and no randomness.
- **What it returns:** `FOUND`, or `SEARCH_EXHAUSTED` when it reaches `max_steps`. The
  second is about the search only. Every problem has a certificate
  (`Graph.certificate_exists` in Lean), but that theorem gives no way to compute one.
- **Not proved:** that it always finishes (argued in `src/domain/finder.rs`), or how many
  steps it needs. The most seen is 50,053, with 64 vertices, 256 edges and coprime
  denominators. The limit is 100,000.

## Limits

64 vertices, 256 edges, weights and claims of at most 96 characters each and 4,096
together, 500 proposals, 4 MiB a request, and 2^26 bits of recorded vertex values and duals
a game. Every request replays the whole log. The slowest requests found inside these limits
took 10 s to replay and 18 s to replay and then search, on one 2026 cloud core; the API
gives up after 120 s with a 503 and leaves the session as it was.
