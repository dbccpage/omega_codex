# Symbol Game engine

A standalone game: choose vertex values so each edge difference matches its claim.
Rust owns every rule. Python validates shape and serves the API and page. No model
or network is needed. AuthorityEffect: None.

## Run

From this folder, with Rust stable, Python 3.11+ and (for the page test) Node with Playwright:

```sh
cargo build --release
python3 -m venv .venv && . .venv/bin/activate && pip install -e '.[test]'
python3 demo.py                                  # deterministic demonstration
uvicorn frontend.api.app:app                     # API and page on http://127.0.0.1:8000
cargo test && pytest                             # all tests
cargo install cargo-mutants && cargo mutants     # mutation testing
lean --run ../lean/HostFixtures.lean > tests/fixtures/host_cases.jsonl   # regenerate oracle cases
```

The Lean proofs need Mathlib v4.35.0; from a Lake project that requires it, run
`lake env lean` on `../lean/DiscreteCochainRetractionAndInvolutions.lean`.

## Layout

| Path | Holds |
| --- | --- |
| `src/domain` | problem, moves, host, certificates, rewriting |
| `src/application` | replay, preview, prompt |
| `src/infrastructure` | strict JSON and the one-request protocol |
| `frontend/` | contracts, session, controller, engine client, API, page |
| `tests/` | unit, integration, e2e; `reference.py` is a test-only checker |
| `audit/`, `rust_audit.json`, `contract_migration.json`, `correspondence.json` | records |
| `symbol_game*/`, `symbol_host_runtime/` | the deposited crates. They do not build here (their sibling crates are absent) and are kept as sources to recover from |

`sg` reads one JSON request on stdin and writes one JSON response. `{"command":"schema"}`
prints the contracts. Sessions live in server memory; export one to keep it. The API
has no authentication, so keep it on localhost.

Every request replays the whole log. Worst-case input costs about 0.06 s a proposal, so
a session filled with it can pass the 30 s engine timeout; the API then answers 503
and leaves the session as it was.
