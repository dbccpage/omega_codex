# Symbol Game programme: record

**AuthorityEffect:** None. **Date:** 2026-12-31. **Pull request:** #1888.
**Verdict: READY_FOR_MERGE_WITH_EXPLICIT_LIMITATIONS.** The standalone game is complete and
checked. The limitations are in sections 5 and 10.

## 1. Commits

| | |
| --- | --- |
| Base of the programme | `b84017a30dc06f391e22760d94424195836d0e05` |
| `main` merged into this branch at | `d00f6a4d38820d79056d0eba2076c36ffe8b794c` |
| Head that the results below were run on | `aea87f3cb01e52f29e85b00b0c4671a900f4796f` |

The commit that adds this record follows that head and changes only this file.

## 2. Changes in the completion pass

- **Certificate finder.** `code/src/domain/finder.rs`, recovered from
  `atlas/ANA-090-LGGR/code/rust/lggr/graph_repair.rs` and changed as its header says. The
  command is `complete`. Problem domain and assumptions: `code/README.md`.
  Not used: `src/solvers` network simplex (128-bit integers overflow on allowed input, and
  its crate is absent); the other candidates only check certificates.
- **Runnable Lean model.** `lean/HostFixtures.lean` answers 275 shared cases; Rust must agree.
- **Contracts.** Every retired module was run again from history (section 8).
- **Lean ledger.** `lean/AxiomLedger.lean` writes `code/axiom_ledger.json` and fails if a
  supported theorem rests on anything but Lean's three standard axioms.
- **Old Lean files.** Theorems of `Protocol.lean` and `Supplement.lean` that rest on `sorry` went from
  240 (167 and 73) to 100 (66 and 34), by adding proofs. Those 100 and five open definitions
  are kept and named in the ledger; none of them was refuted. The declared axiom `ModeEntered` had no
  dependents. It is now the definition its companion file already used, and the theorem
  drafted about it is proved. Nothing supported imports either file.
- **CI.** Two jobs in `.github/workflows/symbol-game-pr.yml` run `code/tools/check.sh`.
- **Size.** The pull request adds 8,017 lines; it added 41,257. By kind: source 2,124; tests
  1,648; Lean 1,082; generated records, fixtures and lock files 1,727; tools and CI 888;
  prose 535. The file inventories (33,000 lines) are no longer stored. `code/tools/inventory.py`
  rebuilds them, checked byte for byte except for rows about files this branch changed. What was
  found by reading stays in `code/tools/rust_findings.json`.

### Older components, and what the game needed from them

| Component | Found in | Decision |
| --- | --- | --- |
| Certificate construction | `ANA-090-LGGR/.../graph_repair.rs` | ported |
| Critical peaks | `symbol_game_runtime/rewriting/peak.rs` | not ported: two replays and two reachable sets give the same verdicts (`a_critical_peak_is_decided_by_replay_and_reachability`). Its pinning of presentations is unique and stays there |
| Proposal and host-result packets | `symbol_game_runtime/packets.rs` | already present as `Proposal`, `Verdict`, `Event`. Its frontier and budgets belong to Woland |
| Prompt representation | `prompt_artifact.rs`, `prompt_turn.rs`, `immune_fence.rs` | already present as `sg.prompt.move/v1`. Prompt lineage and fences belong to Woland |
| Replay and refusals | `symbol_game_host.rs`, `refusal.rs` | already ported, repaired |

`symbol_host_runtime` is a renamed fork of `symbol_game_runtime` (checked line by line for the
host file only).

## 3. Mathematical claims established

Proved in Lean about the Lean definitions (`paper_claim_ledger.md`, SG-01 to SG-04, SG-06, SG-08):
the certificate check is sound; every problem has a certificate, reached in at most two moves;
no sequence of moves makes a recorded minimum or a status false; a refused move changes
nothing that follows; the runnable model is the model of these theorems.

## 4. Claims refuted

- The recovered search is fast on small problems. Five vertices took it over 100,000 steps.
- A search that stops shows that no certificate exists. Every problem has one.
- The 181 modules shared one class. Their default identities differed (section 8).
- Input within the limits keeps the engine responsive. See defects 13 and 14.
- The API refuses what the engine refuses. See defect 15.
- `Protocol.lean` needs a project axiom.

### Defects found, each repaired with a regression test

1 to 12, from the first two passes: a deserialized problem skipped validation; `claimed_defect` was
ignored; digests joined unframed strings; a long exact defect could not be submitted; coprime
denominators took 17 s to open; a solvable path had no expressible answer; preview offered
proposals that were refused; proposer ids took control characters; a reworded log left every
digest unchanged; the prompt omitted event ids; a game starting at zero had no minimum; the API
could run a stale binary.

13. A 0.7 MB session gave a 266 MB answer, because each event keeps a whole section. A game
    now has a limit on the values it records.
14. A full session of values with coprime denominators took 42 s, over the API's timeout. It takes
    10 s (greatest common divisors are taken in parts), and the timeout is 120 s. The speed has no
    test, since a timing test would fail on a slow machine.
15. The API took the last of two duplicate JSON fields, and answered 500 to `NaN` and to unpaired
    surrogates. It now refuses all of them with 400.
16. `preview` and `complete` offered proposals to a game with no room for them.

## 5. Outstanding assumptions

- No theorem connects the Rust code to the Lean model.
- The search always finishes: argued on paper in `finder.rs`. No step bound is known. The most seen
  is 50,053 of 100,000 allowed, so an allowed problem might still end in `SEARCH_EXHAUSTED`.
- An optimal answer always fits the literal limits: classical, not mechanized.
- num-bigint, num-rational, SHA-256, the Rust compiler and the Lean kernel are trusted.

## 6. Commands

From `code/`, with the versions in `code/README.md`:

```sh
tools/check.sh rust python demo contracts
tools/check.sh lean                      # after: cd ../lean && lake exe cache get
SG_SEED=20261231 tools/check.sh fixtures
cargo mutants -f src/domain/finder.rs -f src/domain/game.rs -f src/domain/exact.rs -f src/application/mod.rs -f src/infrastructure/mod.rs
```

## 7. Results

rustc 1.100.1, clippy of the same release, Python 3.12.3, Lean 4.35.0, Mathlib v4.35.0, cargo-mutants 27.1.0.

| Check | Result |
| --- | --- |
| Format, lint with warnings as errors | pass |
| `cargo test --locked` | 49 passed, 0 failed |
| `pytest`, browser test included | 53 passed, 0 failed |
| Demonstration | equal to `tests/fixtures/demo.txt`, digests included |
| Lean | supported files compile with no `sorry`; 21 of 21 supported theorems rest on standard axioms only |
| Shared cases | 275 of 275 agree; 400 new problems and games agree (seed 20261231); 1,500 games agreed earlier (seed 77) |
| Mutation of the Rust | 255 planted faults in the finder, host, arithmetic, use cases and protocol. 41 do not compile; 4 survive. Three of those change only speed or memory. The fourth moves the limit on recorded values by one bit |

Each gate was also seen to fail on a planted fault: a changed answer in the shared cases, a changed
demonstration, a `sorry` in a supported file, a project axiom under a supported theorem, and an
import of a retired module. The last one also failed on GitHub when this record first named a
retired module; the audit now lists the record as prose. The Python code was not mutation tested.

Red checks on the pull request that are not about this work: `Fast gate`, `Web product checks` and
`Development CI` fail on every pull request, because files they need are missing from `main`.

## 8. Contract retirement

`code/contract_migration.json` has a row for each of the 181 modules: git blob, SHA-256, kept YAML and
its SHA-256, whether the data is equal, and any difference in behaviour. The receipt is
`tools/check.sh contracts`, which runs every module again from history.

- Data: equal in 181 of 181.
- Interface: six names. `validate_contract()` never ran; its import is not in the repository.
- Behaviour: equal in 180. `docs/pcc_obstruction_contract.py` supplied the placeholder
  `urn:omega:unnamed` for a document with no `contract_id`. Decision: it stays absent. The
  document names itself by `packet_id`.
- Consumers: none. Three tracked files name a retired module without using it: a stored list of
  duplicates, the test of the ledger, and this record. Searched: imports, dynamic loading, file discovery and the 181 names, in every
  tracked file. Code outside this repository was not searched.

## 9. Lean and Rust

`code/correspondence.json` classifies every link by topic and says what is unproved. In short: the
model is `LEAN_VERIFIED`; every link from Rust to it is `DIFFERENTIALLY_CHECKED` and no more; digests,
the proposal envelope and resource limits are outside the model and `COMPUTATIONALLY_CHECKED`.

## 10. Remaining blockers

None for the standalone game. For the wider consolidation:

- 262 of the 288 older Rust files are inventoried but not adjudicated, and none of the three deposited
  crates builds here, because sibling crates are absent.
- 227 YAML contracts are kept as they are. Their Rust owners are absent.
- `FutureFaithfulness.lean` and `Replay.lean` need modules of `fm/lean/Aleph` and are not in the Lean build.
- `.github/workflows/symbol-game-docs.yml` calls a script that is not on `main`. It was left alone.

## 11. Next task

Phase W4 of `../ANA-003-WOLAND/retinue_plan.md`: one Woland seat that proposes to `sg` with a scripted
reply, and plays a game to a terminal state with no network and no rule of its own.
