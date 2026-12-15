# Level Engine operations

AuthorityEffect: None.

The installed `symbol-game level-engine` command owns Level Engine orchestration.
The installed `level-engine` alias exposes the same verbs for one release.
Historical source files, records, rulings, and pins are preserved by the v1 evidence
archive and the disposition ledger. The original operations documentation is an
archived artifact rather than the current execution interface.

## Native engine

The lift certifier of the reading ladder, the binding digests and drift, and
the verdicts of the gate, freeze, pin, preflight, injection and Lean-audit steps
are computed in Rust (`omega_lifts::level_engine`) through the host action
`level_engine` (`omega_symbol_game/src/invoke/level_engine.rs`). Python runs the
subprocesses (git, pytest, coverage, lake, checker scripts), reads the files and
renders the payload specs. A missing host is the refusal
`LEVEL_ENGINE_NATIVE_UNAVAILABLE`; nothing falls back to Python. Set
`OMEGA_SYMBOL_GAME_HOST` to the built `omega_symbol_game` binary.

## Explicit context

Pass `--workspace` when an operation resolves historical Git objects, runs source
tests, or builds Lean. Pass `--vendor` with the pinned 19L57G1 clone itself. The
clone must match the exact commit and tree in the governance v2 PINS resource.
The command never discovers a repository by walking from an installed module.
A missing Git history is a refusal, not a synthetic receipt.

```console
symbol-game level-engine gate --list
symbol-game level-engine --workspace WORKTREE --vendor PINNED_CLONE pins verify
symbol-game level-engine --workspace WORKTREE --vendor PINNED_CLONE build --output-dir NEW_DIRECTORY
symbol-game level-engine --workspace WORKTREE --vendor PINNED_CLONE lifts check
symbol-game level-engine --workspace WORKTREE --lean-root LEAN_DIRECTORY lean generate --check
symbol-game level-engine --workspace WORKTREE --lean-root LEAN_DIRECTORY lean build
symbol-game level-engine --workspace WORKTREE --lean-root LEAN_DIRECTORY lean audit
symbol-game level-engine --workspace WORKTREE reach replay --clone 19L57G1=PINNED_CLONE
symbol-game level-engine --workspace WORKTREE reach ledger-check --clone 19L57G1=PINNED_CLONE
symbol-game level-engine preflight --output-dir GENERATED_RECORD_DIRECTORY
symbol-game level-engine --workspace WORKTREE --vendor PINNED_CLONE injections --test-only --only I3 --report NEW_REPORT.json
```

CLI context flags are accepted before the command or after its final verb.
Build requires a new output directory and refuses writes into the installed
research, evidence, and governance resource roots. It generates active v2 binding
addresses and records; it never rewrites preserved v1 receipts. `reach replay`
verifies historical receipts only. New active reach certification is refused with
`REACH_V2_GENERATION_UNAVAILABLE`: the preserved v1 verifier does not authorize
new Python functional calculations or new v1 receipts.

## Ownership

| Content | Canonical owner |
| --- | --- |
| Gate, bootstrap, pins, bindings, preflight, replay, mutation runner | `omega_engine_pfp.infrastructure.level_engine.host` |
| Research Python logic, fixtures, adapters and explicit context | `omega_engine_symbol_game.infrastructure.tower_research.level_engine` |
| Historical receiving-side codec and versioned registry resources | `omega_engine_symbol_game.infrastructure.tower_research.reach` |
| Archived original bytes and new active records | `omega_engine_symbol_game.infrastructure.tower_evidence.level_engine` |
| Pins, disposition, superseding ruling and historical rulings | `omega_engine_governance/contracts/level_engine/v2` |
| Lean certificate modules | `lean4/research_programs/level_engine` |

The 101 MSS-N target checkers remain the unchanged research-grade package
adapter. The v2 receiving registry names their installed paths at a recorded
Git commit, retaining each historical pin separately. Named functionals retain
the pinned Rust boundary; Python calculations do not acquire production or
mathematical authority through relocation.

## Rounds recorded after the relocation

A round that lands after the relocation records its rulings, outcome and
scoring in `omega_engine_governance/contracts/level_engine/v2/_docs/rounds/`
(round P7A: `ROUND_P7A.md`; round P7B: `ROUND_P7B.md`). The v1 archive keeps each earlier round's text.

## Local verification

The full `gate --step tests` keeps the original minimum 90 collected tests and
95 percent line and branch coverage requirements. It runs at most three explicit
test files per subprocess and appends coverage across those batches.
`gate --step tests-scoped --test-file PATH` is a separate check that explicitly
does not evaluate the full coverage gate. The gate prints the true exit code
and failing step for every executed operation.

The mutation registry retained all 162 authored cases (144 at the relocation;
I162 is round P7A's last embargo item, and I145-I161 are round P7B's). On
2026-11-10 the ladder certifier moved to Rust (`omega_lifts::level_engine`), and
I20, I26, I27 and I28, which edited the deleted Python ladder module, left the
registry. The same replaced maps are checked by `cargo test -p omega_lifts`
against the frozen Python outputs (`fixtures/level_engine_ladder_golden.json`).
`injections --test-only`
uses a disposable copy of the canonical packages; source mutations are restored
before the recovery run and never touch the original package. A missing mutation
anchor, a wrong refusal code, or a failed recovery remains a failed row.
`--list` inspects the cases without executing them.

Lean generation, sequential Lean 4.34 builds, and axiom-report verification are
separate checks. Successful Python tests, fixture parity, or archived receipt
replay alone do not establish a Lean proof or a broader theorem. Baseline defects
and unavailable external history must remain visible in migration receipts.
