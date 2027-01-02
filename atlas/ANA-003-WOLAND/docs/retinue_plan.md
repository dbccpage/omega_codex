# ANA-003-WOLAND — Retinue build plan on the standalone Symbol Game

**AuthorityEffect:** None. **Status:** plan only; nothing here is implemented.
Companion to `integration_plan.md`, which covers moving the existing trees.

## 1. Ownership

| Layer | Owns | Does not own |
| --- | --- | --- |
| Symbol Game (`ANA-004/code`) | problem, moves, host checks, events, replay, the move prompt | who proposes, how many, budgets, models |
| Woland Retinue (this programme) | seats, turn order, proposal collection, opposition, routing, run records | any acceptance rule |
| AlephIR | declaration extraction and retrieval | game state |
| Omega Engine | hosting and providers | semantics |

Dependency direction: Retinue -> Symbol Game. The Retinue calls `sg` through its
JSON protocol and never re-implements a check.

## 2. What exists

`omega_engine_woland/the_master_and_margarita/wolands_retinue.yaml` (v0.7.0) names
the seats and a bounded circuit: hella, begemot, koroviev, woland, master, bezdomny.
Twenty-six character sheets exist. A file-name and text search finds Python
mentioning most seats; it does not show that a seat's role is implemented, and it
finds none mentioning Berlioz. Treat every role as *proposed* until Phase W5.

Reusable code to assess first: `domain/packets.py` (work, proposal, challenge),
`infrastructure/typed_operad.py`, `infrastructure/providers/`, the replay and
prompt-family use cases, and the recorded circuit's narrative/trace rules. From
this folder's crates: `immune_fence.rs`, `prompt_artifact.rs`, `prompt_turn.rs`.

## 3. Missing in the Symbol Game (add only when a phase needs it)

- A proposer field richer than an id, if seats must be told apart in events.
- Persistence: sessions are in memory.

The game can already finish itself: the `complete` command returns proposals that end in a
certificate, or says that its search ran out of steps. The second never means that a
certificate does not exist. A seat may use it as an opponent or a check, through `sg` only.

## 4. Phases

| Phase | Input | Output | Done when |
| --- | --- | --- | --- |
| W1 Inventory | the Woland trees at one revision | per-file ledger | every file has a row and a hash |
| W2 Claim audit | this folder's ledger | adjudicated rows | each claim has a status and a witness or OPEN |
| W3 Contracts | packets.py and YAML | one typed contract set, Rust or Pydantic authority chosen | positive and negative fixtures pass both sides |
| W4 Recovery | W1 | smallest running circuit with a scripted proposer | it plays a game to SOLVED or OBSTRUCTED with no network |
| W5 Roles | the yaml and sheets | per seat: specified, implemented, experimental or proposed | each implemented seat changes an observable decision in a test |
| W6 Integration | `sg` protocol | adapter in the Retinue | no game rule appears outside `ANA-004/code/src` (test) |
| W7 Implementation | W4–W6 | begemot, koroviev, woland seats; provider adapters behind a port | replayable run record; refusals survive end to end |
| W8 Adversarial | W7 | attacks: stale proposals, forged digests, injected seat text, budget exhaustion | each attack is refused or recorded |
| W9 Lean | circuit transition rules | statements for bounded rounds and "no seat accepts" | compiled, axioms listed |
| W10 Demonstrations | W7 | two deterministic runs and one opt-in model run | commands reproduce the deterministic records |

**Priority:** W4 before W3 is complete: one seat proposing to `sg` with a scripted
reply is the first running thing. Blockers: provider credentials (only for the
opt-in run) and the absent sibling crates for the Rust `woland` tree.
