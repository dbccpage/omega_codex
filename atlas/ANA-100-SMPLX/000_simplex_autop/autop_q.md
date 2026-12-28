# AutoP-Q: the question machine

Date: 2026-12-09.
Status: design. No compiler is added by this file.
Parent review: `autop_review.md`.

An agent does not write Lean, Rust, or Python. An agent asks one question. The question compiles to a bundle. A sequencer runs the bundle on a checker that already exists in this repository. The checker returns a receipt. The receipt is the only object the next question may cite.

That is the whole language. Lean's kernel, Rust's ownership, and Python's notebook are implementation metal under the checkers, the way microcode sits under an instruction set. They are not the agent's source, and they are not the agent's object code.

## What the 2026 crates already are

| Crate | Path | What it actually executes |
| --- | --- | --- |
| `auto_p` | `code/rust/autop/auto_p` | Parses a geometric `.atp` surface into PTIR and `ATPB` bytecode (`Halt`, `Object`, `Morphism`, `Tensor`, `TopologicalBraid`, `DualWitness`, …). `emitter.rs` prints Rust that calls `FiniteCategory`. `codegen.rs` prints QIR text that declares braid and measure intrinsics. `lib.rs` says the Lean bridge, topos, and engine siblings are stubs. `DualWitnessCertificate` is three booleans. |
| `omega_autop_s1` | `code/rust/autop/autop_s1` | Profile `omega.c5.v1`. A public case and a priced offer relation compile to one separating read and a minimum edit plan. The verifier enumerates the 16 vertex labelings and does not call the planner. Outcomes: `Checked`, `Refused`, `Stopped`, `Unresolved`. No hardware driver. |
| `omega_autop_s2` | `code/rust/autop/autop_s2` | Profile `omega.finite.v1`. Pure records, entities, relations, and first-order functions inside a fuel budget. The only effect is one terminal `c5.resolve`, which lowers to S1. Ordinary replay is the same evaluator again. S2's own text says this is not a Lean theorem. |
| `omega_atpu` | `code/rust/atpu/omega_atpu` | Ops `RankModP`, `RankQ`, `BettiModP`, `BettiQ`, `Persistence`, `CheckBoundarySquaredZero`. The engine proposes. The host admits by comparison and does not re-run elimination. Verification classes: `AnswerCertified`, `ResidualChecked`, `NoAcceptedEvidence`. No floats. CUDA is compile-checked and unmeasured on a device. The Verilog rank checker matches Rust in simulation and has not run on a board. |
| `omega_atpu_c5` | `code/rust/atpu/atpu_c5`, `atpu_c5_protocol`, `atpu_c5_firmware` | 128-byte frames: `HELLO`, `ARM_BENCH`, `ARM_MANUAL`, `BENCH`, `OBSERVE`, `CLOSE`. CRC binds a frame. It does not authenticate a device. The Pico 2 image has not been flashed. |

The paper-folder harness in `scripts/verify_autop_examples.py` still points at `omega_engine/crates_rs/auto_p` and `omega_simplex_autop/examples`. Those paths are absent. The bins that exist are `autop-check`, `autop-sql-nf`, `autop-s1`, `autop-s2`, `atpu_run`, and `atpu_verify`, under `code/rust`. AutoP-Q does not revive the paper harness.

## The replacement

Three languages leave the agent's hands.

Lean leaves because the fragment AutoP-Q accepts is closed. S1's certificate is the independent labeling, not a proof term. ATPU's certificate is a matrix factorization the host multiplies. A question outside those checkers has no Lean fallback. It stops as `Absent`. Calling Lean to cover the gap would put an open kernel back in the agent's loop and would smuggle uninterpreted `proof` blocks through as success. GödelGate stays an instruction-set rule: no opcode checks the checker, and no receipt says the machine is consistent.

Rust leaves the agent's source because effects, allocation, and lifetimes are not expressible. S2 already drew this line. Pure functions cannot construct a capability or call an action. The only action body is one `c5.resolve`. Fuel is charged before the visit. Overflow stops. The agent names a budget. The sequencer owns the memory.

Python leaves because an experiment is an `observe` receipt, not a notebook. A numeric probe that is not an `AtpuOp` or an S2 value is not a result. `observe` never changes a witness.

What remains on the far side of the ISA is Rust, and a pinned Lean census for the S1 carrier only. That census is a second implementation of the same 16 labelings. It is not a language the agent programs. The CUDA proposer and the Pico image stay proposers. The host checker is the authority.

## Source: one question

ASCII. `#` comments. One `ask` per file. Identifiers match the S2 rule: `[A-Za-z][A-Za-z0-9_]*`, at most 64 bytes. Budgets are `u64`. The capability is not in the file. The host injects it, as S2 already injects `cap`.

```text
ask cheapest_repair
  carrier hidden_chord
  given outer = bits4(1)
  given editable = edges(e01, e32)
  given offers = set[
    {instrument: chord, price: 3},
    {instrument: left_face, price: 1},
    {instrument: right_face, price: 2},
    {instrument: outer_parity, price: 0}
  ]
  spend read 2
  spend edit 2
  want minimum_edit
  admit Checked
```

```text
ask tetrahedron
  carrier boundary
  given facets = [[0,1,2],[0,2,3],[0,1,3],[1,2,3]]
  primes 2147483647, 2
  spend cells 200000
  spend dense 50000000
  want BettiQ
  admit AnswerCertified
```

```text
ask prepared_offers
  carrier finite
  given board = Board{id: id<Board>(1), version: 1, outer: bits4(1), editable: edges(e01)}
  given offers = Offers{ ... }
  want offers_for(board, offers)
  admit EvaluationReplayed
```

`admit` is the demanded verification class. A weaker class does not satisfy it. `ResidualChecked`, `Stopped`, `Refused`, and `Unresolved` are real answers, and they are not repairs. S1 already says a stopped result is not an accepted repair. ATPU already exits 0 only for `AnswerCertified`.

An agent program is a list of asks. A parent may launch a child only by subtracting the child's budgets from its own before the launch. The child receives a host-minted capability. Capabilities do not cross asks. A child's `AnswerCertified` or `Checked` receipt discharges the parent only when the parent's statement is identical to the child's statement and the carrier is the same. Any other citation is an `observe` record.

There is no `fix`, `search`, `optimize`, or `repair` keyword. S1 may search internally while planning. The certificate is the labeling enumeration. The agent receives the certificate and the prices. The agent does not receive a license to call the search a proof.

## Core

Five forms. Nothing else elaborates.

| Form | Lowers to | Checker that already exists |
| --- | --- | --- |
| `Value` | S2 expression: `Nat64`, `Bool`, records, enums, relations, `let`, `if`, query, aggregate | `omega_autop_s2` compile / invoke / verify |
| `Resolve` | One S1 case: outer bits, editable mask, offer rows, budgets | `omega_autop_s1` planner plus independent labeling verifier |
| `Algebra` | One `AtpuOp` | `omega_atpu::verify`, comparison only |
| `Frame` | One C5 command byte | `atpu_c5_protocol` decoder. Not evidence until a flashed board returns a stable sample |
| `Hole` | No term | Sequencer stops. Witness stays `Absent` |

Elaboration rules:

- A `want` of `minimum_edit` on carrier `hidden_chord` must be a `Resolve`. Both hypothetical chords must be repairable before a read, which is S1's domain. One feasible completion is outside the profile.
- A `want` of `BettiQ`, `BettiModP`, `RankQ`, `RankModP`, `Persistence`, or `CheckBoundarySquaredZero` must be an `Algebra`. Primes are admitted by `admit_op` before any certificate is trusted: prime, non-empty, no repeats, shapes inside the cell bound.
- A pure `want` whose type is an S2 type must be a `Value`. It cannot mention `observe` or `spend`.
- A `Frame` may be asked. Its receipt class is `ProtocolOk` at most. `ProtocolOk` does not satisfy `admit Checked` or `admit AnswerCertified`. USB origin and GPIO truth stay explicit trust assumptions, as `atpu_c5` already states.
- A geometric declaration (`sheaf`, `manifold`, `operad`, a PTIR `TopologicalBraid`, a `FadeevPopovGhost`) elaborates to `Hole`. The `.atp` corpus remains the archive of those declarations. It is not Q-Core.

`DualWitness` does not become a core form. Three booleans and a Blake3 string are not a witness the host multiplied.

## Machine: QISA

Magic `ASK1`. One bundle per ask. The bundle is the object code.

```text
0..4     magic ASK1
4        version 1
5        class: Value=1 Resolve=2 Algebra=3 Frame=4
6..14    question digest, first 8 bytes of the source digest
14..22   spend vector, little-endian u64 slots used by that class
22..     payload
tail     demanded verification class, u8
```

Payloads are not new inventions:

- `Value` and `Resolve` carry the exact S2 or S1 source bytes the existing compilers already accept, plus the request id. S2 already commits to raw source, raw input, and entry. S1 already binds contract digest, source digest, case, version, and request id.
- `Algebra` carries the `AtpuOp` JSON that `atpu_run` already accepts.
- `Frame` carries one 128-byte C5 frame.

The sequencer is a state machine with four steps.

1. Charge the bundle's spend vector. If the parent budget underflows, stop with `NoAcceptedEvidence` and run nothing.
2. Dispatch the payload to the existing binary for that class. The proposer may be the S1 planner, the S2 evaluator, the ATPU CPU engine, or the unmeasured CUDA engine. The proposer is not trusted.
3. Run the matching checker on the pair `(payload, proposal)`. S1 enumerates labelings. S2 recomputes the public evaluation and delegates the certificate to S1. ATPU recomputes products and rebuilds the proposition from the op. A digest match alone is not authority. S1 already says this. ATPU already ignores `engine` and `crate_version`.
4. Halt only when the checker's class equals the demanded class. Anything else is a typed stop. The process exit follows the checker: ATPU's 0, 4, 5, 1, 3, 2, and S1's 0, 2, 3, 4, 1.

There is no fifth step that emits Rust, Python, LLVM, or QIR. `emitter.rs` and `codegen.rs` stay where they are. They print text. Text is not a receipt.

Instruction selection inside `Value` is the S2 evaluator's own steps, which S2 already refuses to call a machine-instruction count. Instruction selection inside `Algebra` is the host's comparison, not the engine's elimination. The machine code of AutoP-Q is the bundle plus that check. A stack program appears only where S2 already evaluates exact `Nat64` arithmetic with overflow stops. That is the FiniteExact fragment. It does not grow into a general register machine in this design.

## Agentic loop

An agent is a parent ask that may buy children.

- Budget is subtracted first. A child that has not been paid does not start.
- The child capability is minted by the host. The parent cannot copy its own capability into the child source. S2 already omits `cap` from the public JSON.
- The parent may store the child's receipt as an observation always. It may discharge its own `want` only on identity of statement, carrier, and a strong class (`Checked` or `AnswerCertified`).
- Two children that read the same S1 request id collide. The second is `Refused`. S1's ledger already refuses a second issue of the same request id. Rechecking a saved record does not issue a new read.
- A strategy that ranks children by a score is outside the certificate. The parent may `observe` the scores. It may `admit` only a child whose checker passed. Ranking is not a `want`.

This is the agentic reasoning system: questions buying checked questions, under a fuel ledger, with observation sealed off from certification. It is small enough to implement as a driver over `autop-s1`, `autop-s2`, and `atpu_verify`. It does not require a new kernel.

## What this design refuses to build

- A Lean elaborator, a Rust emitter, or a Python runtime as the success path.
- PTIR `ATPB` as the agent ISA. Those opcodes describe diagrams. Several of their engines are stubs.
- QIR braid text as machine code. Nothing in this tree executes `@__quantum__qis__braid__body`.
- CUDA numbers as evidence before `atpu_cuda` has passed on a device. The README already says to treat them as unmeasured.
- A Pico observation as a physical fact. The firmware README says the image has not been flashed. Frame decode is allowed. `admit Checked` on a frame is rejected at elaboration.
- Diamond, Coal, and the paper-folder Betti tables as compile success. Those numbers were not measured by the pytest run recorded in `autop_review.md`.
- Self-certification. The host checker is not an ask. An agent that asks "is AutoP-Q consistent?" elaborates to `Hole`.

## Build order

The first binary is a driver, not a new language implementation.

1. Accept the three `ask` examples above and print the S1 source, the S2 source, or the `AtpuOp` JSON they denote. Refuse a `sheaf` file with `Hole`.
2. Shell the printed payload to the existing checker and require the demanded class. Record the checker's exit and the receipt bytes.
3. Add parent/child budget subtraction and the request-id collision as a sequencer test. Use S1's existing refusal for the collision.
4. Touch C5 frames only as decode tests against `atpu_c5_protocol`. Do not claim a measurement.

Until step 2 exists, AutoP-Q is this document. The geometric grammar, the `.atp` corpus, and the blocked Python harness stay as they were in the parent review.
