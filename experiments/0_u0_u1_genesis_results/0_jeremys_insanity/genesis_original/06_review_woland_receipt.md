# Review 06 — Woland receipt

AuthorityEffect: None.

Phases. Review, development, opposition, and arbitration below were carried out in this session on `06_woland-receipt` (`prompt.md`, `astra.md`, `fugu.md`, `nemotron.md`, and the three receipts). The fixture rows used by the chain are the sixteen histories Astra lists from the study. No separate lane transcript is attached.

## Review

DER-11 is the report-factorization test: on a finite history list, a decoder of the report exists exactly when equal reports carry equal answers. DER-370 selects which replay pair a later check inspects. Neither packet is an executor. Astra’s tally is the one the prompt prints: 13 verified histories, 4 of them with a write effect (`APPLIED` or `ACK_MISSING`), 9 without, and 36 unordered pairs that share `Verified` and disagree on the write. `current` wrote. `wrong_reference` did not. Both routed as `Verified`.

The three handoffs separate evidence from permission. The label alone establishes that the router reported a disposition. The label plus the exact finding reference identifies that finding’s bytes. The finding plus a live grant and both current endorsements is what lets the executor attempt the test write. The write step, not possession of the handoff, is the effect. Liv’s correction bytes are the same in `concern_only` and `question_revision`. The first difference is whether `(original, question)` sits in `revision_grants`. A grant to revise a question is not a grant to execute an answer. The shared allowance accepts each request of 2 and withholds `[2, 2]` because the sum is 4.

Fugu and Nemotron name the same pair, `current` against `wrong_reference`, as the earliest visible difference at the executor: the routed reference is `source` rather than the digest of the finding bytes.

## Development

`verified_label_split` takes those sixteen rows, keeps the `Verified` ones, and enumerates unordered pairs whose write-effects disagree. It calls `static_obstruction` first, so the receipt step uses the earlier decoder failure. On this fixture the computed return is 13 verified, 4 writers, and 36 pairs, including `(current, wrong_reference)`. The Lean names are `Obstruction` and `not_eliminable_of_obstruction`: same report, different demand, no decoder. The chain does not apply a grant and does not write a file.

## Opposition

The inference “a `Verified` label authorizes the write, or shows that the write already happened” is blocked by that pair. A decoder at `Verified` would have to return both true for `current` and false for `wrong_reference`.

A second block is the changed target with the finding file left intact. `wrong_reference` keeps the correct finding bytes on disk and routes a reference that does not resolve to them. The executor withholds and does not open a search for a better file. `bad_evidence` has the right name and the wrong bytes, and also withholds.

Task: decide whether the disposable test record was written. Comparison class: the verified histories in this sixteen-row fixture. Cost measure: one bit of effect (write versus no write) beyond the finding label. The label’s cost is not enough: 36 pairs pay that extra bit differently.

## Arbitration

- Kept, and matched: on this fixture the finding `Verified` does not decide the write (`Obstruction`, `not_eliminable_of_obstruction`, computed by `verified_label_split`).
- Kept, outside the chain: the handoff order Astra records. Label, then reference, then grant plus current endorsements. Only the last is an attempt, and only the write step is the effect.
- Rejected: the finding label, or a stale reference to a still-correct finding file, as permission to write.
- Still open: an attributable revision delivered through an application boundary, with lost corrections, stale approvals, blocked permitted actions, and duplicate writes measured on a live target. DER-370’s Rust check has no current execution receipt in the answers.
