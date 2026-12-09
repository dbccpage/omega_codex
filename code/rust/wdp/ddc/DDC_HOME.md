# DDC — one home

**Decision:** `code/rust/wdp/ddc/` (crate `engine_wdp`) is the
canonical home for DDC. Everything else is a consumer of it, a
re-export of it, or a bug.

## The three copies, and what happens to each

| Copy | Role | Verdict |
|---|---|---|
| `code/rust/wdp/ddc/` (14 files) | Canonical alphabet (`ddc_alphabet.rs`: `DdcOp`, `from_letter`, `RefusalReason`), parser (`parser.rs`: `DdcTapeParser`, `DDC_CANONICAL_LETTERS`, `BigRational` residuals), motif miner (`motif.rs`), tape rules (`tape_rules.rs`, new) | **Home. Keep.** |
| `omega_types::ddc_op::DdcOp` (`crates_rs/omega_types/src/ddc_op.rs`) | The alphabet *definition* the canonical crate mirrors; claims single-definition status with a census test (`tests/omega_wdp/test_ddc_single_alphabet.rs` fails if a second list appears) | **Keep as the definition**; `wdp/ddc/ddc_alphabet.rs` must stay byte-equivalent to it (same 8 letters, same `from_letter` accept set). Do not add a third list. |
| `omega_symbol_game/src/ddc.rs` (631 lines) | Tape *verification runtime action*: wire schema `DdcVerifyTapeRequestV1`, step laws, control transitions, hash chaining (`verify_tape`) | **Keep the action, delete the duplication.** Its local `canonical_letter` and `M_REASONS` are replaced by the canonical accept set and `RefusalReason` list (see below). |
| `experiments/pfp/pfp/workflows/wf0002/reference/ddc_alphabet.rs.txt` | Reference text, already present | Leave alone; it is a reference, not code. |

## The drift this closes

`omega_symbol_game/src/ddc.rs::canonical_letter` accepted the
dialect `{canonical letters} ∪ {Lambda, L}`. The canonical
`from_letter` accepts `{canonical letters} ∪ {\Lambda, Lambda,
Meta}`. Neither set is a subset of the other: the copy accepted
`L` (which the census test refuses in the strict path) and
rejected `\Lambda` and `Meta` (which the canonical path
accepts). The fix makes the copy call `DdcOp::from_letter`
(the declared-alias function) — `L` is no longer a letter,
`\Lambda` and `Meta` are. No other behaviour of `verify_tape`
changes: its step laws, control transitions, and hash chaining
are its own, and stay.

The canonical parser (`parser.rs::normalize_rune_letter`) also
maps `L` → `Λ`; that is the same drift on the canonical side
and is **not** changed here — it needs a separate decision,
because tapes already written with `L` may exist. Recorded,
not silently fixed.

## Exact-rational stacks (scoped, not reconciled here)

- Canonical parser: `num_rational::BigRational`.
- `omega_symbol_game` verification: `omega_kernel::Exact`.

This change reconciles the *letter* layer only. The two
rational stacks meet nowhere in this PR; converting between
them at the wire boundary is separate work, and claiming it
here would be false.

## Tape rules now checked in one place (`tape_rules.rs`)

1. Letters via `from_letter` only; `P` (hence the `CP` motif)
   is `UnknownLetter`.
2. `T` is absorbing — nothing after it.
3. After `M`, only `C`, `Λ`, `T`.
4. Empty tape refused.

`tape_rules.rs` is std-only and self-testing
(`rustc --test tape_rules.rs`); the Python parity model in
`omega_codex_improvement/v2/ddc/tests/test_ddc.py` checks the
same cases.
