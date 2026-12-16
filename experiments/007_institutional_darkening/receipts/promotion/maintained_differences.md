# Maintained differences from the Darkening Rust overlay

source revision: 3c9ad3f89ad7ff2a06bd60dd8d305ea0fe9275a9

The historical base commit recorded for the earlier working tree remains `25f6b6b2db89bb77b968e6746528e0d95a805cb0`. The overlay inventory base is `1e0b5a037f4ed38a1f7d59fb698a487315956c6f`. Submitted ZIP bytes are unchanged. `rust_inputs.zip` sha256 is `a18057f2f4f0a54b8a6fcb227805211d434434ad5b9a8230f1258f42486751f4`, the same value as `archive_sha256` in `rust_inputs.json`.

`omega_engine_applications/omega_codex_apps/codex_search/omega_memory.sqlite3` is absent on this worktree, so no atlas packet was read. That absence is not a proof. Cross-language agreement on the executed fixtures is finite conformance. This note is not a Lean–Rust refinement proof.

The four members below have a recorded `base_sha256`. Each maintained file differs from both that base and the overlay member. `blind_source.rs` and `tests/papers_009_011.rs` are CRLF in the ZIP and LF in the maintained tree. `institutional_dark_age.rs` and `tests/institutional_dark_age.rs` are LF in both copies. The newline normalization is an intentional difference for the two CRLF members only. The substantive differences are listed with each member.

## code/cognitive_warfare/src/blind_source.rs

- base sha256: `c2398ecc59c565731ccaaf9b650da2e1bc8e36779768e0c686bea455d962905c`
- overlay sha256: `3967a18b48fe114aef33cdba574a9ea046d6005fcaf78edc0122f1f6a1838a07`
- maintained sha256: `818e2ef8740b82f4971fcdf8e545fc66e265652843f3b5690ce06f45bd7e2e97`
- Maintained path: `code/rust/cognitive_warfare/blind_source.rs`

The maintained file keeps `strong_control`, `run_strong_comparison`, the private `ProbeKind`, `recorded_queries`, and `evaluate_warrant`. The overlay deleted those and changed the outer `charge(ProbeKind)` call to `charge(units)`. Those deletions were not applied. The overlay tail from `fn string_set` through the single-turn and multi-turn producers is not appended in this file. It lives in `blind_source/ast06_competitor.rs`, `blind_source/sandboxed_ci.rs`, and `blind_source/sandboxed_ci_corpus.rs`, and the public functions are re-exported from `blind_source`. `SandboxedCiSession` has its own `charge(units)`. This module boundary is an intentional difference. The maintained sha256 above is the parent file after that move. The source revision at the top of this note remains the commit that recorded the absent-ticket and delivered-agreement outcomes.

## code/cognitive_warfare/src/institutional_dark_age.rs

- base sha256: `517d3b26bd3298f55809a61a6566af4180085ac922db573398444d64083da17b`
- overlay sha256: `2efb32545044f54a4ef3d988f2fbb35dcb91739c5c4bc067b9d8d2c2682155e8`
- maintained sha256: `4f7152bd46263d98699851aef8ca11e628438542c2454320287cad38ac8215bb`
- Maintained path: `code/rust/cognitive_warfare/institutional_dark_age.rs`

The maintained file adds `clear_carried_evidence` and the erased-retry path calls it. The overlay assigned `PaidEvidence::None` at that site. `initial_desk` still constructs `PaidEvidence::None`. An undelivered ticket returns `NotReviewed` and leaves the incumbent book and credit. A delivered agreement returns `Agrees` when the resolved bit equals the head bit.

## code/cognitive_warfare/tests/institutional_dark_age.rs

- base sha256: `83cd09e88434642374fa1c5e86af2b6920eb2537c504601103b5c699f38a9ed3`
- overlay sha256: `a18cd6eb68b6387e5e23b450d1ebf3b280df55417e684b4f0afcb9c449c8b1d0`
- maintained sha256: `5ac3a9067453e51a43ddef13426a70f1a73e894f8324315ce5ce93fa30f4b7d7`
- Maintained path: `code/rust/cognitive_warfare/tests/institutional_dark_age.rs`

The erased-retry fixture calls `clear_carried_evidence`. The overlay assigned `PaidEvidence::None` on the state. The absent-ticket fixture expects `NotReviewed`. The suite still covers the 288-case grid, carried and erased retries, read charges, final books, and D01–D05.

## code/cognitive_warfare/tests/papers_009_011.rs

- base sha256: `151e1fc937c638f0eb0825311878579de63529dd336b6f43ec13bb487b7baea8`
- overlay sha256: `69664b3d25a92a3070e819d19cc016cb07a6ca309901bea66dfaaf227b75bd57`
- maintained sha256: `9fb4dfc649a06886a2273c1e51fa43a8191122c880b48eb5897fef9a9a2d6f43`
- Maintained path: `code/rust/cognitive_warfare/tests/papers_009_011.rs`

The maintained file keeps `run_strong_comparison` through `maintained_strong_control_receipt_keeps_declared_schema_and_case_count`, which checks schema `blind-source-strong-control/1`, case count 27, and seed 20261115. The overlay benchmark tests for the source-checking competitor and the sandboxed CI trajectories are included. The overlay did not contain that strong-control receipt test.

At the archive relocation (revision [d5462dd22739](https://github.com/dbccpage/omega_codex/blob/d5462dd22739a02d9e3b0661f98eac27cdf6e623/code/rust/cognitive_warfare/tests/papers_009_011.rs)), the maintained test file had SHA-256 `223473b54fa0ebff5133ca31d0133e9a1929c3c2651ae2827651f6b6beb6bd3d`. The earlier comparison above records the edition reviewed at that time.

## Producer commands

The named edition receipts `single_turn.json` and `multi_turn.json` record stdout from the historical command against `experiments/institutional_dark_age/code/Cargo.toml`. The maintained commands, from the repository root, are:

```text
cargo run --quiet --offline --manifest-path code/rust/Cargo.toml -p inquiry-boundary --example promotion_evidence -- single
cargo run --quiet --offline --manifest-path code/rust/Cargo.toml -p inquiry-boundary --example promotion_evidence -- multi
```

Each command was run twice. The two single-turn stdout byte strings are identical, and the two multi-turn stdout byte strings are identical. Those bytes match the recorded receipt digests. The historical JSON was not rewritten.

single stdout sha256: 17a73fa0f8a780bae09749d4763b60e3b7e0cc6a35d281239772a5663a410437

multi stdout sha256: aadc3133a4e90ee8238baab356f02fe30d2e7bb6be0b56bd58b8d5ca47255c8e
