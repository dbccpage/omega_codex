# Paper Change Log — `012_gr_sr_gm_bell_aleph_one`

**AuthorityEffect:** None.

## 2026-12-18

- Created directory structure under `experiments/012_gr_sr_gm_bell_aleph_one/`:
  - `code/` (`Cargo.toml`, `src/lib.rs`) — dependency-free (`std` only) Rust crate implementing exact rational arithmetic (`Rat`) and finite algebraic verifiers for `A-04`, `A-05`, `A-06`, `A-16`, `A-20`, `A-21`, `OP-3.5`, `OP-06`, `OP-07`, and `OP-09`.
  - `code/tests/` (`paper_claims.rs`) — `7` integration tests passing via `cargo test --offline` (`0` failed).
  - `lean/` (`Paper012Claims.lean`, PascalCase) — `import Init` only Lean 4.33.0 module checking finite witnesses and algebraic identities (`cycleSum3_gauge_invariant`, `cm_p03_cross_residual_det_neg_one`, `op06_relay_dominance_gap`, `exp09_second_diff_witness`, `affine_sq_second_diff_nonneg`, `chsh_det_bound`, `op35_j0_witness_nonzero`, `op35_j_delta_k2_contradiction`) with exit code `0` and zero `sorry`/`admit`/custom axioms.
- Fixed two bugs caught by the initial Rust test run:
  - Replaced derived lexicographic `Ord`/`PartialOrd` on `Rat` with exact cross-multiplication (`self.num * other.den` vs `other.num * self.den`).
  - Corrected the `OP-06` origin-gauge formula from `b_{ij} + a_j h_j - a_i h_i` (from the Nemotron output, which broke `S_{ij}` invariance for `a_i != a_j`) to the normalized gauge shift `b_{ij} + a_j (u_j - u_i)` (`u_i = h_i / a_i`).
- Created [paper_claim_ledger.md](paper_claim_ledger.md) covering `A-01`–`A-30`, `CR-01`–`CR-20`, `OP-3.5`, and `OP-06`–`OP-10`.
- Integrated [nemotron_ultra_output.md](../fugu/kimi/nemotron_ultra_output.md) via [docs/nemotron_ultra_op35_op10_receipt.md](docs/nemotron_ultra_op35_op10_receipt.md) (response ID `chatcmpl-dc6c9312-bd0c-4f1c-ba09-62044b574a87`, `Finish reason: stop`, `179.1s`), recording audit caveats for `OP-06` gauge notation, `OP-08` minimality claims, and `OP-09` `arccos` principal-branch scope.
- Launched live free-model verification run of stages `1` and `6` (`nvidia.py 1 6 --progressive --resume -o experiments/fugu/kimi/toe_stages_1_6_live.md`) to test OpenRouter/NVIDIA context-length acceptance, SSE streaming, `--progressive` chaining, and `--resume`.

