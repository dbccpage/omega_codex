# Null-cone bundle

Reading notes for Chandrasekaran, *An algebraic quantization of gravity from the null cone* (manuscript 23 November 2026; arXiv:2611.34924v1 [hep-th], 25 November 2026, 83 pages).

| File | What it holds |
|---|---|
| [`null_cone_reading.md`](null_cone_reading.md) | Six short posts and the six-section critical reading: clock support, closed AdS subset convergence, and the calculations that check out. |
| [`null_cone_letter_and_reconstruction.md`](null_cone_letter_and_reconstruction.md) | Letter to the author and the conditional reconstruction with the assumption ledger. |
| [`../algebraic_quantization_of_gravity_from_the_null_cone/3_paper.pdf`](../algebraic_quantization_of_gravity_from_the_null_cone/3_paper.pdf) | Original paper. SHA-256 `d17caccbee57cfbee6fc2eeed2e5a53467c9401be979fd2952aa2bf92d5443af`, 1,979,526 bytes, 83 pages. |
| [`../algebraic_quantization_of_gravity_from_the_null_cone/5_dissection.pdf`](../algebraic_quantization_of_gravity_from_the_null_cone/5_dissection.pdf) | Typeset reader. Its keyword records the SHA-256 of `5_dissection.md`. |

`3_paper.md` stays beside the original PDF. It is the PyMuPDF reading edition (6,614 source units), not a review note. The paper folder also keeps `1_README.md`, `4_replies.md`, `5_dissection.md`, `6_review_for_the_authors.md`, and `7_paper_rewritten.md` because `8_checks.py` and the PDF keyword read those filenames and bytes. The two reading files above are the joined copies of those notes.

## What the reading asks

What turns cancellation on each completed row of the AdS cut into convergence over arbitrary finite subsets? On the disjoint union, row sums of zero and unconditional subset convergence have the strength of a finite `Z_beta` unless an independent closed-gluing principle is supplied. The explicit split is `2p(1-p) Z_beta`: paired rows of `(+1/4, -1/4)` sum to 0 while negative-only subsets sum to `-N/4`.

Appendix C builds a clock on the closure of its form domain. Positive overlap of the incoming Gaussian gives a nonzero projection at some finite reading. Unit overlap is what (5.19) asks for. Footnote 18 marks the noncommuting estimate as a heuristic once the angular and radial regulators are removed.

Further open steps: whether (5.71) is an isometry on every connected filling, so that Parseval gives (5.73); and which finite local terms make the coincident graviton tensor in (6.13) obey the Ward/Bianchi identity after the Appendix D.2 subtraction.

Calculations that check on their stated terms include the JT clock, the Raychaudhuri clock, the one-channel `Li_2(e^{-2i/s})/(2s^2)` sum and its `g^3 log(2g)` term, Sen's `106/45`, `q = 257/302`, `x^2 = 257/347`, and the residue integral for (5.76).

## Epistemic rules

Each execution receipt records specific checks. Running `scripts/build_records.py` without `--from-receipt` emits an unreviewed inventory (`supported = 0`). Support is minted only from `records/check_execution_receipt.json` produced by `8_checks.py --emit-receipt`.

`2_dag.json` keeps withdrawn positions `W1`-`W8` in the open. Active claims are the current reading: 27 layered claims (`C1`-`C18` plus `C7a`-`C13a`).

| Coverage | Recorded state |
|---|---|
| Source transcription | 83 / 83 pages in `records/source_units.jsonl`, checked against `3_paper.md` and `records/source_manifest.json`. |
| Claim decomposition | 27 claims in `2_dag.json`, with receipt-bound records in `records/typed_claim_reviews.json`. |
| Assumptions | Section 3 of the dissection, and the two-column ledger in the reconstruction. |
| Citations | 84 / 84 references and 141 in-text citations joined to `source_units.jsonl`. Primary-source support for those citations is unchecked. |
| Proof and computation | `8_proofs.lean`, `8_checks.py` with `scripts/gram_audit.py`, and `7_paper_rewritten_checks.py`. |
| Numerical support | Residue and quadrature on (5.76); truncation and small-g checks on (4.33); exact rationals `106/45`, `257/302`, `257/347`. |
| Reader PDF | `5_dissection.md` to `5_dissection.pdf`, with a `source-sha256` keyword. |

## Replay

From `algebraic_quantization_of_gravity_from_the_null_cone`:

```powershell
py -3.12 scripts/build_records.py
py -3.12 8_checks.py --pdf
py -3.12 8_checks.py --emit-receipt
py -3.12 scripts/build_records.py --from-receipt records/check_execution_receipt.json
py -3.12 8_checks.py --selftest
py -3.12 7_paper_rewritten_checks.py
lean 8_proofs.lean
```

Rust replay of the native calculations and the two-boundary comparison for (5.71):

```sh
cargo run --locked --manifest-path ../rust/Cargo.toml -p null-cone-replay
python scripts/package_rust_replay.py null-cone-rust-companion.zip
```

Notes for that package: [`../rust/null_cone_replay/NATIVE_CALCULATIONS.md`](../rust/null_cone_replay/NATIVE_CALCULATIONS.md) and [`../rust/null_cone_replay/README.md`](../rust/null_cone_replay/README.md). The archived claim-DAG receipt is `records/claim_dag_validation_receipt.json`.
