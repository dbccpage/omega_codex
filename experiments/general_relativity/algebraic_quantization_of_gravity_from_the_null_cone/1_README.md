# Null-cone algebraic quantization of gravity: full paper dissection

This bundle reviews Venkatesa Chandrasekaran, *"An algebraic quantization of gravity from the null cone"*, November 23, 2026 (`arXiv:2611.34924v1 [hep-th]`, 83 pages; copied unchanged to `3_paper.pdf`).

## Files in reading order

| File | Role |
|---|---|
| `1_README.md` | This guide, epistemic rules, 7-dimension coverage, and replay commands. |
| `2_dag.json` | Machine-readable goals (`G1`–`G6`), atomic claims (`C1`–`C18`), withdrawn claims (`W1`–`W6`), and file inventory. |
| `sources/an_algebraic_quantization_of_gravity_from_the_null_cone.pdf` | Relocated original source PDF (`d17caccbee57cfbee6fc2eeed2e5a53467c9401be979fd2952aa2bf92d5443af`). |
| `3_paper.pdf`, `3_paper.md` | Pinned 83-page source PDF (`d17caccbee57cfbee6fc2eeed2e5a53467c9401be979fd2952aa2bf92d5443af`) and full PyMuPDF reading edition. |
| `4_replies.md` | Six short summary posts (`<= 500` chars each), bound to `2_dag.json` IDs. |
| `5_dissection.md`, `5_dissection.pdf` | Back-to-front 6-section reader dissection and typeset PDF bound by `source-sha256`. |
| `6_review_for_the_authors.md` | Constructive, equation-anchored letter to the author (`A1`–`A5`, `B1`–`B5`, misprints, roadmap). |
| `7_paper_rewritten.md`, `7_paper_rewritten_checks.py` | Clean-room conditional reconstruction and 26 SymPy/NumPy/SciPy/Fraction checks. |
| `8_checks.py` | Single-command deterministic replay (`--selftest` 6 traps, `--pdf`), importing `scripts/gram_audit.py`. |
| `8_proofs.lean` | Core Lean 4.33.0 bounded proofs (no Mathlib, zero `sorry`, 18 `#print axioms`-checked theorems). |
| `records/` | Page custody (`paper_intake.yaml`), 84-ref ledger (`reference_ledger.yaml`), `gram_example.json`, Pydantic `paper_typing` records, Rust `validate_claim_dag` receipt, PDF validation receipt. |

## Epistemic rules and 7-dimension coverage

- **A claim stands only on a check.** Consensus or model confidence carries zero weight.
- **Keep mistakes in the open.** `2_dag.json["withdrawn"]` preserves `W1`–`W6` (Footnote 23 self-audit plus retired overbroad critique objections) openly.

| Coverage dimension | Recorded state |
|---|---|
| 1. Source transcription | 83 / 83 pages extracted via PyMuPDF (`records/source_units.jsonl`, `6,614` lines); key displays visually checked from PDF pages. |
| 2. Claim decomposition | 18 atomic claims (`C1`–`C18`) in `2_dag.json` + Pydantic `TypedClaim` records in `records/typed_claim_reviews.json`. |
| 3. Assumption accounting | 16 imported structures in `5_dissection.md` §3 + 2-column ledger in `7_paper_rewritten.md`. |
| 4. Citation support | 84 / 84 references `[1]`–`[84]` and 141 in-text citations resolved bidirectionally (`records/reference_ledger.yaml`); primary-source support unverified separately. |
| 5. Proof / computation scope | 18 core Lean 4 theorems (`8_proofs.lean`) + 18 Python check suites (`8_checks.py`, with `scripts/gram_audit.py`) + 26 clean-room checks (`7_paper_rewritten_checks.py`). |
| 6. Empirical / numerical support | Quadrature checks on `(5.76)`, numerical series `(4.33)`, exact rational checks on `106/45`, `257/302`, `257/347`. |
| 7. Reader presentation | `5_dissection.md` -> `5_dissection.pdf` (6-section conformance + `source-sha256` binding + visual contact sheet). |

## Running the checks

```powershell
py -3.12 8_checks.py --pdf
py -3.12 8_checks.py --selftest
py -3.12 7_paper_rewritten_checks.py
lean 8_proofs.lean
cargo run --offline --manifest-path ../../../code/rust/Cargo.toml -p engine_wdp --example validate_claim_dag -- experiments/general_relativity/algebraic_quantization_of_gravity_from_the_null_cone/records/claim_dag.json
```
