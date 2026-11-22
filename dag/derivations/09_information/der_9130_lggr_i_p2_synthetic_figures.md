# DER-9130: LGGR I P2 synthetic figures and tables

P2 is a computed-fixture claim. This import reproduces the publication's four panels and the eight shipped notebooks, including their two data frames and all 37 code cells. It adds no empirical result or new general theorem. The published paper and original figures remain unchanged.

## Source and coverage

The source is LGGR commit `5a132051a6ca5f44eed0d3e72c964d524b04208f`. [Producer inventory](lggr_i_p2_synthetic_figures/producer_inventory.json), [cell correspondence](lggr_i_p2_synthetic_figures/cell_correspondence.json), and [source custody](lggr_i_p2_synthetic_figures/source_custody.json) identify every producer, code-cell hash, captured output, and preserved image. The captured original execution ran all 37 cells and produced nine SVG reference renderings without errors. Python is needed only for the already recorded original-source execution; the imported implementation and replay checks are Rust and Lean.

| Producer | Reproduced content |
|---|---|
| Publication A | Five 100-point signed-defect level sets; illustrative zone 0.7/0.4. |
| Publication B | 200 points; C=0.5+0.5 sqrt(alpha), D=0.85 alpha^1.6, S=C(1-D); first grid argmax 51. |
| Publication C | Three complete NGD/PGD/ZDR partitions. |
| Publication D | K=1..10; 0.95^K, 1-0.95^K, imposed 1-0.96^(0.6K). |
| Notebook 00 | Five-trace summary, two compatible paths and headless defect example. |
| Notebook 01 | Ordered duplicate-preserving five traces, five sample identities, pass bars and defect pie. |
| Notebook 02 | Both ten-trace systems, formatted comparison table, 100x100 diagnostic mesh and different partitions at equal pass rates. |
| Notebook 03 | Four segments with actions/proposals, exact compatible-pair check, direct/composed action masses, broken-G3 residual and workflow positions. |
| Notebook 04 | Vacuous/all-rejecting/phone flags, distinct unassessed and terminal singleton inputs, complete six-by-six displayed flag matrix. |
| Notebook 05 | Nonzero opposite cancellation contributions, normalized PoE table, 200-point density curve with grid argmax 111, K=1..14 pass/refusal curves. |
| Notebook 06 | Missing-pair refusal, cancellation, zero/nonzero four-term examples, disjoint PoE refusal and headless G1 probe. |
| Notebook 07 | Per-run Boolean bars/defects, local-dashboard counterexample and guard flags. |

The Rust producer has 185 source comparison pointers; 35,948 numeric values and 107 exact nonnumeric atoms matched the original capture. This run had zero floating bit differences. The declared portable comparison budget is 32 epsilon times max(1, abs(reference)); integer counts and text compare exactly. The JSON numerical export uses shortest roundtrip decimal encoding; freshness is checked against newly serialized canonical bytes rather than a possibly lossy default serde_json float reparse. The archival capture retains IEEE binary64 bits.

## Existing Lean proofs

[Proof reuse](lggr_i_p2_synthetic_figures/proof_reuse.json) lists 15 existing declarations from ten modules. [P2Oracle.lean](../../../lean4/DerivationSources/09_information/lggr_i_p2_synthetic_figures/P2Oracle.lean) prints each full type and axiom set, then executes existing list counters on fourteen fixtures. The Rust test builds the ten modules and compares all count fields. No new theorem or axiom is added. Nine modules matched the original remote snapshot `58aa45962e5264e775331ad79a5df28dd221219a` byte for byte and were rechecked unchanged at `cd70d38d21a186f01206cd780baf7a773c29bcf8`; At capture, ProductOfExperts and the activation helper were separate stack dependencies. Both are now on main through PRs #177 and #187. See [remote correspondence](lggr_i_p2_synthetic_figures/remote_correspondence.json).

Counts, partitions, residual algebra, finite composition premises and normalization are supplied by DER-162, DER-364, C1, D2-D4, E1-E3 and F4. They are not proofs of the plot renderer, floating transcendental evaluation, the imposed voting curve, or a continuous maximum.

## Rendering and preservation

[Reproduction receipt](lggr_i_p2_synthetic_figures/rust_reproduction/receipt.json) binds the Rust source closure to all numerical and visual output hashes. [Publication SVG](lggr_i_p2_synthetic_figures/rust_reproduction/publication.svg) and [notebook index](lggr_i_p2_synthetic_figures/rust_reproduction/index.html) are new deterministic views. The Rust layout, colors and heatmap presentation differ from Matplotlib; the complete original source and nine original SVG renderings remain in the adjacent original_capture directory. This is not a pixel-identical Rust renderer claim.

Both published PNG/PDF aliases already match the pinned LGGR archive and remain unchanged. Replaying the unchanged original producer reproduces the PNG bytes exactly. Its PDF differs in size/content stream; the original and replay PDF are retained separately and no PDF byte equivalence is asserted.

## Checks and limits

Run from the repository root, with the pinned Lean toolchain available:

```text
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_lggr_synthetic_figures -- --nocapture --test-threads=1
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --bin reproduce_lggr_synthetic_figures -- --output NEW_DIRECTORY
```

The exporter refuses an existing output directory. Eight tests cover numerical correspondence, every output's semantic control, seven capture/custody corruptions, finite boundary controls, actual Lean with sixteen altered/missing/duplicate-row controls, all nine data-sensitive renderers, thirty preserved source/capture files, and the committed export plus complete code-cell coverage. [Validation](lggr_i_p2_synthetic_figures/validation.json) and [author review](lggr_i_p2_synthetic_figures/author_review.json) retain commands and failed attempts. Review is by the implementation author; no independent reviewer is asserted.

The first-argmax results are grid results. F3's real-analysis obligation and F4's OWE-205 remain open. Publication panel D's voting curve is an imposed model, not F5's weighted-vote algorithm or an accuracy theorem. Notebook guard results are sample flags; singleton variants here are fixture inputs, not a complete P3 API. Interactive widgets are preserved in the original notebooks; Rust verifies their headless demonstrations. No deployment data, evaluator adequacy certificate, full Volume I migration, or LGGR deletion eligibility follows.

Required Rust workspace build and Fisher compilation passed. DAG, Atlas, spine and catalog checks passed; 246 repository regression tests passed across retained repair attempts. The generic audit keeps DER-9130 NON_PERFECTED because no new general Lean theorem covers this floating computation; the scoped execution results and existing proof reuse are recorded separately.
