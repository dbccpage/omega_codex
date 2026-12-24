# LGGR I F3: conditional single-crossing reversal

## Result
DER-9127 proves strict increase before the crossing, strict decrease after it, a strict global maximum and a unique maximizer on a declared closed interval. It uses a supplied decidably linearly ordered field, derivatives throughout the open interval, strict signs on both sides, and an explicit **MeanValueOn** property. The crossing is supplied; it is not derived from primitive curves.

This closes the conditional implication with its analytic premise exposed. It does **not** complete the published real-valued F3 import. OWE-204 records the missing real-host/mean-value derivation. Complete import and LGGR deletion eligibility remain false.

## Published source and exact reuse
Source: LGGR revision `5a132051a6ca5f44eed0d3e72c964d524b04208f`, Volume I section 7.1 and claim F3. The archive is unchanged. The full integer SingleCrossing block, its two sign projections and the always-positive counterexample proof are copied without text changes after newline normalization, inside SourceInteger. These are axiom-free assumption projections, not differentiation proofs.

The new proof imports the unchanged ActivationScore module. It reuses LocalCalculus.deriv_unique to identify each mean-value witness with the supplied derivative, activation_derivative to obtain the score derivative, and interior_max_deriv_zero to derive stationarity at an interior crossing. Twenty theorem declarations are checked: three axiom-free, one with propext, sixteen with propext and Quot.sound. No new axiom, sorryAx or Classical.choice is admitted. [Lean source](../../../fm/lean/Math/WitnessedDifference/SingleCrossing.lean).

## Exact statement and premise
For lo <= star <= hi, MeanValueOn f lo hi says that **each** x<y in [lo,hi] has c in (x,y) and v such that HasDerivAt f c v and f(y)-f(x)=v*(y-x). DerivativeOn supplies the same punctured, two-sided epsilon-delta derivative as DER-9125 at each interior point. CrossesOn requires d(x)>0 for lo<x<star and d(x)<0 for star<x<hi. The theorem proves f(x)<f(y) for lo<=x<y<=star and f(y)<f(x) for star<=x<y<=hi, hence f(x)<f(star) for every other interval point. An interior crossing on [0,1] has d(star)=0 by the reused Fermat theorem.

MeanValueOn is not claimed to follow from differentiability over an arbitrary ordered field. For the usual real interpretation, a compatible host must prove the mean-value theorem from continuity on each closed subinterval and differentiability inside it. Open-interval differentiability alone does not settle endpoint behavior. Completeness, a constructed real carrier, native derivative equivalence and that mean-value existence proof are not supplied here.

## Constructed instance and necessary-premise control
The existing rational quadratic peak x*(1-x) supplies a nonvacuous instance: for every x<y, c=x+(y-x)/2 lies strictly between them, its actual derivative is 1-2c, and the secant equals that derivative times y-x. No witness selection axiom is needed. The strict crossing is at 1/2, with unique maximum 1/4.

The endpointSpike curve agrees with the peak below 1 but is 1 at the endpoint. Lean proves that every interior derivative still equals 1-2x, yet its endpoint beats the crossing. Consequently it cannot satisfy MeanValueOn. This guards against dropping the analytic/endpoint premise. A separate local-agreement lemma uses an explicit positive radius to transfer the derivative.

## Independent checks
[The Rust test](../../../code/rust/checks/checks_g09/tests/test_single_crossing.rs) independently computes reduced rational values using checked i128 arithmetic. Actual executable Lean checks 606 canonical, ordered records: 33 points i/32, all 528 pairs i<j and 45 integer sign probes. It rejects 33 corrupted tables, including every field family, missing/duplicate/swapped rows, noncanonical fractions, zero denominator and missing/extra newline. All comparison and proof tests run unconditionally; they are not skipped without an environment flag. Sixteen false definition/statement variants must fail after the original compiles; timeouts are inconclusive failures, never successful rejections.

Controls distinguish identity/no crossing/boundary maximum, constant/zero derivative, opposite crossing at a bowl, three sign changes, and the endpoint spike. The cubic sign-control is an explicitly declared slope example, not a claim about the source capability model.

The original Python curve uses fractional powers and clipping; its optimizer uses a 1001-point grid and first-maximum tie behavior. The [source-bound Rust supplement](f3_activation_numerics.md) now supplies that port with explicit floating-point and API limits. The rational witness is not substituted for the published five-point curve fixture or grid-search behavior.

## Reproduction and custody
Use the pinned local Lean toolchain and warm offline Cargo cache:
```text
lake build
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.SingleCrossing --verify-receipt
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_single_crossing -- --test-threads=1
```

[Source custody](der_9127/evidence/source_custody.json), [theorem receipt](der_9127/evidence/lean.json), [comparison](der_9127/evidence/comparison.tsv), [execution record](der_9127/evidence/validation.json). Normal replay does not overwrite the fixture or historical receipts. Review is by the implementation author; no independent review is asserted.

The execution registry conservatively treats use of the shared Lean mutation harness as gated. A separate schema /2 receipt records all four passing tests at their committed inputs, even though this suite itself never skips without an environment flag.

Final validation: all four scoped tests, all 435 Lake jobs, required Rust/Fisher/S1/S2/S3/S4 gates, Atlas/DAG/spine checks and all 246 graph regressions passed. Full Rust workspace tests and physical/firmware execution are not asserted. The separate F3 execution receipt is [bound to the committed inputs](../integration/verification/evidence/gated_execution_receipts/test_single_crossing.json).
