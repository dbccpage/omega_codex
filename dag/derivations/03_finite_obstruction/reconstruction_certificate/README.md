# DER-9163 · Finite reconstruction certificate soundness

[Atlas](../../../../atlas/documentation/claims_and_dag/atlas_claim_ledger.md#der-9163) → [DAG DER-9163](../../../derivation_dag.json) → this derivation → [Lean](../../../../fm/lean/Math/WitnessedDifference/ReconstructionCertificate.lean) / [Rust kernel](../../../../code/rust/reconstruction_certificate.rs) and [Rust checks](../../../../code/rust/tests/port/reconstruction_certificate.rs).

Cargo discovers the [test entry point](../../../../code/rust/tests/reconstruction_certificate.rs), which loads the linked port test file. No workspace-manifest change is needed.

## Sources and boundary

The user supplied two exact-rational checkers and a written finite reconstruction proposal. Their original bytes are retained under [sources](sources/manifest.json). They are source evidence, not Lean proofs. The original checker accepts a nonsymmetric receipt table when called independently of its producer. This slice repairs that boundary and reconstructs certificate soundness in the existing Lean 4.33 core rational field from [TFQ-0617](../../06_wdp/tfq_0617_wdp_qs03_finite_hermitianization_sesquilinear_pairing.md). [DER-9162](../transport_identifiability/README.md) is related context about supplied transport and calibration; its transport theorem is not imported here.

Supplied inputs are a finite rational receipt table G of size (m+1) by (m+1), a dimension r, coefficients p of length r, and the interpretation of a comparison as a bilinear pairing. The finite checker constructs a candidate companion transport. It accepts positive and indefinite forms and makes no positivity claim. Neither rational carriers, the operational meaning of comparisons, nor future use of the modeled transport is derived. OWE-05 remains OPEN_PROOF_OBLIGATION and IMG-03 remains PLANNED_STAGE. AuthorityEffect: None.

## Certificate and acceptance

Require 1 ≤ r ≤ m. Let H be the leading r by r block of G. Let T have columns e1,...,e(r-1),p, and set vi = T^i e0. The accepted finite checks are:

1. G is symmetric, including every off-diagonal pair.
2. A candidate K satisfies KH = I, entry by entry.
3. TᵀHT = H, entry by entry.
4. v0,...,v(r-1) are the coordinate basis.
5. viᵀH vj = Gij for every supplied receipt.

Lean takes K as an auxiliary witness and verifies it. Rust accepts only (r,p), computes a candidate K using rational elimination, and verifies KH = I independently. Soundness does not rely on elimination producing the right inverse. A defective producer may fail to find a witness; it cannot bypass these checks. A separate completeness proof for the producer is outside this slice.

The Rust boundary first rejects empty/singleton and nonsquare tables, invalid dimensions, wrong coefficient lengths, and noncanonical or zero-denominator BigRational raw values. All accepted arithmetic uses arbitrary-precision integers. Lean uses total Nat-indexed arrays restricted to explicit finite bounds; Rust's shape and canonical-scalar checks supply that representation boundary. The Rust implementation is separately checked against the Lean specification; no verified extraction or compiler-equivalence theorem is claimed.

## Soundness argument

The form is B(x,y) = Σi xi Σj Hij yj. Finite sum identities establish bilinearity. Symmetry follows from H's entry symmetry. If B(x,y)=0 for every y, symmetry and tests against coordinate basis vectors give Hx=0. Multiplication by the checked K gives x=0, so the form is nondegenerate. Expanding TᵀHT=H establishes B(Tx,Ty)=B(x,y). Matrix multiplication gives linearity of T. The explicit basis check supplies spanning coordinates for every vector. All supplied receipts are reproduced by construction. Applying the isometry identity to consecutive orbit vectors yields G(i+1,j+1)=G(i,j) inside the supplied window.

The Lean result `certificate_sound` quantifies over every m,r,G,K,p accepted by the executable Boolean checker. It returns a `Realization` with symmetric/nondegenerate form, additive and homogeneous transport, isometry, all receipt equalities and explicit spanning coefficients. `accepted_shift_invariant` derives the shift law. This is not a rank-algorithm theorem, minimal-dimension theorem, uniqueness theorem, rational-whitening theorem or general reconstruction-completeness theorem. Positivity and the broader flat-extension result in the source proposal remain separate obligations.

## Exact correspondence

All names below are in `WitnessedDifference.ReconstructionCertificate`. The [Lean receipt](evidence/lean.json) enumerates every named theorem, including finite sum and matrix helpers, with its actual axiom dependencies.

| Result | Lean theorem | Rust evidence |
|---|---|---|
| Executable acceptance and realization | `check_iff`, `certificate_sound` | `check`; all seven supplied fixtures |
| Bilinear rational form | `form_add_left`, `form_smul_left`, `form_add_right`, `form_smul_right` | direct scalar-equation baseline |
| Metric symmetry and nondegeneracy | `form_symm`, `form_nondegenerate` | symmetry guard, KH entry check, independent determinant checks |
| Linear isometry and shift invariance | `mv_add`, `mv_smul`, `form_isometry`, `accepted_shift_invariant` | all 3,125 bounded direct-equation comparisons |
| Nonsymmetric input rejection for every witness | `nonsymmetric_rejected`, `nonsymmetric_negative_control` | `nonsymmetric_negative_control_is_rejected_independently`; kernel test showing the bad table passes every arithmetic check |
| Nonvacuous positive/indefinite cases | `positive_example_accepted`, `indefinite_example_accepted`, `example_next_values` | source fixtures A and I3, alongside five other fixtures |
| Dynamic input boundary | Typed rational scalars and finite bounds in the specification | malformed shapes/dimensions/lengths, raw-rational rejection and 300-bit arithmetic test |

The bounded baseline covers every integer a,b,d,u,v in [-2,2], with G the symmetric Toeplitz table of lags (a,b,d) and p=(u,v). Its independent scalar criterion is a²-b² ≠ 0, bu+av=b, au²+2buv+av²=a, and au+bv=d. All 3,125 comparisons agree; 24 certificates are accepted. The baseline uses no inverse construction, matrix multiplication or orbit helper from the checker. Its next scalar is bu+dv. Twenty-two receipt-cell/coefficient mutations of A are rejected.

The fixture labels have concrete mathematical meanings: A has H=[[2,1],[1,2]], whose quadratic form is (x+y)²+x²+y²; I3 has H=[[0,1],[1,0]], whose quadratic form 2xy takes both signs. The named Lean fixture theorems check acceptance and the next scalar, not a general positivity classifier.

## Negative control and continuation boundary

The previously accepted nonsymmetric table is [[1,1,-1],[-1,1,1],[-1,-1,1]], with r=2 and p=(-1,0). Its leading form is nonsymmetric, but its inverse, transport-preservation equation and orbit reproduction all pass. The new symmetry guard rejects it independently of the producer. Lean rejects this table for every inverse witness and coefficient vector.

For source A the modeled next comparison is -2. A fixed nonlinear three-cycle of its first three equally sized vectors gives +2 while retaining all old receipts. The two new shift equations at (1,3) and (2,3) both fail; the source's assertion that only (2,3) fails is corrected here. The attached claim that dropping rank stabilization preserves existence requires its positivity qualification: indefinite data can have a zero middle state and nonzero following state in the minimal realization, preventing a linear shift. These observations do not alter the scope of the certificate theorem.

## Replay

From the repository root, set OMEGA_CODEX_ROOT to this checkout for repository-aware tools:

```text
lake build
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.ReconstructionCertificate --verify-receipt
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p omega_codex_kernels --test reconstruction_certificate -- --nocapture
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p omega_codex_kernels --lib reconstruction_certificate -- --nocapture
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g03 --bin validate_derivation_dag
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g05 --bin audit_wdp_derivation_papers
```

[Validation](evidence/validation.json) binds the actual source files and execution logs. [The audit entry](../der_9163_reconstruction_certificate.md) registers this package with the full derivation-paper audit. Historical receipts and source bytes are retained; active operational build-input bindings are refreshed only where the added build targets require it, followed by their execution gates.

The previous active Rust kernel receipt and two operational Unpointed receipts are preserved byte for byte under `sources/active_receipts_before/`, bound to the base Git commit in the source manifest. The active kernel receipt is replaced only after its original four-tier tests pass in both debug and release. The two operational receipts change only their Lake input digests and are then checked by the required S3/S4 runs. These refreshed active bindings are distinct from the retained historical evidence. An initial explicit Cargo target registration was replaced by automatic test discovery after the S4 gate exposed a coupling to the pinned firmware manifest; that failed gate output is retained.
