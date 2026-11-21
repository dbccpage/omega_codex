# F2 interval registration: DER-9127

This slice registers the 24 theorems reviewed in PR #180 at
`6d1de92574172640a90e36ab6ce07c648721ec00`, merged as
`fbf2d2c622232ad3ddf7c16ce78c93e82e9baf0a`. The original
[proof, assumptions and controls](../f2_interval_domain/README.md) remain
byte-for-byte unchanged. Its historical manifest correctly records that the
original slice did not register a DER node. The separate
[registration record](evidence/registration.json) describes the current registration.
No legacy source is imported in this slice.

The initial integrated replay is preserved in [validation.json](evidence/validation.json)
at branch commit `7ada79dd067fb8f10bd0e0ea472cf24ee9446535`. The subsequent
integration with main `cd70d38d21a186f01206cd780baf7a773c29bcf8` preserves
DER-383's crash-window result and has its own
[validation record](evidence/integration_cd70.json). The combined registry has 592 nodes,
375 modules and 10,087 theorems; the F2 source and its 24 declarations are unchanged.

The [PR #184 review](review.md) records the Atlas and pending-catalog repairs,
fresh checks and the interrupted first graph attempt. Earlier execution records
remain historical; [review.json](evidence/review.json) binds the repaired inputs.

## Assumptions and result

The supplied scalar host is a decidably linearly ordered field with the existing
Lean core interfaces, not a constructed real carrier. At `0 < a < 1`, the
punctured derivative of a curve on the interval subtype is equivalent to the
two-sided derivative of every total extension agreeing on that interval.
For domain derivatives `c` and `d` of `C` and `D`, the score `C*(1-D)` has
derivative `c*(1-D(a))-C(a)*d`; a relative local maximum at that interior point
implies `c*(1-D(a)) = C(a)*d`.

DER-9127 depends on DER-9126's calculus result and DER-9124's rational host for
the examples, with the supplied-host admission OWE-01. The definition of a
domain derivative does not supply differentiability. Endpoint, cusp and
stationary-minimum counterexamples keep the hypothesis boundaries explicit.
The [type census](evidence/theorem_types.txt) records all 24 complete elaborated types.
The [receipt](evidence/lean.json) binds source bytes and the seven-source repository
import closure. Seven theorems use `propext`, one uses no axioms, and sixteen
use `propext` and `Quot.sound`. No choice axiom is introduced.

## Checks

This module stays outside the default Lake roots. The DAG validator recognizes
its exact module path and reconstructs its import closure. The following command
is required; a default Cargo run would ignore the Lean replay tests:

```powershell
$env:OMEGA_TEST_LEAN_MUTATIONS='1'
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_f2_registration --test test_f2_interval_domain --test test_f2_calculus -- --include-ignored --test-threads=1
```

The registration target checks the graph binding and source custody, then
elaborates the actual proof with `#check` and `#print axioms` for every theorem.
It compares fresh output to the registered receipt and type census. The
unchanged interval suite checks eight rejected mutants, 40 exact Rust/Lean rows
and 19 rejected corruptions. The existing F2 suite and both registered receipts
remain required. Run the CONTRIBUTING Rust workspace and Lean builds, DAG and
Atlas checks, and graph/census regressions. Normal checks never rewrite receipts.
Use the existing offline cache and writable `TEMP`/`TMP` on restricted Windows
hosts. No shared product-gate catalog change is needed.

The generated correspondence audit marks DER-9127 `NON_PERFECTED`: both
registered Rust suites lack a standard schema-2 gated-execution receipt. The
shared recorder invokes Cargo without `--include-ignored`, so its current command
cannot certify these suites' Lean tests. This is separate from the successful
explicit replay recorded in [validation.json](evidence/validation.json). The source-bound
Lean receipt is registered and validated; no standard execution receipt is
fabricated, and no shared recorder or historical receipt is changed here.

## Remaining gaps

This is registration of an existing conditional mathematical result, not new
calculus. `complete_f2_import` and `lggr_deletion_eligible` remain false.
Real-carrier identification and native derivative/norm/topology compatibility
remain open. Default-library promotion is not part of this registration.
Integration with the standard gated-execution recorder also remains open.
Independent adversarial review remains pending in the gap catalog. Pending
entries report current dependency counts directly from the DAG and label the
assessment as pending; historical authored review inputs remain unchanged.
The registration target independently checks this node's dependency edges.
Optimum existence, sufficiency, uniqueness, F3/single crossing and empirical
identification of C and D remain separate. Compiler and hardware work stay
stopped. Review this slice before implementing anything further.
