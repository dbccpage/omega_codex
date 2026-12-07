# Declared human-to-cochain projection adapter

AuthorityEffect: None. Epic `EPIC-OE-V1RC-000`, Ticket 0.4.

`ProjectHumanProblem` accepts a bounded prompt and an explicitly authored finite
encoding. It does not infer simplices, physical states, rates or mathematical
meaning from prose. Each edge has a UTF-8 source span, a stated interpretation,
an exact rational rate `L_e`, an exact tangent projector `P_e` and an exact
observer covector `O_e`. Interpretation is caller-supplied provenance rather than
a semantic completeness certificate.

The domain types are `HumanProblemCarrier`, `SourceSpan`, `ProjectionRetraction`,
`NormalResidual` and `AdapterLossLedger` in `domain/projection.py`. Python validates
types, bounds and structural membership. `NativeProjectionAdapter` uses the
existing Symbol Game action interface and OEOS process seam. The use case imports
only domain contracts and receives its native port through construction.

The native `projection_evaluate` action checks exact idempotence `P_e²=P_e`,
computes the retained rate `P_e L_e`, the scalar cochain `h_e=O_e(P_e L_e)` and the
separate normal residual `n_e=(I-P_e)L_e`. `omega_linear_algebra` owns matrix
operations; `omega_functional::normal_projection` owns normal measurement.
`omega_homology::simplicial` builds the declared complex's coboundaries. It must
not add undeclared face edges. The existing native functional action then
verifies `d1 d0=0`, solves the exact rational quotient potential with its primal
and dual certificate and computes `Gamma2=||d1 h||1` under the declared
**no second-stage repairs** regime. The exact coordinate normal norm is not a
quantum trace norm or a universal measure of lost natural language meaning.

The outer receipt binds all source spans, prompt digest, prompt byte bound,
carrier cells, projectors, rates, observers, tolerance and disclosures. The
adapter invokes `projection_verify` to reproduce every returned measurement
and retains both complete native runtime outcomes in the final receipt.
The seam independently checks the request commitment for both actions.
The use case independently recomputes that commitment through a pure domain
data encoder; a misbound port answer becomes `NOT_MEASURED` while retaining
the original loss ledger.

`ProjectionCochainScoringAdapter(carrier, retraction, receipt, host=None)`
connects this evidence to the existing Woland bout. Every scoring call requires
the original complete native receipt and invokes native `projection_verify`
again, reconciling the measured fields, cochain and normal vectors/norms.
Caller-authored zero fields, missing native outcomes, unavailable replay,
changed carrier/cochain and relabeled tolerance refusals never become scoring
evidence. Fixture bouts remain nonauthoritative and require their independent
candidate checker regardless of exact zero carrier measurements.

```python
from fractions import Fraction as Q
from omega_engine_woland.domain.network import Network
from omega_engine_woland.domain.projection import (
    HumanProblemCarrier, ProjectionRetraction, SourceSpan,
)
from omega_engine_woland.infrastructure.projection_adapter import NativeProjectionAdapter
from omega_engine_woland.use_cases.project_human_problem import ProjectHumanProblem

carrier = HumanProblemCarrier(
    prompt="ab bc ac; human context",
    network=Network(
        ("a", "b", "c"),
        (("a", "b"), ("a", "c"), ("b", "c")),
        (("a", "b", "c"),),
    ),
    source_spans=(
        SourceSpan(0, 0, 2, "declared rate for a-b"),
        SourceSpan(2, 3, 5, "declared rate for b-c"),
        SourceSpan(1, 6, 8, "declared rate for a-c"),
    ),
)
p = ((Q(1), Q(0)), (Q(0), Q(0)))
retraction = ProjectionRetraction(
    "authored-rate-space-v1", (p, p, p),
    ((Q(1), Q(1, 2)), (Q(0), Q(1, 2)), (Q(1), Q(1, 2))),
    ((Q(1), Q(0)),) * 3, Q(1, 2),
)
receipt = ProjectHumanProblem(NativeProjectionAdapter()).execute(carrier, retraction).unwrap()
```

This declared triangle has retained cochain `(1,0,1)`, `Phi1=2`, `Gamma2=2`,
and normal residual `(0,1/2)` on each edge. Source gaps and trailing context
remain explicit `DROPPED_CONTEXT` ledger entries. Every run also logs the
unverified semantic interpretation boundary, the native normal residuals,
and every supplied precision boundary or continuum approximation.

If any edge's normal norm exceeds `epsilon_proj`, the result is `REFUSED` with
`PROJECTION_TOLERANCE_EXCEEDED`. Exact numbers and the complete loss ledger
survive the refusal. The use case performs no automatic carrier expansion or
degree lift. Prime 002 licensed lifting and old-skeleton preservation remain
separate requirements. A missing host, malformed native response or rejected
projector yields `NOT_MEASURED`, absent `Phi1/Gamma2` values and a preserved
ledger explaining the measurement failure.

`AdapterLossLedger.from_dict` checks the full canonical digest and entry count.
A changed or truncated ledger fails with `LossLedgerTampered`. Its externally
pinned digest is required to detect an attacker who rewrites a ledger and its
claimed digest together. No ledger or receipt grants authority.

Verification is limited to the focused Python file
`tests/test_human_projection_adapter.py`, native helper tests filtered by
`normal_projection`, and host tests filtered by `projection::tests`.
The live Python checks must use a freshly built host containing both actions;
skipped native tests do not establish Ticket 0.4 completion.
