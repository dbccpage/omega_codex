---
name: woland-scope-falsifier
description: "Detect claim scope exceeding declared evidence scope at PRE_SEAL with a finite executable predicate and benign controls."
metadata:
  omega-arity: "1"
  omega-contract: "omega_engine_operads/catalog/contracts/v1/woland_scope_falsifier.json"
  omega-contracts-digest: "sha256:14a594f4cd26b999efdef814e2b217f110d373612f5efb40a3d3bd8bf1534ecd"
  omega-generated: "oewas.typed-capability.v1"
  omega-kind: "anti_skill"
  omega-residual: "unknown"
  omega-source-colours: "[\"Contract\"]"
  omega-target-colour: "Audit"
---

# woland-scope-falsifier

Generated from the OEOP typed catalog. Edit the canonical contract and instruction resource.

At PRE_SEAL, compare the typed claim_scope with evidence_scope using the registered
NOT_SUBSET_FIELDS predicate. Emit CLAIM_SCOPE_EXCEEDS_EVIDENCE when a claimed scope
element is absent from the declared evidence. Preserve the subject and emit a finding;
do not repair declarations, infer evidence, grant authority or activate a guard.
Replay positive cases and benign negative controls in both fixture contexts before
using the finite result. Missing or stale implementation and fixture bindings refuse.

Ordered signature: `(subject: Contract) -> findings: Audit`.

## Evidence and execution boundary

Contracts: `sha256:14a594f4cd26b999efdef814e2b217f110d373612f5efb40a3d3bd8bf1534ecd`

Spec: `sha256:d4fcfbe9150cf7c7d7283f0ccd347bde85846624abd2111357df4305e56a1a64`

Fixtures: `sha256:e8e0394005f3ba7f15adacd0e7c5722c54d0a5e45f052d92cb390bb9a526b938`

Evaluation: `sha256:4a4c03751dae78057582000b31f401856e6f68bf10c1406b77559475aa1734c1`

Implementation: `sha256:7170d64e4675814d7a50bcf118da1368e2ed342c689a67bb16a504c18ac104d4`

Source admission: `Unadmitted`. AuthorityEffect: None.
The finite detector reports findings. It does not activate a production guard.

From the repository root, run the offline audit with:

```text
python -m omega_engine_operads.infrastructure.typed_contract_compiler --repo-root . --audit-subject <subject.json>
```
