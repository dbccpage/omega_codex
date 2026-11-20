---
name: woland-scope-falsifier
description: "Detect claim scope exceeding declared evidence scope at PRE_SEAL with a finite executable predicate and benign controls."
metadata:
  omega-arity: "1"
  omega-contract: "omega_engine_operads/catalog/contracts/v1/woland_scope_falsifier.json"
  omega-contracts-digest: "sha256:e459b0eaf5ad27db4dda4ece648312c9e20d6e2a38ed98be19f818fc39cf5817"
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

Contracts: `sha256:e459b0eaf5ad27db4dda4ece648312c9e20d6e2a38ed98be19f818fc39cf5817`

Spec: `sha256:71bf4c0bdb878db281bc6037f9e6ee2e378315b909ce6b00beabfd55c1d50cb1`

Fixtures: `sha256:e8e0394005f3ba7f15adacd0e7c5722c54d0a5e45f052d92cb390bb9a526b938`

Evaluation: `sha256:c43fadd50534b602979b79d6ca542856431a20025ad1ca982c17b8adebf8a9f6`

Implementation: `sha256:1bd8767b4353c2468afb87929d1129e87f319eda1617733ad93710900a920896`

Source admission: `Unadmitted`. AuthorityEffect: None.
The finite detector reports findings. It does not activate a production guard.

From the repository root, run the offline audit with:

```text
python -m omega_engine_operads.infrastructure.typed_contract_compiler --repo-root . --audit-subject <subject.json>
```
