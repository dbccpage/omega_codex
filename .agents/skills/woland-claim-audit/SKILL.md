---
name: woland-claim-audit
description: "Audit a typed claim against declared evidence scope with a replayed Woland falsifier before reporting it."
metadata:
  omega-arity: "2"
  omega-contract: "omega_engine_operads/catalog/contracts/v1/woland_claim_audit.json"
  omega-contracts-digest: "sha256:e459b0eaf5ad27db4dda4ece648312c9e20d6e2a38ed98be19f818fc39cf5817"
  omega-generated: "oewas.typed-capability.v1"
  omega-kind: "skill"
  omega-residual: "unknown"
  omega-source-colours: "[\"Audit\", \"Contract\"]"
  omega-target-colour: "Receipt"
---

# woland-claim-audit

Generated from the OEOP typed catalog. Edit the canonical contract and instruction resource.

Review one typed claim subject with the scope falsifier before reporting its audit.
Read claim_scope and evidence_scope from the supplied subject, without inferring
additional evidence from prose or a catalog entry. Report the exact subject ID,
contract binding, fixture evaluation and observed hits in the audit receipt.
A clean scope comparison says only that the declared claim scope is contained in
the declared evidence scope. It does not establish that either declaration is true.
Keep production guard activation at HOLD. Independently signed instruction
consumption remains separate from detector admission and execution permission.

Ordered signature: `(findings: Audit, subject: Contract) -> receipt: Receipt`.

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
