# Canonical JSON Schema for Walk Artifacts (Option A)

**AuthorityEffect:** None.

All walk artifact JSONs in `experiments/multidim_obstruction_methods/` (`antibodies/`, `operads/`, `rules/`, `patterns/{anti,helpful}/`, `skills/`, `antiskills/`) share the flat `reggewalk` 9-key provenance record, extended with `kind` and `dual` for the new categories:

```json
{
  "prompt_sha256": "<64-char lowercase hex SHA-256 of prompt body>",
  "prompt_file": "<source prompt YAML filename>",
  "fk_basis": "<how this entry relates to the prompt/response>",
  "step": "<round/walk identifier>",
  "source": "<relative repo path to source artifact>",
  "name": "<stable identifier>",
  "kind": "rule | antirule | pattern_anti | pattern_helpful | skill | antiskill",
  "dual": "<filename of paired opposite/counterpart entry>",
  "scope": "<bounded applicability and preconditions>",
  "evidence": "<witnesses, exact checks, or recorded counterexamples>",
  "open_obligations": "<what remains unverified or required for admission>"
}
```

## Antirule Definition (Option A)

- **`rule`:** A positive constraint specifying what precondition or separation must hold before an inference is valid (e.g., `RULE-POINTED-CONE-BEFORE-RIGIDITY`).
- **`antirule`:** The forbidden-inference / negative-constraint dual of a `rule` (`AuthorityEffect: None`). It detects when a prohibited inference or boundary violation occurs and returns a typed `Witness`. Operationally, `rule` pairs with its `antirule`, and each `antirule` pairs with one or more `antibody` entries that carry concrete counterexamples.

## Admission Fence

Entries in `antiskills/` here are inert walk records. Admission into `omega_engine/moscow/eis/antiskills/admitted/` requires conversion to the strict `omega.antiskill.candidate.v1` schema (`omega_engine/moscow/eis/antiskills/schema.json`), distinct episodes, negative controls, a replayed `COMPUTED_PASS` receipt, and explicit human review.
