# M4 terminology sweep (PR #1975 OMC)

**AuthorityEffect:** None  
**Date:** 2026-08-07  
**Response to:** issuecomment-5219503900 (OldManChatGptRedTeam)

## Ruling (Path B)

Until Path A enclosures exist, **no** Simpson/M4 ladder result may claim unconditional finite PSD certification.

### Forbidden (retired)

- `certified_positive` (boolean)
- `SIMPSON_REPLAY_WITH_SAMPLED_M4_*` verdict strings
- `ORIGIN_*_CERT_OK` implying rigorous M4

### Required labels

- `numerical_positivity_conditional_on_declared_m4`
- `SIMPSON_REPLAY_WITH_SAMPLED_M4` / `*_G32` / `*_G64`
- `ORIGIN_*_REPLAY_OK_CONDITIONAL_M4`
- `NUMERICAL_POSITIVITY_CONDITIONAL_ON_DECLARED_BUDGET` (entrywise / hybrid)

### Surviving content (honest schema — not a bound on \(G_{\mathrm{exact}}\))

```text
IF M4_declared >= true sup |f^(4)| on [0,T0]
AND poles/F/arch/assembly/eigensign each have validated stage bounds,
THEN a total perturbation inequality for lambda_min(G_true) may be written.

Until those stage bounds exist: Path B is only
  numerical_positivity_conditional_on_declared_m4
  (M4 alone closes the quadrature premise — not G_exact).
```

**Retired (OMC PR #1980):** standalone
`IF M4 THEN lambda_min(G_exact) >= margin` without stage arithmetic.

## Scope of sweep

Cycles 7–8, 10–11, 19–26, 30–33; matching experiment JSON/Python; proof notes for Simpson/origin/a priori G5–G64 ladders; claim ledger; theorem graph; bridge obligations.

## Kill test

`tests/test_m4_sampled_is_not_supremum.py` must remain red against any reintroduction of “sampled max ⇒ supremum certificate.”
