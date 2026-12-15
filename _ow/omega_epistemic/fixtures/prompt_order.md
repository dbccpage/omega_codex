# Fixture: prompt-order experiments (the quantum mechanics of prompts)

**Domain:** order sensitivity of questioning operations.
**Engine entry:** `omega_epistemic --problem prompt-order` → `engine::run_prompt_order`.
**Provider:** offline replay (order-sensitive script; no model calls).

## Scripted answer joints (question pair A = "ask-commit", B = "ask-alternative")

Answers over (a_A, a_B) for the two orders:

| order | (y,y) | (y,n) | (n,y) | (n,n) |
|---|---|---|---|---|
| (A then B) | 1/2 | 1/4 | 1/4 | 0 |
| (B then A) | 1/4 | 1/4 | 1/2 | 0 |

l^1 distance = 1/2, exceeding the 0.01 noise floor: the order-insensitive
(set-only) classical model is REFUTED for this script. An order-blind script
(P1 = P2) is explained by it. Refuting the set-only model does NOT establish
contextuality of any LLM; order-dependent classical causal models remain
unfalsified (recorded as an obligation).

## Channel-level question operations

| construction | admission | order divergence Delta_AB |
|---|---|---|
| qubit Z-basis vs X-basis (MUB) dephasing | exact (dyadic) | exactly 0 for every state (negative result) |
| dim-3 partial overlap (3-5-4 rotation) | numerical | 0.134 on |e1><e1| |
| same under depolarizing noise p = 0.3 | numerical | 0.066 (survives) |
| amplitude damping vs X-dephasing | numerical | 0.375 / 0.375 |

## Holonomy loops

- 3 x 90-degree dyadic rotations: Rotational class, residual exactly 1.
- Global phase diag(i,i): GlobalPhaseInvisible, residual exactly 0.
- Dephase-and-return: IrreversibleLoss (spectrum (1,0) -> (1/2,1/2)).
- Retrace with X as the identification: residual 1, attributed to the
  fibre identification, not transport.
