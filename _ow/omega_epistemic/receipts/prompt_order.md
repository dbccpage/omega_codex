# Prompt order: order diagnostics with classical models tested first

**Domain:** quantum mechanics of prompts
**Provider:** offline replay (order-sensitive script) (0 calls)

## Phases

- Order-sensitive replay: joints for orders (A,B) and (B,A) differ by l1 = 0.500 > 0.01 floor: an order-dependent structure is present at the model level
- Discipline: this does NOT establish contextuality of any LLM; an order-dependent classical causal model (question updates a hidden state) remains an explicit obligation. No such claim is made.
- Channel-level order divergence Delta_AB = 0.1344 (dim 3, partial overlap); under depolarizing noise p=0.3: 0.0659; the signature survives unstructured noise, separating it from stochastic variation
- Negative result (recovered): two mutually-unbiased qubit questions have Delta_AB = 0.000000 for every state (both compositions equal depolarization); visible prompt-order structure requires dim >= 3 partial overlap or non-unital operations
- Holonomy: 3-rotation reformulation loop: residual 1.000 (unitary rotation: spectrum preserved, state changed; recoverable); forgetting loop classified as irreversible spectrum change; identification twists attributed to the fibre identification, not transport

## Exact verdicts

- [VERIFIED] discrete exhaustive check passed over 4 cases

## Unresolved obligations

- order-dependent classical causal models (question updates hidden state) remain unfalsified; no contextuality claim
- live-provider adapter for real LLM order experiments is an explicit obligation (offline replay only here)

## Retained alternatives

- none

## Receipts digest

`241e58eef4917611`
