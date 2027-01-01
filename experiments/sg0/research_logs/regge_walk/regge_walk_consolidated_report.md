# Regge Walk: consolidated report (AuthorityEffect: None)

Model `deepseek/deepseek-v4.1-flash-1214` via OpenRouter, reasoning effort high, one call per round, no retries, no adjudicating model, no Lean, no Rust, no engine change. Runner: `run_walk.py`. Per round, under `rounds/RW-NNN/`: `prompt.txt`, `response.md`, `raw.json` (usage), `record.json` (parsed RECORD: lifts, terms, claims, countermodels, operads, antibodies, next prompt), `usage.json`. Aggregate: `summary.json`, `walk.log`.

## Outcome

**7 of 30 calls were made; the walk stopped at RW-007.** Total cost USD 0.0484 (cap 0.20). RW-007 ended with `finish_reason=length`: 28,795 of the 32,000 completion tokens went to hidden reasoning and the reply was cut off before its RECORD block, so there was no next prompt. Retries were not permitted, so the stop rule "inability to continue coherently" applied. The 10.6k characters of RW-007 visible text are preserved but are not in the ledger.

| Round | Finish | Cost (USD) | Latency (s) | Reasoning tokens | move_class | Selected lift |
| --- | --- | --- | --- | --- | --- | --- |
| RW-001 | stop | 0.0041 | 40.8 | 9,264 | ambiguous | Z-graded comparison cover (voltage lift) |
| RW-002 | stop | 0.0070 | 68.2 | 14,100 | ambiguous | FormalFace-MinimalTransport |
| RW-003 | stop | 0.0079 | 99.6 | 18,954 | ambiguous | PrimitiveDeckNormalization |
| RW-004 | stop | 0.0089 | 99.8 | 18,037 | neither | none |
| RW-005 | stop | 0.0053 | 56.5 | 12,154 | neither | none |
| RW-006 | stop | 0.0078 | 94.0 | 19,110 | neither | none |
| RW-007 | length | 0.0075 | 139.0 | 28,795 | (unparsed) | (unparsed) |

## What the walk reported (model claims; not host-verified)

- **Obstruction:** records AB=BC=CA=1 give cycle sum 3; no rational potential exists (0=3 certificate). Invariant under adding coboundaries; sign flips under reversal (RW-001).
- **Completions that keep the records but differ in interpretation:** an infinite Z-cover with lifted potential and monodromy, an R/3Z quotient, and a formal face with defect 3 and no metric. The model concluded that a nonzero cycle sum alone does not give geometric curvature (RW-001, RW-002).
- **Mod-3 reduction** makes the records exact and erases information; normalized deck monodromy gives a distinct nontrivial Z/3 character (RW-002).
- **RW-003 to RW-006** stayed in integral cellular homology of small 2-complexes with integer face defects: raw versus primitive (gcd-normalized) defects, Smith normal forms, torsion in H1, H2 from redundant faces, and the fact that raw mod-2 exactness can hide a nontrivial primitive class. Reversing a single edge occurrence in a face breaks ∂₁∂₂=0, while reversing a whole cycle does not. Splitting an edge into integer parts that keep its sum changes only intermediate potentials.

## R1/R2 classification test

The test did not show R1 ∪ R2 to be exhaustive, and it did not show the classes collapse.

- Rounds 1 to 3 were `ambiguous`. A cover both builds structure (R2) and removes the obstruction to a potential by changing the domain (R1-like).
- Rounds 4 to 6 were `neither`. The model said certification, refusal of information-losing quotients and negative-control probes change no object and remove no object-level obstruction. This is a candidate third rule (certify/refuse), and the model left open whether it is just discharging obligations (RW-006 C9).
- Caveat: the model graded its own moves under a "strict" obstruction definition it chose. The `neither` verdicts depend on that definition, and nothing in this walk tested it independently.

## Lifts and the long-horizon targets

- **Discrete geometry:** reached only as formal chain/cochain bookkeeping. Faces were declared, not derived.
- **Curvature, connections, gauge structure:** not reached. No metric, angle or transport law was introduced, and the model refused to call face defects geometric curvature.
- **U(1), SU(2), SU(3):** not derived. RW-002 mentions characters of the loop group into complex phases (U(1)-shaped). That was a remark about Z-characters, not an emergence result, and it was not followed up. Nothing touched SU(2) or SU(3).
- The walk spent rounds 3 to 7 refining integer homology of toy complexes. This suggests the model did not find a non-cochain next step and kept re-auditing the same layer.

## Operads mined (scope-limited; none universal)

LoopDefect; TransportBoundaryDefect; PrimitiveCellularDefect; MultiFaceBoundaryKernelDefect; NonSaturatedFaceDefect; MultiGeneratorFaceLattice. Evidence for each is a handful of hand-built finite examples in the same round or the one before. Open obligations are in each `record.json`.

## Antibodies mined (scope-limited; none universal)

Holonomy-Is-Not-Curvature; Holonomy-Filling-Quotient-Not-Curvature; RawReduction-May-Erase-PrimitiveHolonomy; Single-Occurrence-Flip-Breaks-d2-Zero; RawMod-m-Exactness-Can-Hide-PrimitiveClass; Rank-Alone-Does-Not-Determine-Quotient.

## Supports / does not support / narrowest claim / next test

- **Supports:** a single model pass, at high reasoning effort, produced consistent small finite examples and a reusable set of "holonomy is not curvature" style refusals, and kept its lifts separate from derived results.
- **Does not support:** any derivation of curvature, transport geometry, gauge groups or physics. It does not support the correctness of the homology computations (Smith normal forms etc.), which I did not recompute. It does not support R1/R2 exhaustiveness or failure. It says nothing about LLMs in general.
- **Narrowest defensible claim:** in this setup the walk reached a certified cycle obstruction and then explored face-attachment bookkeeping, and the model proposed a possible third move class (certify/refuse) under its own definition.
- **Next tests needed:**
  1. Recompute the RW-003 to RW-006 finite claims independently (for example sympy Smith normal form).
  2. Rerun with `max_tokens` of about 128k, as the earlier RW-001 run used, so reasoning does not truncate the RECORD, and continue rounds 7 to 30.
  3. Have an independent check of the `neither` classification, because here the model graded itself.
  4. Force a round that asks for the first non-cochain demand (for example transport between different marks) to leave the homology loop.
