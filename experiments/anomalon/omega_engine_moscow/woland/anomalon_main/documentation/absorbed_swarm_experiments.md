# Swarm experiments absorbed into Woland

AuthorityEffect: None.

Woland is the only swarm. Five older swarm experiments lived under
`omega_engine_ppo/architecture_review/099_project_anomalon/workflows/`. They were
frozen, paid experiments copied from the LGGR repository, and they could not run
in anomalon: they import `swarm.*` and `workflows.*`, and neither package exists here.
This note keeps what they measured and says where each useful piece now sits in
Woland. Jeremy approved deleting the whole folder on 2026-11-16 once these lessons
landed. Its bytes remain in git at commit `cb9c724145b420f7e0067ce95c05b5263ab965d2`.

## Receipts

Reviewed 2026-11-16 by Claude (thread "Fold other swarms into Woland"). The tree
digest is the SHA-256 of `sha256sum` over every file in sorted path order, cut to
16 hex characters.

| Folder | Files | Bytes | Tree digest | Finding | Disposition |
|---|---:|---:|---|---|---|
| `concurrent_code_engineering_swarm` | 96 | 48,837,497 | `2d35fd2f19997e9d` | Compact role directives beat raw-receipt and traceback feedback on one seed | Folded: `domain/role_directives.py`, `LggrGluingAdapter.role_directives`; folder deleted |
| `lggr_rsi_swarm` | 79 | 207,587,453 | `ed5630b8848c66e9` | LGGR helps host rules, live controllers absorb it, out-of-model false accepts rise | Folded as rules R2 and R3 below; folder deleted |
| `concurrent_five_agent_swarm` | 68 | 24,028,906 | `e47b179bee3aa812` | No LGGR advantage over a strong conventional checker | Folded as rule R4; folder deleted |
| `live_five_agent_swarm` | 55 | 5,939,790 | `89a082674dd3868d` | Same null result, serial scheduler | Folded as rule R4; folder deleted |
| `grok_swarm_lab` | 58 | 10,244,078 | `8de24a031491375e` | Offline v2 rerun: B and C tie (33 commits each, 309 vs 310 attempts) | Folded as rule R4; folder deleted; its sealed zip (SHA-256 `fd233b5e…`) stays in history at `cb9c7241` |
| `parent.py` | 1 | | `ac7b7d705f028b96` | Shared arm/wave loop for the five children | Deleted; superseded by Woland bouts and `replay.py` |

## Rules Woland keeps

**R1. Give each seat one compact directive, not the raw receipt.** Raw signed receipts
in every prompt bloated tokens. Producer and consumer also renamed the same key from
both sides in the same wave. Rank the modules by dependency. The upstream producer
of a contested seam holds its interface, consumers align to it, and an immutable
contract clash escalates everyone. The directive keeps one small record per
contested seam: which producer owns which keys, and which consumer aligns to which
output. Input alignment, output hold and conservation repair are independent
obligations, so a module between two contested seams aligns its input and holds its
output. Witness: seed 6102 (schema and fee drift). The compact directive closed in 1 wave, 6 calls and $0.0057. The sequential traceback
took 2 waves, 12 calls and $0.0165. That is one seed, so it supports the design
rule, not a rate. Code: `domain/role_directives.py`.

**R2. Put LGGR in host rules, not in seat prompts.** Under a fixed four-unit
verification budget (400 generated tasks, five Haiku seats), LGGR evidence selection
beat uncertainty reduction as a host rule: +0.268 correct decisions, 95% CI
[0.225, 0.309]. Given to live controllers as advice, it made no difference: −0.001,
CI [−0.013, 0.013]. The controllers reached about 85% with or without any note.

**R3. A fast LGGR selector needs an out-of-model guard.** On controls where the hidden
value lies outside the public domain, LGGR selection resolved quickly and wrongly.
At 4 units it made 46 false accepts, against 24 for uncertainty reduction. Woland
must refuse or defer when the declared domain does not cover the case.

**R4. Safety came from one complete common gate, not from LGGR receipts.** In both
five-agent pilots every arm shared the same execution gate, and none made an invalid
SQLite write. LGGR feedback recovered 2 of 3 paired feasible faults in the
concurrent pilot, while conventional feedback recovered 3 of 3. In the serial pilot
it was 1 of 2 for every arm. Woland may not claim an LGGR advantage for seat feedback
without a fresh benchmark.

**R5. Spend discipline was already right and stays.** The experiments kept one
cumulative ledger and a lock. An interrupted run kept its allocation, and no failed
seed was replaced. Woland's provider budget and call ledger (`domain/providers/`)
carry this forward.

## Not absorbed

The synthetic fixtures (settlement pipeline, diamond, SQLite dispatch board, Hall
capacity checks) are not copied. Woland benchmark packets come from real work. The
two pipeline shapes survive only as test fixtures in
`tests/domain/test_role_directives.py`.
