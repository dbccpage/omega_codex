# Long-horizon v4 pilot — decision memo (M0→M1→M2a→M3)

AuthorityEffect: None. GenesisEffect: None. No production DB writes, no merge, no deletions/mass moves.

## KEEP
- Flat atlas/ANA-* layout; ANA-666 historical alias distinct from ANA-000 directory.
- Git source custody + PostgreSQL projection; v1/v2 reciprocal/migrated-vs-strict/path-bound receipt contracts.
- Occurrence/unit/claim-revision/binding/release distinctions; composite antijoin; witness-scoped evidence; three compression guarantees.

## MODIFY
- Candidate additive schema only (m1_candidate), shrink to views after M0 live-schema confirmation; SQL unexecuted BLOCKED.
- Reference repair: only 8 verified active previews; 385 dag atlas/papers hits likely hash-bound — preserve+alias, never launder.

## REJECT
- DB-primary cutover, DAG v3, global string substitution, pooling evidence attributes, status promotion from relocation.

## DEFER
- Live DB inspection, aggregate/full-tree census, M2b/M4+, generator ownership for claims_and_dag/dag.

Strongest counterexamples: AIR-C01 flattening loses parent; AIR-C02 future-observation agreement with no induced update; TS-01/03/04 no exact ledger row.
Smallest adequate change: this staged pilot package + dry-run demo; owner decisions: live DB access, repair authorization beyond previews, schema namespace.

Baseline 35f96c06 ancestor of main abd3e183 (#1589), drift 6 commits scoped. Gates: Q15 PASS, Q01-Q14/Q16 PARTIAL (gates.json). M2a 526 units all unreviewed, 415 spans 100% bounded coverage. M1 finite checks 20/20. Demo interrupt/resume hashes equal.
