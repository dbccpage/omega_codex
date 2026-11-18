---
documentation_contract: symbol-game-documentation/v1
title: "Lesson 03: Null-Totality SQL Fences and Three-Valued Logic"
kind: pedagogical-lesson
track: 115_relational_contracts_and_governance
status: active
maturity: production
claim_status: verified
authority_effect: "None"
---

# Lesson 03: Null-Totality SQL Fences and Three-Valued Logic

**AuthorityEffect:** None.  
**Track:** 115_relational_contracts_and_governance  
**Governing Rule:** [`.agents/rules/math/rl_relational_contract_and_exact_math_discipline.md`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/.agents/rules/math/rl_relational_contract_and_exact_math_discipline.md)

---

## 1. Pedagogical Objective

In this lesson, you will master **null-totality SQL fences**, the perils of SQL three-valued logic (`TRUE`, `FALSE`, `UNKNOWN`), and how null-safe equality operators (`IS DISTINCT FROM`) prevent silent verification failures in SQLite databases.

---

## 2. Theoretical Architecture: The SQL Three-Valued Logic Trap

In SQL (including SQLite and PostgreSQL), comparisons involving `NULL` yield `UNKNOWN` rather than `TRUE` or `FALSE`:
$$\text{NULL} = \text{NULL} \implies \text{UNKNOWN}$$
$$\text{NULL} \neq \text{NULL} \implies \text{UNKNOWN}$$
$$\text{WHERE } \text{col} = 'val' \implies \text{Filters out UNKNOWN rows silently!}$$

If a verification audit uses standard equality (`=`), two records that both contain uninitialized `NULL` columns will evaluate to `UNKNOWN`, which evaluates as falsy in `WHERE` clauses, potentially masking critical defects or omitting rows from integrity checks.

---

## 3. Sovereign Defense: Null-Totality Fences

To prevent unhandled `NULL` values from corrupting verification:

### 1. Schema Preflight (`NOT NULL` Constraints)
All database columns storing state, hashes, receipts, or candidate IDs must declare `NOT NULL` with explicit typed defaults:
```sql
CREATE TABLE council_motions (
    motion_id TEXT PRIMARY KEY NOT NULL,
    council_id TEXT NOT NULL,
    verdict TEXT NOT NULL CHECK (verdict IN ('ACCEPT', 'REJECT', 'REFUSE')),
    hash_chain TEXT NOT NULL DEFAULT '',
    authority_effect TEXT NOT NULL DEFAULT 'None'
);
```

### 2. Null-Safe Comparison (`IS DISTINCT FROM`)
When asserting agreement between two records or tables, always use the null-safe distinctness predicate:
```sql
-- CORRECT: Correctly distinguishes NULL from non-NULL and evaluates NULL IS NOT DISTINCT FROM NULL as FALSE
SELECT count(*) FROM global_verdicts g
JOIN local_products p ON g.entity_id = p.entity_id
WHERE g.verdict IS DISTINCT FROM p.verdict;
```

---

## 4. Candidate Exhaustiveness

Mere count equality (`len(checked) == len(declared)`) does not certify exhaustiveness. Relational joins must assert set equality and cardinality match:
```python
assert set(checked_ids) == set(declared_ids) and len(checked_ids) == len(declared_ids), (
    f"Candidate mismatch: {len(checked_ids)} checked vs {len(declared_ids)} declared"
)
```

---

## 5. Check for Understanding

1. **Why does `col = NULL` in SQL evaluate to `UNKNOWN`?**  
   *Answer:* Standard SQL follows Kleene 3-valued logic, treating `NULL` as an unknown value rather than a distinct literal; two unknown values cannot be asserted equal.
2. **What does `IS DISTINCT FROM` do when both sides are `NULL`?**  
   *Answer:* It treats two `NULL`s as not distinct (`NULL IS DISTINCT FROM NULL` is `FALSE`), correctly preventing spurious mismatches while safely detecting when one side is `NULL` and the other is not.

---

## 6. Claim Hygiene Summary

1. **What it supports:** Supports relational integrity in SQLite databases by eliminating three-valued logic failure modes.
2. **What it does not support:** Does not claim SQL schemas alone guarantee business logic correctness without application validation.
3. **Narrowest defensible claim:** `NOT NULL` constraints, explicit typed sentinels, and `IS DISTINCT FROM` queries eliminate `UNKNOWN` logic bypasses in database integrity verifiers.
4. **Next test needed:** Extended Normal Form Four Pillars in Lesson 04.
