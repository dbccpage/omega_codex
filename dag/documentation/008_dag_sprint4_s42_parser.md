# 008: DAG Sprint 4 — S4.2: claim declaration and binding parser

**AuthorityEffect:** None.

**Instrument:** `dag/documentation/sprint4_binding_parser.py` (deterministic, stdlib only, read-only). Implements the Plan v3.2 (006) §3 contract — the syntax the owner adopted (ruling 2: inline HTML comments).

## 1. What the parser does

- Finds claim declarations `<!-- claim: ID sha256=<hash> -->` and binding lines `<!-- bind: CLAIM NODE sha256=<hash> rev=<n> role=<role> -->`.
- Computes each claim's span (declaration → next heading or next declaration) and its canonical hash (LF endings, trailing whitespace stripped, marker lines excluded), and compares it with the declared paper-side hash.
- Validates every binding independently against the DAG: node exists, `statement_sha256` matches the pin, `revision` matches the pin, role is in the seven-role vocabulary (`direct`, `premise`, `composition`, `specialization`, `example`, `counterexample`, `context`).
- Classifies each declared claim: **BOUND_VALIDATED**, **BOUND_INVALID** (with per-binding reasons), or **DECLARED_UNBOUND**. Bindings pointing at undeclared claims are reported as orphans. A paper with no declarations reports **INVENTORY_NOT_ESTABLISHED**.
- A validated binding asserts *binding integrity* only — the exact paper text was bound to the exact node statement, with a role and grounds. It does not assert semantic support; that separation (006 §3.4) is preserved in the parser's vocabulary and output.

## 2. Verification

The parser carries a `--self-test` fixture exercising all four conditions plus the orphan case, run at delivery:

| Fixture claim | Expected | Got |
| --- | --- | --- |
| C-OK (declared, correctly pinned `direct` bind) | BOUND_VALIDATED | BOUND_VALIDATED |
| C-UNBOUND (declared, no binds) | DECLARED_UNBOUND | DECLARED_UNBOUND |
| C-PAPEREDIT (declared hash ≠ span) | BOUND_INVALID | BOUND_INVALID |
| C-NODEEDIT (bind pin ≠ node statement hash) | BOUND_INVALID | BOUND_INVALID |
| bind to undeclared claim C-GHOST | orphan reported | orphan reported |

**SELF-TEST PASS** (exit 0). Negative controls from the §7 list that are parser-level — paper-side edit and node statement change — are exactly C-PAPEREDIT and C-NODEEDIT.

## 3. First estate run

Against the pilot paper (`atlas/ANA-021-PROJ-OBS/000_projection_obstruction/paper.md`): **0 declarations, INVENTORY_NOT_ESTABLISHED** — the formal confirmation of the S4.1 preliminary marker scan (0 markers estate-wide). No paper in the estate yet carries a declaration; that is the starting state S4.3 changes for its pilot package.

## 4. Next stage

S4.3: the small, connected PO-000 pilot package (owner ruling 3) — select a connected set of PO-000 claims, declare them in `paper.md` with hashes, bind them to their DAG nodes with typed roles and evidence, and run this parser as the package's gate. S4.3 is the first stage that modifies a paper, and the first reconciliation work under the lossless invariant (006 §4.3).
