# 008: DAG Sprint 4 — S4.2: claim declaration and binding parser

*Corrective pass (per the AMBER review of PR #2036): duplicate declarations and duplicate node IDs are rejected with locations, never overwritten; malformed marker candidates are detected independently of the strict syntax and reported (a malformed bind beside a valid one can no longer vanish); markers must stand alone on their line — a marker sharing a line with mathematical content is a diagnostic, so no content is ever hashed away; node integrity is verified by re-digesting the actual statement (the DAG contract is sha256 of the raw statement string, 400/400 sampled nodes) rather than comparing two stored strings; fixture hashes are computed, not arbitrary; bindings carry an optional `evidence=<ref>` and the parser reports evidence availability per binding (RECORDED / UNVERIFIED) without equating it with support; a `--strict` mode serves as the S4.3 gate (rejects empty inventory, unbound claims, evidence-less bindings); invocation without papers is a usage error.*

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

The extended self-test (9 checks, all PASS, run normally and under `python3 -O`) covers the review's negative-control table: paper claim edited (C-PAPEREDIT), node hash pin changed (C-NODEEDIT), **node statement changed without updating its stored hash** (C-STALE — caught by re-digesting the statement), node revision changed (C-REV), duplicate claim declaration (diagnostic with both locations), duplicate DAG node ID (load rejected), malformed claim marker (diagnostic), malformed binding beside a valid one (claim validates, malformed bind reported, run fails), mathematical text sharing a marker line (NOT_STANDALONE diagnostic), unknown role (C-ROLE), missing node (C-MISSING), orphan binding, empty inventory (a real fixture paper with no markers), unbound declaration, and a correctly declared and bound claim (C-OK, with evidence recorded).

## 3. First estate run

Against the pilot paper (`atlas/ANA-021-PROJ-OBS/000_projection_obstruction/paper.md`): **0 declarations, INVENTORY_NOT_ESTABLISHED** — the formal confirmation of the S4.1 preliminary marker scan (0 markers estate-wide). No paper in the estate yet carries a declaration; that is the starting state S4.3 changes for its pilot package.

## 4. Next stage

S4.3: the small, connected PO-000 pilot package (owner ruling 3) — select a connected set of PO-000 claims, declare them in `paper.md` with hashes, bind them to their DAG nodes with typed roles and evidence, and run this parser as the package's gate. S4.3 is the first stage that modifies a paper, and the first reconciliation work under the lossless invariant (006 §4.3).
