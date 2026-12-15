# RED AGENT SWARM — CONSOLIDATED KILL REPORT

**Date**: 2026-02-14
**Target**: anomalon codebase (main branch)
**Composite Kill Score**: 66/100

## CRITICAL FINDINGS BY SEVERITY

### TIER 1 — WILL KILL YOU (Score 80+)

**RED-2: "Sovereign" is a lie.**

- `sovereign_types.py:9` imports from application layer.
- `cohomology.py:37` imports from application layer.
- `driver.py:40` imports `requests` and `anthropic` in a "Tier 0" file.
- `vector_search.py:29` imports `google.cloud.aiplatform` in a "Tier 2 Substrate" file.
- `config.py:64-78` — "single source of truth" is just `os.environ.get()` wrappers.

**RED-3: Single-line OOM attacks.**

- `symmetry_hunter.py:138` — `rglob("*")` with no depth/count limit.
- `driver.py:176-206` — loads ALL SAGA files into memory unbounded.
- `driver.py:298-308` — halt conditions bypassable via malicious LLM output.
- `vector_search.py:279` — no limit on upsert batch size (10M vectors = 120GB).

### TIER 2 — WILL HURT YOU (Score 60-79)

**RED-1: Race conditions in core infrastructure.**

- `bedrock.py:61-68` — pool interning not atomic (duplicate instances break identity).
- `bedrock.py:134` — unbounded `_POOL` dict = memory leak.
- `pg_event_store.py:52-53` — auto-commit after every insert breaks UoW pattern.
- `symmetry_hunter.py:42-46` — bare `except`: catches `KeyboardInterrupt`/`SystemExit`.

**RED-7: Category Theory is half-real.**

- 2 broken laws (`Monad.ap` derivation wrong, `NaturalTransformation` placeholder).
- `catkit/core.py:49-52` — Applicative law violation (missing `pure` in `ap`).

**RED-6: Frontend naming anarchy.**

- 18 CamelCase directories, 29 CamelCase files in `frontend/src/`.
- 3 ALL-CAPS root markdown files not in exception list.

**RED-4: Verification partially broken.**

- Sovereign stack can't verify (Ollama dependency not running).

### TIER 3 — COSMETIC DAMAGE (Score <30)

**RED-5: Skill formatting is 86% compliant.**

- 4 `sprint-*` skills use obsolete `---` yaml format.
- 1 skill (`autoskill`) completely missing sovereign header.

## TOP 5 VULNERABILITIES (RANKED)

1. `symmetry_hunter.py:138`: Point root at `/` -> Instant OOM.
2. `driver.py:458-523`: Malicious LLM responses -> API burn.
3. `bedrock.py:61-68`: Concurrent `from_bytes` -> Identity broken.
4. `sovereign_types.py:9`: Domain imports Application -> Arch Violation.
5. `catkit/core.py:49-52`: Applicative composition fails.
