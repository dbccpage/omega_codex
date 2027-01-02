# SG0 Walk Ideas — Prompt Civilization (`ANA-007-PCIV`)

**AuthorityEffect:** `None` (`certified_implies_authorized: false`)  
**Source:** Deduplicated extraction from retired `experiments/sg0/walks/` files (`plan_and_results.md`, `run_two_ships_walk.py`, `two_rules_walks_i.*`).

## Retained Prompting & Campaign-Design Patterns

1. **Basin rotation with compact carry-forward (`plan_and_results.md`):** Rotate attack basins every call (never >3 consecutive calls in one basin), passing only compact findings from the latest two attempts plus needed earlier items (`LEDGER_CAP = 6000` chars in `run_two_ships_walk.py`). Schedule periodic **blind** probes (e.g., steps 4 and 16 in Two Rules) with source terms only to detect chain-induced framing drift.
2. **Scheduled task governs; model `next_prompt` is subordinate (`run_two_ships_walk.py`):** Always send the host's scheduled task first and append any model-suggested `next_prompt` explicitly marked subordinate; when they conflict, the scheduled task governs and logs an antibody instance.
3. **Require smallest explicit countermodel + concrete claim status:** Demand explicit tags (`PROVED`, `CHECKED`, `ASSUMED`, `CONJECTURE`, `UNRESOLVED` or `conjecture`/`counterexample`/`repair`/`question`), forbidding prose-only verification claims.
4. **Known limitation — rotation alone does not defeat semantic repetition (`plan_and_results.md`):** Changing basin names still repeated the preservation/absence objection across `TR-001`–`TR-018`. Future prompt schedules should change only one experimental variable (model, visibility, or response budget) per rerun and measure *cost per distinct checked finding*.
5. **Dual-section output contract (`run_two_ships_walk.py`):** Allow free-form derivation prose followed by exactly one trailing fenced ```` ```json ```` record, refusing partial parses rather than scraping prose.

