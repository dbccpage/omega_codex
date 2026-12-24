---
title: Gareport
status: Goo
tier: 5
morphism_type: generation
prompt_class: unknown
---

# GAP REPORT: 

## The Prompt
---
**Copy and paste this directly into your Claude Code terminal**

---
Create a team, spawn-team audit-force "ACT AS THE CARTOGRAPHER. Use 5 to 10 sub-agents to help you. Conduct a 'Vital Signs' audit on the Orchestration Layer.

CONTEXT:
We suspect a 'Synchronous Masquerade'. The 'Body' (Code) might exist, but the 'Nervous System' (Wiring) and 'Metabolism' (Data Flow) might be dead.

YOUR MISSION:
Don't just read the files. TRACE THE EXECUTION PATH.

EXECUTE THESE 5 CHECKS:

1. THE SPARK PLUG (Wiring Check)
   - Scan `backend/education/pipeline.py`.
   - Does it *instantiate* `PipelineAgentInvoker`? Or is it using a placeholder `pass`?
   - Search for usages of `PipelineAgentInvoker` in the entire codebase. Is it called anywhere?

2. THE NERVOUS SYSTEM (Event Spine Liveness)
   - Don't just check if `sentinel_handlers.py` exists.
   - CHECK THE LOGIC: Does `EducationPipeline` emit a `PHASE_START` event?
   - CHECK THE DATA: Query `sentinel.observations`. Are there rows? Or is the table empty? (If you can't query DB, check for `events.jsonl` file size).

3. THE METABOLISM (Economic Fitness)
   - Search for `EFF` or `EconomicFitness`.
   - Is there any code that *calculates* `Revenue / Cost`?
   - Or is Black Rod just a text profile with no mathematical authority?

4. THE LATCHING MECHANISM (Crystallizer)
   - Search `sentinel.crystallizer_memory` or `sentinel.execution_logs`.
   - Is there a cron job or background task that queries `count(*) > 5`?
   - If not, report: 'System is Perpetually Deliberative (No Latching).'

5. THE GATES (Physical vs. Psychological)
   - Look at `DevelopmentEngine._check_gate`.
   - Does it use `os.path.exists()` (Physical)?
   - Or does it ask an LLM 'Did you finish?' (Psychological)?

OUTPUT:
Produce a 'VITAL SIGNS REPORT':
| Component | Status | Evidence (File/Line or DB Row) | Verdict (Alive/Zombie/Vaporware) |
|-----------|--------|--------------------------------|----------------------------------|
| ...       | ...    | ...                            | ...                              |

Recommend the SINGLE file to edit to turn the 'Zombie' components into 'Alive' components."