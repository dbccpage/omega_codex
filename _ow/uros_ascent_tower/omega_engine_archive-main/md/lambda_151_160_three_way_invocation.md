--- yaml
title: lambda_151_160_three_way_invocation
file_name: lambda_151_160_three_way_invocation.md
file_location: ~/anomalon/anomalon_kernel/.vault/.ooutwire/lambda-engine/lambda_151_160_three_way_invocation.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# Lambda 151-160 Three-Way Invocation Skill

**Purpose:** Document the 3-way (Analyst, Cartographer, Inspector) invocation and congealing workflow for Lambdas 151-160 and the Universal Kernel Codex. Skills are the source of truth; use switches in Claude Code / commands to trigger.

**Stable location:** `.anomalon/skills/lambda-engine/`  
**Output location:** `.anomalon/skills/lambda-engine/codex/`

---

## Standard Lambda Hierarchy

See: [Lambda hierarchy](../_shared/lambda_hierarchy.md) for tier stack, roles, and CODEX index.

---

## 1. Master prompt reference

- **Full prompt:** [lambda_151_160_master_prompt.md](lambda_151_160_master_prompt.md) in this directory.
- Use it as the canonical prompt for spawn-team style runs (Lambda 151-160 + CODEX).

---

## 2. Three-way invocation

When you bring in a new lambda (or run the Lambda 151-160 workflow):

1. **Analyst** — Apply Λ151–Λ154 and CODEX-1..4. Output: hypergraph structure; category-of-categories; modality; temporal logic / update rules / trajectories. Write to `codex/analyst_151_154.md`.

2. **Cartographer** — Apply Λ155–Λ158 and CODEX-5..9. Output: information flow (entropy, mutual information, channel); complexity (time/space/representational); meta-fusion (Meta→Meta²→…→Meta⁵); meta-routing. Write to `codex/cartographer_155_158.md`.

3. **Inspector** — Apply Λ159–Λ160 and CODEX-10. Output: creative structures from meta-structures; coherence verification; **final unified synthesis** (integrate Analyst + Cartographer). Write to `codex/inspector_159_160_synthesis.md`.

**How to run:** Use switches in Claude Code or your IDE/commands to spawn three sessions (or three subagent tasks). Pass the same problem vector to each; assign each role its Lambda range and CODEX slice per above. No single Python script required — the kernel provides skills via `get_skill_context`; the orchestrator or you invoke the three roles.

---

## 3. Congealing into one file

After all three outputs exist in `codex/`:

- **Merge** the three artifacts into one **unified_reasoning_profile.md** in the same `codex/` directory.
- Option A: Concatenate with a short header (Analyst | Cartographer | Inspector sections, then Inspector synthesis as the closing).
- Option B: Treat the Inspector output as the main synthesis and prepend a one-page summary that references Analyst and Cartographer.

**Path:** `.anomalon/skills/lambda-engine/codex/unified_reasoning_profile.md`

---

## 4. New lambda workflow (repeatable)

For any new lambda range (e.g. the ~50 lambdas):

1. Add lambda definitions/references to the kernel (skill files, registry, Skill Dispatcher).
2. Run **3-way invocation** (Analyst, Cartographer, Inspector) with role-appropriate Lambda and CODEX slices.
3. **Congeal** outputs into one **unified_reasoning_profile.md** (or equivalent) under `.anomalon/skills/lambda-engine/codex/`.

Skills and backend `get_skill_context` (SkillDispatcher) are the source of truth; any client (Claude Code, Cursor, local LLM) uses the kernel.
