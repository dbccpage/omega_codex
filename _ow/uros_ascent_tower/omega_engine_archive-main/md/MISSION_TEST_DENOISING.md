# Mission Test: Epistemic Audit of Narrative Denoising

**Objective**: Verify the integrity of the Media Immune System using a cross-council mission.

## Orchestration Plan (orchestrator)

1. **Spawn `aletheia`**: Audit the facts of the "Target Narrative" using `skill-loader`.
2. **Spawn `dianoia`**: De-noise the narrative to identify tribal signals.
3. **Spawn `erc`**: Calibrate the findings and assign a Brier Score.
4. **Final Review**: `cc-chair` reviews the audit and decides on the "Reality Status."

## Execution Steps

### Step 1: Fact Verification
>
> Agent: `aletheia` (Identity loaded via skill-loader from `.claude/agents/aletheia.md`)
> Skill: `epistemic-audit` (Loaded from `.claude/skills/epistemic-audit/SKILL.md`)

- [ ] Scan targets in `cringe_news_feed.json`.
- [ ] Cross-reference with `holographic_sources.db`.

### Step 2: Signal Extraction
>
> Agent: `dianoia` (Identity loaded via skill-loader)
> Skill: `narrative-denoising` (Loaded from `.claude/skills/narrative-denoising/SKILL.md`)

- [ ] Identify emotional triggers (fear/desire).
- [ ] Map the "Magic Gap" (M_gap) of the primary claims.

### Step 3: Probability Calibration
>
> Agent: `erc` (Identity loaded via skill-loader)
> Skill: `magic-gap-measurement` (Loaded from `.claude/skills/magic-gap-measurement/SKILL.md`)

- [ ] Assign Brier score to the total narrative stability.

---
> *Verification is the process of collapsing many lies into a single truth.*
