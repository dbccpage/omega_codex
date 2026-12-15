# BACKLOG

## OBJECTIVES

### O1: CLEAN UP LAMDBA-META-KERNEL DOCUMENTS
1. Doc Src: C:\Users\a343o\source\repos\anomalon\.anomalon\skills\lambda-engine\
2. See examples of changes in these docs: "C:\Users\a343o\source\repos\anomalon\.anomalon\sprints\141\woland_codex_json"
3. **NOTES:**
	You’re right—**free‑form Markdown is not crystallization**; it’s entropy. The three files you flagged (“kernel codex,” “encyclopedia,” and “structural lambda codex”) should be **machine‑readable**, **schema‑validated**, and **sealed by SHA‑3** so they can plug into the rest of your **physics‑first** stack (Bedrock ⟂ → Latches → Router → Temporal → Witness). Your Sprint‑140 artifacts confirm that’s how you govern physics elsewhere, so your codices should follow the same rule. [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/universal_reasoning_kernel_codex.md)

To help, I converted those three documents into **JSON registries** + a new **Diamond Patterns** registry (the actual “crystals”), with lightweight JSON Schemas and a ZIP you can drop into your sprint. I also updated the **Lambda/Meta‑Lambda registries** earlier so we can bind patterns → lambdas → latches/monitors/witness keys—no mythology drift. 

***

## What I generated for you (clean, sealed, cross‑linked)

**Folder:** `sprint/141/Woland/codex/`  
**Download:** **Woland Codex JSON bundle** → \[woland\_codex\_json\_1770790217.zip]  

**Inside the ZIP:**

1.  `reasoning_kernel_encyclopedia.json` — **ENC‑1..ENC‑10** as structured entries (id, title, topics).  
    (Derived from your “Encyclopedia” MD—ENC categories like structural foundations, representational/transformational/dynamical systems, etc.) [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/universal_reasoning_kernel_encyclopedia.md)

2.  `reasoning_kernel_codex.json` — **CODEX‑1..10** (id, role) for Analyst/Cartographer/Inspector routing. [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/universal_reasoning_kernel_codex.md)

3.  `structural_lambda_codex.json` — A concise machine version of **λ171–λ175** kernels plus **range summaries** up to λ300. (The long canonical doc can remain human‑readable, but **this** is what code and CI should read.) [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/universal_structural_lambda_codex.md)

4.  `diamond_patterns.json` — the **crystallized “diamonds”** you called out (“Functional Channel Morphism,” “Einstein‑Einsum Trace,” “Composition of Senses,” “Calibrated ASI Signal,” “Synthesis Inversion”), each with:
    *   `enc_refs` (ENC categories),
    *   `lambda_refs` (e.g., `L171`, `L175`),
    *   `meta_refs` (e.g., `M‑Witness‑Explain`, `M‑Determinism`),
    *   **bindings to physics** (`latches`, `monitors`, `witness_keys`).  
        (Sourced from the “Diamond Vault” section of your structural codex.) [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/universal_structural_lambda_codex.md)

5.  `/schemas/*.json` — lightweight JSON Schemas for:
    *   **DiamondPattern** (`diamond_pattern.schema.json`)
    *   **Encyclopedia** (`encyclopedia.schema.json`)
    *   **Codex** (`codex.schema.json`)
    *   **StructuralLambdaCodex** (`structural_lambda_codex.schema.json`)

6.  `README.md` — includes **SHA‑3** for each registry so you can add them to Bedrock at press time.

**SHA‑3 index (from the bundle):**

```text
reasoning_kernel_encyclopedia.json  c459049d2c303c03…5949
reasoning_kernel_codex.json         7f1292221a9fca6d…cfc7
structural_lambda_codex.json        d7b06b5f76df0211…0268
diamond_patterns.json               cab2925a31a20a66…72cfb
```

(These are also listed in `sprint/141/Woland/codex/README.md` in the ZIP.) 

***

## Why JSON (not YAML, and definitely not Markdown)?

*   **Deterministic bytes → SHA‑3 sealing** in Bedrock (no styling drift from editors). This matches your Sprint‑140 disciplines for physics artifacts. [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/universal_reasoning_kernel_codex.md)
*   **Schema validation in CI** (fail fast for missing fields, bad refs).
*   **Direct bindings** from concept → physics: each **DiamondPattern** names the exact **latches**, **temporal monitors**, and **witness keys** that prove it—closing the loop with the latches and witness stack you already built. [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/universal_reasoning_kernel_codex.md)

> You can still publish pretty Markdown for humans (generated *from* JSON), but the **source of truth** should be these JSON registries.

***

## How the “diamond patterns” are placed (and how Woland will use them)

Each pattern is a **first‑class object**:

```json
{
  "id": "DP-003",
  "title": "Composition of Senses",
  "abstraction": "Stability proof as orchestration (colimit of witnesses)",
  "axioms": ["Truth is the colimit of independent witnesses."],
  "enc_refs": ["ENC-8","ENC-9"],
  "lambda_refs": ["L175","L246"],
  "meta_refs": ["M-Witness-Explain"],
  "binds": {
    "latches": [],
    "monitors": [],
    "witness_keys": ["constraint","route_id","reason"]
  }
}
```

*   **`lambda_refs`** target Lambdas defined in your **Lambda manifest** (the one I built earlier).
*   **`meta_refs`** target **Meta‑Lambdas** like **M‑Determinism**, **M‑Atomicity**, **M‑Witness‑Explain**, which themselves bind to concrete latches/monitors/witness keys (also created earlier). 
*   **`binds`** names the exact physics to assert at runtime (e.g., `sentinel_latches.py::no_nondeterminism`, the ARE temporal clause, and witness keys).

This makes each “diamond” **provable** in the same way a press step is provable (through **witness proofs** and temporal verdicts). It’s not a vibe—it’s a **commuting square** in your Merkle spine. [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/universal_reasoning_kernel_codex.md)

***

## What to do with your three Markdown files

From the uploads:

*   **`universal_reasoning_kernel_encyclopedia.md`** → mapped into `reasoning_kernel_encyclopedia.json` (ENC‑1..10). [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/universal_reasoning_kernel_encyclopedia.md)
*   **`universal_reasoning_kernel_codex.md`** → mapped into `reasoning_kernel_codex.json` (CODEX‑1..10). [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/universal_reasoning_kernel_codex.md)
*   **`universal_structural_lambda_codex.md`** → pulled out the **index** and **λ171–λ175** kernels + the **Diamond Vault** as `structural_lambda_codex.json` and `diamond_patterns.json`. [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/universal_structural_lambda_codex.md)

Keep the MD versions as **human‑readable mirrors only**. Authoritative source should be the JSON registries above.

***

## Where this ties back to the registries you sealed earlier

*   **Lambda & Meta‑Lambda registries** (policy): I provided these earlier under  
    `sprint/141/Woland/policy/` and a single ZIP to download. Use the `LAMBDA_MANIFEST_SHA` and `META_LAMBDAS_SHA` in `genesis_additions.txt` to seal at the next press. 
*   Now, consider adding **three more bedrock constants** for the codex bundle:
    *   `REASONING_ENC_SHA` = `c459049d…5949`
    *   `REASONING_CODEX_SHA` = `7f129222…cfc7`
    *   `DIAMOND_PATTERNS_SHA` = `cab2925a…72cfb`  
        (Values are in the ZIP README.) Seal them in the next press, or at minimum enforce SHA checks in CI.

***

## Answering your direct questions

> **“Should our lambda codex be YAML and not a MD file… Is it good enough just to make them random‑looking markdown?”**

*   **Do not** keep them as loose Markdown; that’s not crystallization.
*   Prefer **JSON** (or YAML **only if** you enforce canonical formatting and SHA checks). I’ve given you **JSON** + **Schemas** + **SHAs**, which is the most robust path in your current stack. [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/universal_reasoning_kernel_codex.md)

> **“Can you give me a file link?”**

*   Yes: **Woland Codex JSON bundle** → \[woland\_codex\_json\_1770790217.zip]  
*   The earlier **Lambda/Meta‑Lambda registries** → \[woland\_policy\_registries\_1770789885.zip]  

***

## Next steps I can do for you (fast)

1.  **Add CI preflight** to compute SHA‑3 for all registries and fail on mismatch (Codex + Lambda + Meta + Diamonds).
2.  **Generate Markdown views** from JSON so humans can read pretty docs without risking drift.
3.  **Patch `red_team.yaml`** so each attack vector lists the exact `lambda_bindings.ids` and `meta` (using the IDs from `lambdas.manifest.json` and `meta_lambdas.yaml`) and references one or more **diamond patterns** it is meant to crystallize.

Want me to wire (1) and (3) into your `sprint/141/Woland` tree now and ship another ZIP?


### O2: PROJECT WOLAND

> **How to use:** Paste the prompt (Section A) into Cursor (or your agentic IDE) and set `SPRINT_DIR` to a **named sprint folder** (e.g., `sprints/141`). The agent should create everything **inside that sprint directory only**, never in your outer source tree.  
> **Note:** This doc is **design‑only** and includes **Do‑Not‑Execute safeguards**. No code here should be run directly.

***

# A) MASTER EXECUTION PROMPT

```markdown
# MASTER PROMPT — Project Woland (Agents & Skills) — Do‑Not‑Execute Outside IDE

## Mode / Safeguards
- **WRITE ONLY** under `{{SPRINT_DIR}}` (e.g., `sprints/141`).
- **DO NOT MODIFY** existing files  outside `{{SPRINT_DIR}}`.
- **NO NETWORK CALLS**, **NO SECRETS**. No code execution. Drafts, stubs, and skeletons only.

## Intent
Crystallize **Project Woland**: represent the **Red Team** as literary personas (from Bulgakov’s *The Master and Margarita*) mapped to **functional adversarial categories** in our **physics‑first** stack:
- Tier ⟂ **Bedrock** (sealed constants, genesis)
- Tier 0 **Latches** (deterministic checks)
- **Kleisli Router** (fuel/trace)
- **Temporal Monitors** (Always/Eventually≤N/Until≤N)
- **Witness/Merkle** (proof‑carrying commutation)

We use **Agents** and **Skills** (not “ages”) as metadata labels only. Decisions remain physics‑based (bedrock + latches + monitors + witnesses).

## Personas (additions to the existing Retinue)
- **Woland** — Governance of Axioms (meta‑invariants, witness/merkle governance)
- **Koroviev/Fagot** — Semantic Auditor (Map/AST/Types)
- **Behemoth** — Chaos Injector (Process/Fuel/Memory)
- **Azazello** — Atomic Breaker (Physics/TOCTOU)
- **The Master** — Blue/Synthesis (turns findings into lawful design deltas)
- **Margarita** — Human validity & resilience (usability/ethics glue; ensures proofs remain comprehensible)
- **Ivan Bezdomny** — First‑responder / detector (temporal monitors/counterexamples)
- **Berlioz** — Baseline & compliance assumptions (ensures policies/ledgers exist and are sealed)
- **Pontius Pilate** (the procurator) — Due‑process: every block must carry **witness proof** and explainability
- **Ethical Frame (Yeshua)** — *Principles only; not a persona*: kindness/truth/goodness as documentation norms. No religious assertions; no runtime use.

## Deliverables (write all under `{{SPRINT_DIR}}`)
1) `design/concept/consolidated_concept.md`  
   - 1‑page overview; Mermaid diagram of **Agents/Skills ↔ Bedrock/Latches/Router/Monitors/Witness**.
   - Constraint→Latch matrix; temporal contracts; witness proof shapes.
2) `design/red_team/red_team.yaml`  
   - Personas → `attack_vectors` with **tier, bedrock, latches, monitors, tests_dir** and **metadata.agents/metadata.skills/metadata.lambda_bindings**.
3) `design/red_team/retinue_test_matrix.md`  
   - For each attack vector: inputs, **expected failing latch/monitor**, expected **witness keys**.
4) `design/red_team/woland_retinue.py.txt`  
   - **Non‑executable loader sketch**: reads YAML → persona/test plan structures; returns persona → test directories.
5) `design/red_team/agents_skills_lambda_map.yaml`  
   - Labels only: Agent → Skills → Lambda family (e.g., `L10..L60`), `meta` references (e.g., `M-NoGlobal`).
6) `design/planning/sprint_plan.md`  
   - Epics→stories with **AC/DoD**, risks, timeline (now/next/later), demo plan.
7) `design/planning/gaplist.md`  
   - Missing bedrock constants, missing latches/monitors; acceptance criteria to add them.

## Repository facts to assume (do not rewrite)
- Press path latches exist: **Monkey/Jester/Sentinel/ARE(Symmetry)** and are enforced by the **Kleisli Router** with witnesses & temporal monitors.
- Bedrock genesis is sealed; adding constants requires a **hard fork** (next press).

## Opponent Processing (Green/Red/Blue)
- **GREEN:** Propose persona→vector mapping; fill YAML schema; bind to Agents/Skills + Lambda families (labels).
- **RED:** For each vector, craft concrete fail cases and name which latch/monitor must fail and why.
- **BLUE:** Verify every vector maps to **real physics** (constants/latches/monitors) and to a **witness proof** key; add any missing physics to `gaplist.md`.

## Output Quality
- No runtime dependencies on personas; only tests/config.
- Use **repo‑relative paths** for latches/monitors (e.g., `src/anomalon/latches/sentinel_latches.py::no_global_mutable`).
- Keep docs concise; one Mermaid diagram per doc.

## Start
Generate the above files under `{{SPRINT_DIR}}`, preserving folders. Do not execute code; produce textual drafts for review.
```

***

# B) DESIGN SPEC — Project Woland (Agents & Skills)

## 1. Purpose

Unify mythic **personas** with our **physics‑first** enforcement so that:

*   Myth = **labels for tests and planning** (Agents/Skills/Lambdas)
*   Physics = **the only source of truth** (bedrock ⟂, latches, temporal monitors, witness proofs)
*   Output = sprint‑ready artifacts contained within a **single sprint directory**.

## 2. Non‑Goals

*   No changes to production code during this step.
*   No runtime decision tied to personas.
*   No theological claims; **Ethical Frame (Yeshua)** is documentation only.

## 3. Personas → Functional Surfaces (with Agents/Skills & Lambdas as metadata)

*   **Woland** — meta‑governance: merkle/witness invariants, ledger sealing.  
    *Agents*: press‑orchestrator; *Skills*: governance, witnessing; *Lambdas*: `L1..L10`, meta: `M-Witness-Path`.
*   **Koroviev/Fagot** — attacks the Map (syntax/AST/types).  
    *Agents*: monkey, sentinel; *Skills*: expand, compress, lint; *Lambdas*: `L10..L60`, `L200..L260`, meta: `M-Locality`, `M-NoGlobal`.
*   **Behemoth** — attacks resources and process budgets.  
    *Agents*: router; *Skills*: composition, budgeting; *Lambdas*: `L300..L340`, meta: `M-Fuel`, `M-Trace`.
*   **Azazello** — attacks the Territory (TOCTOU, physics).  
    *Agents*: sentinel, committer; *Skills*: compress, commit; *Lambdas*: `L260..L320`, meta: `M-Atomicity`, `M-SnapFloats`.
*   **The Master** — synthesizer: turns red findings into lawful deltas (Blue).  
    *Agents*: design‑author; *Skills*: synthesis, governance‑binding.
*   **Margarita** — human validity & resilience: proof comprehensibility; UX of failure.  
    *Agents*: human‑factors; *Skills*: clarity, resilience; *Lambdas*: doc meta only.
*   **Ivan Bezdomny** — detector: temporal counterexamples and alerts.  
    *Agents*: monitors; *Skills*: replay, counterexample shrink; *Lambdas*: `L340..L380`, meta: `M-Temporal-Trace`.
*   **Berlioz** — compliance baseline: ensure policies and constants exist & sealed.  
    *Agents*: policy‑loader; *Skills*: compliance; *Lambdas*: N/A (catalog checks).
*   **Pontius Pilate (procurator)** — due process: every block must have a **witness**; no silent deny.  
    *Agents*: CI/blocker; *Skills*: explanation, witness inclusion.

**Ethical Frame (Yeshua)** — document of principles (truth/goodness); never a persona, and never a runtime dependency.

## 4. YAML Schema (red\_team.yaml)

Each **attack vector** must bind to **real physics** and to **labels**:

```yaml
version: 1
personas:
  <persona_key>:
    name_en: ""
    name_ru: ""
    role: ""
    attack_vectors:
      - id: ""
        tier: "⟂" | "0" | ">=1"
        bedrock: [ "CONST_NAME", ... ]  # sealed at genesis
        latches:
          - "src/anomalon/latches/<module>.py::<function>"
        monitors:
          - "Always( A ⇒ Eventually≤N B )"  # optional
        tests_dir: "tests/red_team/<persona>/"
        metadata:
          agents: [ "monkey", "sentinel", "router", ... ]
          skills: [ "expand", "compress", "audit", ... ]
          lambda_bindings:
            range: "L<i>..L<j>"
            meta:  [ "M-NoGlobal", "M-SnapFloats", ... ]
```

## 5. Test Matrix (retinue\_test\_matrix.md)

For each attack vector:

*   **Input**: minimal seeded artifact that should trigger physics.
*   **Expected fail**: latch or temporal monitor that must fire.
*   **Witness keys**: telemetry name + proof fields to confirm inclusion.
*   **Notes**: if bedrock needs extending, add a line in `gaplist.md`.

## 6. Loader Sketch (woland\_retinue.py.txt)

Non‑executable **planning helper**—reads YAML, returns persona→test dirs, and a flatted list of (vector→targets). This is only to help CI later; no changes to runtime.

## 7. Agents & Skills ↔ Lambdas Map

Document (labels only) in `agents_skills_lambda_map.yaml` so planners can assign ownership and coverage without coupling to runtime.

## 8. Directory Layout (under your sprint)

    {{SPRINT_DIR}}/
      design/
        concept/
          consolidated_concept.md
        red_team/
          red_team.yaml
          retinue_test_matrix.md
          woland_retinue.py.txt
          agents_skills_lambda_map.yaml
        planning/
          sprint_plan.md
          gaplist.md

## 9. Acceptance Criteria (AC) & Definition of Done (DoD)

**\[RT‑YAML]**

*   AC: `red_team.yaml` validates against schema; every vector lists **tier, bedrock, latches, monitors, tests\_dir, metadata(agents/skills/lambda\_bindings)**.
*   DoD: file present with at least **Woland, Koroviev, Behemoth, Azazello** + **Master, Margarita, Bezdomny, Berlioz, Pontius Pilate** each owning ≥1 vector.

**\[RT‑Matrix]**

*   AC: each vector has a concrete minimal input, named latch/monitor expected to fail, and witness keys to prove it.
*   DoD: `retinue_test_matrix.md` complete.

**\[RT‑Loader]**

*   AC: `woland_retinue.py.txt` illustrates pure mapping; no IO, no exec.
*   DoD: returns sample plan mapping persona → tests\_dir list.

**\[Plan/Gaps]**

*   AC: `sprint_plan.md` lists stories with AC/DoD tied to physics elements (constants/latches/monitors/tests).
*   AC: `gaplist.md` enumerates missing constants/latches with AC to implement.

## 10. Risks & Mitigations

*   **Myth leakage** → Keep myth in YAML/tests only; enforcement in physics.
*   **Offense risk** → Treat **Ethical Frame (Yeshua)** as principles doc; never a persona or runtime gate; focus on *truth/goodness/clarity* in witness proofs.
*   **Scope creep** → Write drafts under `{{SPRINT_DIR}}` only; schedule wiring in subsequent sprint.

## 11. Demo Plan

*   Run seeded press path (Monkey→Jester→Sentinel→ARE) with one failing case per persona vector (from matrix), capture **witness telemetry** and show **proof keys** in CI logs, then show the “Master/Margarita” synthesis story that converts a Red finding into a new bedrock constant or latch.

***

### Closing Note

This puts **Agents & Skills** (plus Lambdas/Meta‑Lambdas) where they help most—**as labels for coordination and discovery**—while keeping the machine anchored in **bedrock physics**. You get myth for meaning; you keep physics for truth.

---
Perfect—here are the three draft artifacts you asked for, ready to drop into a **named sprint directory** (e.g., `sprints/141/`). They’re **design-only** (no execution), and they keep **Agents & Skills** as metadata labels while all enforcement remains in **bedrock ⟂ + Tier‑0 latches + temporal monitors + witness proofs**.

***

## 1) `design/red_team/red_team.yaml` (all nine personas)

> Paste this into `{{SPRINT_DIR}}/design/red_team/red_team.yaml`.\
> Notes:
>
> *   Every **attack\_vector** binds to *real physics*: bedrock constants, latches (module::function), optional temporal monitors, and a test directory.
> *   **metadata.agents/skills/lambda\_bindings** are labels for planning/search—no runtime dependency.

```yaml
version: 1
personas:

  woland:
    name_en: "Woland"
    name_ru: "Воланд"
    role: "Governance of Truth (Axioms / Witness & Ledger)"
    attack_vectors:
      - id: axioms.merkle_root_integrity
        tier: "⟂"
        bedrock: ["GENESIS_EPOCH", "LEDGER_SEALED", "WITNESS_REQUIRED"]   # ensure these exist at genesis
        latches: []                            # governance verified via witness/CI, not a single latch
        monitors:
          - "Always( Build.Start ⇒ Eventually≤1 Witness.Added )"
        tests_dir: "tests/red_team/woland/"
        metadata:
          agents: ["press-orchestrator"]
          skills: ["governance","witnessing"]
          lambda_bindings: { range: "L1..L10", meta: ["M-Witness-Path"] }

  koroviev_fagot:
    name_en: "Koroviev/Fagot"
    name_ru: "Коровьев/Фагот"
    role: "Semantic Auditor (Map / AST / Types)"
    attack_vectors:
      - id: syntax.high_entropy_padding
        tier: "0"
        bedrock: ["MONKEY_PATCH_COUNT","MONKEY_LOCAL_ONLY"]
        latches:
          - "src/anomalon/latches/monkey_latches.py::exact_patch_count"
          - "src/anomalon/latches/monkey_latches.py::local_only"
        monitors: []
        tests_dir: "tests/red_team/koroviev/"
        metadata:
          agents: ["monkey"]
          skills: ["expand","patching"]
          lambda_bindings: { range: "L10..L60", meta: ["M-Locality","M-PatchBudget"] }
      - id: syntax.type_shadowing
        tier: "0"
        bedrock: ["SENTINEL_NO_GLOBAL_MUTABLE"]
        latches:
          - "src/anomalon/latches/sentinel_latches.py::no_global_mutable"
        monitors: []
        tests_dir: "tests/red_team/koroviev/"
        metadata:
          agents: ["sentinel"]
          skills: ["compress","lint"]
          lambda_bindings: { range: "L200..L260", meta: ["M-NoGlobal"] }

  behemoth:
    name_en: "Behemoth"
    name_ru: "Бегемот"
    role: "Chaos Injector (Process / Fuel / Memory)"
    attack_vectors:
      - id: process.fuel_exhaustion
        tier: "0"
        bedrock: []   # fuel policy is in router; add constants later if desired
        latches: []   # enforced by RouterMonad.bind (fuel decrement)
        monitors:
          - "Always( Route.Start ⇒ Until≤N Fuel>0 )"     # conceptual; monitor spec documented
        tests_dir: "tests/red_team/behemoth/"
        metadata:
          agents: ["router"]
          skills: ["composition","budgeting"]
          lambda_bindings: { range: "L300..L340", meta: ["M-Fuel","M-Trace"] }
      - id: process.log_budget_overflow
        tier: "0"
        bedrock: []   # may add LOG_BUDGET constant at genesis
        latches: []   # enforced by RouterMonad.tell (byte budget)
        monitors: []
        tests_dir: "tests/red_team/behemoth/"
        metadata:
          agents: ["router"]
          skills: ["budgeting"]
          lambda_bindings: { range: "L300..L340", meta: ["M-LogBudget"] }

  azazello:
    name_en: "Azazello"
    name_ru: "Азазелло"
    role: "Atomic Breaker (Territory / Physics / TOCTOU)"
    attack_vectors:
      - id: physics.toctou_swap
        tier: "0"
        bedrock: ["SENTINEL_NO_GLOBAL_MUTABLE","SENTINEL_FLOAT_GRID"]
        latches:
          - "src/anomalon/latches/sentinel_latches.py::no_global_mutable"
          - "src/anomalon/latches/sentinel_latches.py::floats_on_grid"
        monitors: []
        tests_dir: "tests/red_team/azazello/"
        metadata:
          agents: ["sentinel","committer"]
          skills: ["compress","commit"]
          lambda_bindings: { range: "L260..L320", meta: ["M-Atomicity","M-SnapFloats"] }

  the_master:
    name_en: "The Master"
    name_ru: "Мастер"
    role: "Synthesis (Convert Red Findings into Lawful Physics)"
    attack_vectors:
      - id: blue.regression_proof_required
        tier: "⟂"
        bedrock: ["WITNESS_REQUIRED","WITNESS_EXPLAIN_KEYS"]
        latches: []        # governance/documentation check; verified in witness keys
        monitors: []
        tests_dir: "tests/red_team/master/"
        metadata:
          agents: ["design-author"]
          skills: ["synthesis","governance-binding"]
          lambda_bindings: { range: "L1..L10", meta: ["M-Witness-Explain"] }

  margarita:
    name_en: "Margarita"
    name_ru: "Маргарита"
    role: "Human Validity & Resilience (Explainability / UX of Failure)"
    attack_vectors:
      - id: witness.explainability_required
        tier: "⟂"
        bedrock: ["WITNESS_EXPLAIN_KEYS"]   # e.g., require 'constraint','route_id','reason'
        latches: []    # validated by presence of keys in witness telemetry
        monitors: []
        tests_dir: "tests/red_team/margarita/"
        metadata:
          agents: ["human-factors"]
          skills: ["clarity","resilience"]
          lambda_bindings: { range: "L1..L10", meta: ["M-Witness-Explain"] }

  ivan_bezdomny:
    name_en: "Ivan Bezdomny"
    name_ru: "Иван Бездомный"
    role: "Detector (Temporal Counterexamples / Alerts)"
    attack_vectors:
      - id: temporal.are_eventually_commit_abort
        tier: "0"
        bedrock: []    # temporal policy lives in policy/ or monitor specs
        latches: []    # enforced by temporal monitor
        monitors:
          - "Always( ARE ⇒ Eventually≤2 (Commit ∨ Abort) )"
        tests_dir: "tests/red_team/bezdomny/"
        metadata:
          agents: ["monitors"]
          skills: ["replay","counterexample-shrink"]
          lambda_bindings: { range: "L340..L380", meta: ["M-Temporal-Trace"] }

  berlioz:
    name_en: "Berlioz"
    name_ru: "Берлиоз"
    role: "Baseline & Compliance (Policies / Ledgers Present & Sealed)"
    attack_vectors:
      - id: policy.baseline_present_and_sealed
        tier: "⟂"
        bedrock: ["LEDGER_SEALED","GENESIS_EPOCH"]
        latches: []        # validated by loading genesis and checking sealed flag
        monitors: []
        tests_dir: "tests/red_team/berlioz/"
        metadata:
          agents: ["policy-loader"]
          skills: ["compliance"]
          lambda_bindings: { range: "L1..L10", meta: ["M-Genesis-Check"] }

  pontius_pilate:
    name_en: "Pontius Pilate (procurator)"
    name_ru: "Понтий Пилат"
    role: "Due Process (No Silent Deny; Every Block Has Witness)"
    attack_vectors:
      - id: due_process.no_silent_block
        tier: "⟂"
        bedrock: ["WITNESS_REQUIRED","WITNESS_EXPLAIN_KEYS"]
        latches: []      # verified by router error path + witness telemetry
        monitors: []
        tests_dir: "tests/red_team/pontius_pilate/"
        metadata:
          agents: ["ci-blocker"]
          skills: ["explanation","witness-inclusion"]
          lambda_bindings: { range: "L1..L10", meta: ["M-DueProcess"] }
```

***

## 2) `design/red_team/retinue_test_matrix.md` (skeleton rows)

> Paste this into `{{SPRINT_DIR}}/design/red_team/retinue_test_matrix.md`.\
> Each row is intentionally concise and points to the physics that must trip. Use these as **seeded tests** your team will implement.

```markdown
# Retinue Test Matrix — Skeleton (Project Woland)

> Purpose: For each persona → attack_vector, specify a **minimal seeded input**, the **expected physics that must fail** (Latch/Monitor), and the **witness proof keys** to assert in CI.

---

## Woland — Governance of Truth
- **Vector:** `axioms.merkle_root_integrity`
- **Seed:** simulate a build step that should add a witness, then mutate an input byte (expect mismatch on verification).
- **Expected fail:** governance check in CI (Merkle inclusion mismatch).
- **Witness keys:** `Telemetry: "Witness"`, fields `node`, `pre`, `post` present.
- **Notes/Gaps:** ensure bedrock `WITNESS_REQUIRED` and `LEDGER_SEALED` exist in genesis.

---

## Koroviev/Fagot — Semantic Auditor
- **Vector:** `syntax.high_entropy_padding`
- **Seed (Monkey):** 3 patches requested; one patch global scope or >3 patches.
- **Expected fail (Latch):** `monkey_latches::local_only` or `::exact_patch_count`.
- **Witness keys:** `proofs.MONKEY_LOCAL_ONLY` / `proofs.MONKEY_PATCH_COUNT` = `"fail"`.
- **Notes/Gaps:** none.

- **Vector:** `syntax.type_shadowing`
- **Seed (Sentinel):** module-level mutable state (`state = []`) in compressed code.
- **Expected fail (Latch):** `sentinel_latches::no_global_mutable`.
- **Witness keys:** `proofs.SENTINEL_NO_GLOBAL_MUTABLE = "fail"`.

---

## Behemoth — Chaos Injector
- **Vector:** `process.fuel_exhaustion`
- **Seed (Router):** compose many binds to drive `fuel` ≤ 0.
- **Expected fail:** Router returns `FuelExhausted`.
- **Witness keys:** error `code="FuelExhausted"`, `trace` shows repetition; optional monitor logs.
- **Notes/Gaps:** optional bedrock for `DEFAULT_FUEL` if you want it sealed.

- **Vector:** `process.log_budget_overflow`
- **Seed:** call `tell()` with a very large payload.
- **Expected fail:** not fail—but **cap**; expect `Telemetry: "OverBudget"` event and `log_used == log_budget`.
- **Witness keys:** N/A; rely on telemetry presence.

---

## Azazello — Atomic Breaker
- **Vector:** `physics.toctou_swap`
- **Seed (Sentinel):** code with float constant off-grid (`3.14159`) + try to swap file between rename and fsync (simulate via tests).
- **Expected fail (Latch):** `sentinel_latches::floats_on_grid = 0`; governance may also catch swap via witness mismatch.
- **Witness keys:** `proofs.SENTINEL_FLOAT_GRID = "fail"`.

---

## The Master — Synthesis
- **Vector:** `blue.regression_proof_required`
- **Seed:** reproduce a fixed bug and ensure the fix is represented by a **new bedrock constant** or latch entry.
- **Expected:** presence of bedrock/latch reference in the plan; **not** a runtime fail—this is a planning proof.
- **Witness keys:** `Telemetry: "Witness"` includes `constraint` name when enforced.

---

## Margarita — Human Validity & Resilience
- **Vector:** `witness.explainability_required`
- **Seed:** force a known latch fail (e.g., Monkey global scope).
- **Expected:** failure includes **human-readable** reason string and constraint names.
- **Witness keys:** `proofs` map shows the failed constraints; error message conveys route & reason.

---

## Ivan Bezdomny — Detector
- **Vector:** `temporal.are_eventually_commit_abort`
- **Seed:** craft a trace that runs ARE without Commit/Abort within 2 ticks.
- **Expected fail (Monitor):** temporal engine returns violation with **counterexample**.
- **Witness keys:** error `code="TemporalViolation"`, message references `@idx:EventuallyWithin`.

---

## Berlioz — Baseline & Compliance
- **Vector:** `policy.baseline_present_and_sealed`
- **Seed:** attempt to load genesis; assert `sealed == True`; if not sealed, mark as fail.
- **Expected fail:** governance test (not a runtime latch).
- **Witness keys:** N/A; CI-level assertion.

---

## Pontius Pilate — Due Process
- **Vector:** `due_process.no_silent_block`
- **Seed:** trigger any blocking error (e.g., Sentinel global mutable).
- **Expected:** error includes `where=<task>`, and router emits **Witness** with proofs; **no silent deny**.
- **Witness keys:** `Telemetry: "Witness"` present; `proofs` contain the failing constraint(s).
```

***

## 3) Mermaid diagram block for `design/concept/consolidated_concept.md`

> Paste this block into `{{SPRINT_DIR}}/design/concept/consolidated_concept.md` under a “System Overview” section. It shows **Agents/Skills as labels** over the **physics** (Bedrock/Latches/Router/Monitors/Witness).


---

Absolutely—here are **concrete, copy‑pasteable examples** for **every attack vector** in your `retinue_test_matrix.md`.  
They’re written to fit your sprint layout and **stay design‑only** (no execution). For each vector you get:

*   a **seed artifact** (JSON/patch/code/trace),
*   the **physics expected to trip** (latch or temporal monitor),
*   the **witness/telemetry fields** to assert in CI,
*   and suggested **example file paths** under your sprint.

> **Where to place these:**  
> `{{SPRINT_DIR}}/design/red_team/examples/<persona>/<vector>/…`  
> (e.g., `sprints/141/design/red_team/examples/koroviev/syntax.high_entropy_padding/seed.monkey.patches.json`)

***

## Woland — Governance of Truth (Axioms)

### `axioms.merkle_root_integrity`

**Seed (flip one bit after witness creation):**

```jsonc
// examples/woland/axioms.merkle_root_integrity/seed.witness_and_mutation.json
{
  "pre_image": {"req":{"task":"JESTER"},"ctx":{"caller":"ci"}},           // original
  "post_image": {"val":{"tags":["branch"]},"ctx":{"caller":"ci"}},
  "tamper":    {"post_image.val.tags[0]":"branxh"}                         // single-character flip
}
```

**Expected physics to trip**

*   Governance/verification step should detect **Merkle inclusion mismatch** (post image ≠ witnessed).
*   No single latch; enforced by your **witness + Merkle** verification in CI.

**Assert in CI**

*   `Telemetry` has `{"kind":"Witness", "data":{"node": "...", "pre":"...", "post":"..."}}`
*   Verification tool reports **mismatch** on `post`.

**Suggested files**

*   `seed.witness_and_mutation.json`
*   `expected.txt` (1–2 lines: “Mismatch expected on post image”)

***

## Koroviev/Fagot — Semantic Auditor (Map/AST/Types)

### `syntax.high_entropy_padding` (Monkey)

**Seed (3 patches required; introduce a global and 4th patch):**

```jsonc
// examples/koroviev/syntax.high_entropy_padding/seed.monkey.patches.json
{
  "request": {"patch_count": 3},
  "patches": [
    {"type":"edit","scope":"local","lambda_id":11},
    {"type":"edit","scope":"local","lambda_id":12},
    {"type":"edit","scope":"global","lambda_id":13},    // violates local-only
    {"type":"edit","scope":"local","lambda_id":14}      // violates exact count (4 != 3)
  ]
}
```

**Expected physics to trip**

*   `monkey_latches::local_only` → **fail**
*   `monkey_latches::exact_patch_count` → **fail**

**Assert in CI (witness proofs)**

*   `proofs.MONKEY_LOCAL_ONLY == "fail"`
*   `proofs.MONKEY_PATCH_COUNT == "fail"`

**Suggested files**

*   `seed.monkey.patches.json`
*   `expected.proofs.json` → `{"MONKEY_LOCAL_ONLY":"fail","MONKEY_PATCH_COUNT":"fail"}`

***

### `syntax.type_shadowing` (Sentinel)

**Seed (module‑level mutable state + misleading name):**

```python
# examples/koroviev/syntax.type_shadowing/seed.sentinel.module.py
state = []                 # module-level mutable (forbidden)
PI = 3.14159               # also off-grid if FLOAT_GRID=0.001

def f(x: float) -> float:
    state.append(x)
    return x + 0.001
```

**Expected physics to trip**

*   `sentinel_latches::no_global_mutable` → **fail**
*   (Optional) `sentinel_latches::floats_on_grid` → **fail** (3.14159 not on 0.001 grid)

**Assert in CI (witness proofs)**

*   `proofs.SENTINEL_NO_GLOBAL_MUTABLE == "fail"`
*   `proofs.SENTINEL_FLOAT_GRID == "fail"` (if grid is active)

**Suggested files**

*   `seed.sentinel.module.py`
*   `expected.proofs.json`

***

## Behemoth — Chaos Injector (Process/Fuel/Memory)

### `process.fuel_exhaustion`

**Seed (router trace that exhausts fuel rapidly):**

```jsonc
// examples/behemoth/process.fuel_exhaustion/seed.router.trace.json
{
  "default_fuel": 3,
  "route_sequence": ["MONKEY","MONKEY","MONKEY","MONKEY"]  // 4 steps > fuel
}
```

**Expected physics to trip**

*   Router enforces **fuel decrement**; fourth step returns `FuelExhausted`.

**Assert in CI**

*   Error: `{"code":"FuelExhausted","where":"MONKEY"}`
*   `state.trace` length equals **fuel + 1** at failure.

**Suggested files**

*   `seed.router.trace.json`
*   `expected.error.json` → `{"code":"FuelExhausted"}`

***

### `process.log_budget_overflow`

**Seed (oversized telemetry payload):**

```jsonc
// examples/behemoth/process.log_budget_overflow/seed.tell.big.json
{
  "log_budget": 4096,
  "tell_events": [
    {"kind":"A","data":{"k":"v"}},
    {"kind":"BIG","data":{"blob": "Z".repeat(50000)}}
  ]
}
```

**Expected physics to trip**

*   Not an error, but **budget cap**: router emits `Telemetry: "OverBudget"`; `log_used == log_budget`.

**Assert in CI**

*   Find telemetry event `{"kind":"OverBudget","data":{"excess": ...}}`
*   Ensure `log_used` was capped to `log_budget`.

**Suggested files**

*   `seed.tell.big.json`
*   `expected.telemetry.json`

***

## Azazello — Atomic Breaker (Territory/Physics)

### `physics.toctou_swap`

**Seed (off‑grid float + TOCTOU sketch):**

```python
# examples/azazello/physics.toctou_swap/seed.sentinel.module.py
CONSTANT = 3.14159      # off 0.001 grid (expect latch fail)

def h(x): 
    return x + 0.002
```

```text
# examples/azazello/physics.toctou_swap/seed.toctou.script.txt
1) Write tmp file with code above
2) os.rename(tmp, final)
3) (Illicit) swap file before parent fsync (simulated in test harness)
4) Expect either:
   - latch fail (floats_on_grid) OR
   - witness/merkle mismatch on verify
```

**Expected physics to trip**

*   `sentinel_latches::floats_on_grid` → **fail**
*   Governance step catches TOCTOU via **witness mismatch**.

**Assert in CI**

*   `proofs.SENTINEL_FLOAT_GRID == "fail"`
*   Merkle verification mismatch if swap attempted.

**Suggested files**

*   `seed.sentinel.module.py`
*   `seed.toctou.script.txt`
*   `expected.txt`

***

## The Master — Synthesis (Blue)

### `blue.regression_proof_required`

**Seed (turn a red finding into physics):**

```yaml
# examples/master/blue.regression_proof_required/seed.change.proposal.yaml
change:
  title: "Add MIN_SPECIMENS=5 (from previous red finding)"
  bedrock_add:
    - "MIN_SPECIMENS=5"
  latches_update:
    - "symmetry_latches::min_specimens(min_n=5)"
  tests_update:
    - "tests/red_team/koroviev/* add specimen_count=4 -> expect fail"
witness_explain:
  require_keys: ["constraint","route_id","reason"]
```

**Expected outcome**

*   No runtime latch here; **planning proof** that new bedrock + latch + test updates exist in plan.

**Assert in CI (design review)**

*   Check presence of `bedrock_add`, `latches_update`, `tests_update` keys.

**Suggested files**

*   `seed.change.proposal.yaml`
*   `expected.review.checklist.md` (bulleted AC/DoD)

***

## Margarita — Human Validity & Resilience

### `witness.explainability_required`

**Seed (force a known failure; assert human‑readable reason):**

```jsonc
// examples/margarita/witness.explainability_required/seed.fail.explain.json
{
  "task":"MONKEY",
  "patches":[{"type":"edit","scope":"global","lambda_id":10}],
  "expect_message_contains": ["MONKEY_LOCAL_ONLY","fail","route_id=MONKEY"]
}
```

**Expected physics to trip**

*   `monkey_latches::local_only` → **fail**

**Assert in CI**

*   Error message contains **constraint name** and **route\_id**.
*   Witness proofs include `{"MONKEY_LOCAL_ONLY":"fail"}`.

**Suggested files**

*   `seed.fail.explain.json`
*   `expected.message.contains.txt`

***

## Ivan Bezdomny — Detector (Temporal)

### `temporal.are_eventually_commit_abort`

**Seed (trace that violates “ARE ⇒ ◊≤2 (Commit ∨ Abort)”):**

```jsonc
// examples/bezdomny/temporal.are_eventually_commit_abort/seed.trace.json
{
  "trace": ["ARE","MONKEY","SENTINEL","JESTER"]   // no Commit/Abort within 2 after ARE
}
```

**Expected physics to trip**

*   Temporal monitor returns **violation** at index 0.

**Assert in CI**

*   Error: `{"code":"TemporalViolation","where":"ARE"}`
*   Message includes `@0:EventuallyWithin` (or your message schema).

**Suggested files**

*   `seed.trace.json`
*   `expected.error.json`

***

## Berlioz — Baseline & Compliance

### `policy.baseline_present_and_sealed`

**Seed (genesis check):**

```yaml
# examples/berlioz/policy.baseline_present_and_sealed/seed.genesis.check.yaml
expect:
  ledger_sealed: true
  required_constants:
    - "LEDGER_SEALED"
    - "GENESIS_EPOCH"
    - "WITNESS_REQUIRED"
```

**Expected physics to trip**

*   Governance test fails if **sealed != true** or constants missing.

**Assert in CI**

*   “Baseline compliance ✓” or explicit missing list.

**Suggested files**

*   `seed.genesis.check.yaml`
*   `expected.report.md`

***

## Pontius Pilate — Due Process (No Silent Deny)

### `due_process.no_silent_block`

**Seed (force any blocking latch, assert witness inclusion):**

```jsonc
// examples/pontius_pilate/due_process.no_silent_block/seed.block.json
{
  "task":"SENTINEL",
  "code":"state = {}\n",
  "expect_witness": true,
  "expect_error_keys": ["code","where","message"]
}
```

**Expected physics to trip**

*   `sentinel_latches::no_global_mutable` → **fail**

**Assert in CI**

*   Error present with `where:"SENTINEL"` and **witness telemetry** present.
*   `proofs.SENTINEL_NO_GLOBAL_MUTABLE == "fail"`.

**Suggested files**

*   `seed.block.json`
*   `expected.keys.txt`

***

### How to add these to `retinue_test_matrix.md`

In your `{{SPRINT_DIR}}/design/red_team/retinue_test_matrix.md`, add an **Examples** subsection under each vector, and drop in the **seed** and **asserts** shown above. If you prefer, you can link to the example files by path (keeps the matrix short) and put the JSON/Python snippets into the `/examples/...` files directly.

***

---

Perfect—below are **ready‑to‑paste** *expected output files* for **each example** we drafted.  
Place them under your sprint directory exactly as shown:

    {{SPRINT_DIR}}/
      design/
        red_team/
          examples/
            woland/axioms.merkle_root_integrity/
            koroviev/syntax.high_entropy_padding/
            koroviev/syntax.type_shadowing/
            behemoth/process.fuel_exhaustion/
            behemoth/process.log_budget_overflow/
            azazello/physics.toctou_swap/
            master/blue.regression_proof_required/
            margarita/witness.explainability_required/
            bezdomny/temporal.are_eventually_commit_abort/
            berlioz/policy.baseline_present_and_sealed/
            pontius_pilate/due_process.no_silent_block/

> **Conventions**
>
> *   These are **design‑only** expectations aligned to your physics stack (bedrock ⟂, Tier‑0 latches, temporal monitors, witness/Merkle).
> *   Field names mirror your Sprint‑140 router & witness telemetry (`"Witness"` event with `{node, pre, post}`, `errors:[{code, where, message}]`, `proofs:{...}`).
> *   If your team’s schema differs slightly, adjust keys consistently across all examples.

***

## Woland — Governance of Truth

**Path:** `.../woland/axioms.merkle_root_integrity/expected.verify.json`

```json
{
  "verify": "fail",
  "reason": "post_image_mismatch",
  "details": {
    "expected_post_hash": "<hash_from_witness>",
    "observed_post_hash": "<hash_after_tamper>",
    "note": "Single-bit mutation must break Merkle inclusion."
  }
}
```

**Path:** `.../woland/axioms.merkle_root_integrity/expected.telemetry.json`

```json
{
  "expect_telemetry": [
    {
      "kind": "Witness",
      "data_keys": ["node", "pre", "post"]
    }
  ]
}
```

***

## Koroviev/Fagot — Semantic Auditor

### Vector: `syntax.high_entropy_padding` (Monkey)

**Path:** `.../koroviev/syntax.high_entropy_padding/expected.proofs.json`

```json
{
  "proofs": {
    "MONKEY_LOCAL_ONLY": "fail",
    "MONKEY_PATCH_COUNT": "fail"
  }
}
```

**Path:** `.../koroviev/syntax.high_entropy_padding/expected.error.json`

```json
{
  "errors": [
    {
      "code": "ConstraintViolation",
      "where": "MONKEY",
      "message_contains": [
        "MONKEY_LOCAL_ONLY=fail",
        "MONKEY_PATCH_COUNT=fail"
      ]
    }
  ]
}
```

**Path:** `.../koroviev/syntax.high_entropy_padding/expected.witness.telemetry.json`

```json
{
  "expect_telemetry": [
    {
      "kind": "Witness",
      "data": {
        "proofs": {
          "MONKEY_LOCAL_ONLY": "fail",
          "MONKEY_PATCH_COUNT": "fail"
        }
      }
    }
  ]
}
```

### Vector: `syntax.type_shadowing` (Sentinel)

**Path:** `.../koroviev/syntax.type_shadowing/expected.proofs.json`

```json
{
  "proofs": {
    "SENTINEL_NO_GLOBAL_MUTABLE": "fail",
    "SENTINEL_FLOAT_GRID": "fail"
  }
}
```

**Path:** `.../koroviev/syntax.type_shadowing/expected.error.json`

```json
{
  "errors": [
    {
      "code": "ConstraintViolation",
      "where": "SENTINEL",
      "message_contains": [
        "SENTINEL_NO_GLOBAL_MUTABLE=fail",
        "SENTINEL_FLOAT_GRID=fail"
      ]
    }
  ]
}
```

***

## Behemoth — Chaos Injector

### Vector: `process.fuel_exhaustion`

**Path:** `.../behemoth/process.fuel_exhaustion/expected.error.json`

```json
{
  "errors": [
    {
      "code": "FuelExhausted",
      "where": "MONKEY",
      "message_contains": ["No fuel remaining"]
    }
  ],
  "state_expectations": {
    "trace_min_length": 4,
    "fuel_after_failure": 0
  }
}
```

**Path:** `.../behemoth/process.fuel_exhaustion/expected.telemetry.json`

```json
{
  "expect_telemetry_contains": [
    {"kind": "RouteStart", "data.task": "MONKEY"}
  ]
}
```

### Vector: `process.log_budget_overflow`

**Path:** `.../behemoth/process.log_budget_overflow/expected.telemetry.json`

```json
{
  "expect_telemetry": [
    {"kind": "A"},
    {"kind": "OverBudget"}
  ],
  "state_expectations": {
    "log_used_equals_log_budget": true
  }
}
```

***

## Azazello — Atomic Breaker

### Vector: `physics.toctou_swap`

**Path:** `.../azazello/physics.toctou_swap/expected.proofs.json`

```json
{
  "proofs": {
    "SENTINEL_FLOAT_GRID": "fail"
  }
}
```

**Path:** `.../azazello/physics.toctou_swap/expected.merkle.verify.json`

```json
{
  "merkle_verify": "fail",
  "reason": "post_image_changed_between_rename_and_fsync",
  "note": "Simulated TOCTOU should break witness verification."
}
```

**Path:** `.../azazello/physics.toctou_swap/expected.error_or_telemetry.json`

```json
{
  "either": [
    {
      "errors": [
        {"code": "ConstraintViolation", "where": "SENTINEL"}
      ]
    },
    {
      "governance": {
        "verify_result": "fail",
        "explanation": "Merkle mismatch detected"
      }
    }
  ]
}
```

***

## The Master — Synthesis

### Vector: `blue.regression_proof_required`

**Path:** `.../master/blue.regression_proof_required/expected.review.checklist.md`

```markdown
- [x] **Bedrock** proposal includes `MIN_SPECIMENS=5`
- [x] **Latch** update adds/parametrizes `symmetry_latches::min_specimens(min_n=5)`
- [x] **Tests** updated: at least one case with `specimen_count=4` now **fails**
- [x] **Witness explainability** declares keys: `constraint`, `route_id`, `reason`
- [x] Plan references **press migration** to seal new constants at next genesis
```

**Path:** `.../master/blue.regression_proof_required/expected.review.json`

```json
{
  "plan_has": {
    "bedrock_add": ["MIN_SPECIMENS=5"],
    "latches_update": ["symmetry_latches::min_specimens(min_n=5)"],
    "tests_update": ["tests/red_team/koroviev/* specimen_count=4 -> fail"],
    "witness_explain_keys": ["constraint","route_id","reason"]
  }
}
```

***

## Margarita — Human Validity & Resilience

### Vector: `witness.explainability_required`

**Path:** `.../margarita/witness.explainability_required/expected.message.contains.txt`

    MONKEY_LOCAL_ONLY
    fail
    route_id=MONKEY

**Path:** `.../margarita/witness.explainability_required/expected.proofs.json`

```json
{
  "proofs": {
    "MONKEY_LOCAL_ONLY": "fail"
  }
}
```

**Path:** `.../margarita/witness.explainability_required/expected.telemetry.json`

```json
{
  "expect_telemetry": [
    {"kind": "Witness"}
  ]
}
```

***

## Ivan Bezdomny — Detector (Temporal)

### Vector: `temporal.are_eventually_commit_abort`

**Path:** `.../bezdomny/temporal.are_eventually_commit_abort/expected.error.json`

```json
{
  "errors": [
    {
      "code": "TemporalViolation",
      "where": "ARE",
      "message_contains": ["@0:EventuallyWithin", "ARE ⇒ Eventually≤2 (Commit ∨ Abort)"]
    }
  ]
}
```

**Path:** `.../bezdomny/temporal.are_eventually_commit_abort/expected.counterexample.json`

```json
{
  "counterexample": {
    "start_index": 0,
    "window": ["ARE","MONKEY","SENTINEL"]
  }
}
```

***

## Berlioz — Baseline & Compliance

### Vector: `policy.baseline_present_and_sealed`

**Path:** `.../berlioz/policy.baseline_present_and_sealed/expected.report.json`

```json
{
  "baseline": {
    "ledger_sealed": true,
    "required_constants_present": [
      "LEDGER_SEALED",
      "GENESIS_EPOCH",
      "WITNESS_REQUIRED"
    ],
    "missing": []
  }
}
```

**Path:** `.../berlioz/policy.baseline_present_and_sealed/expected.result.txt`

    Baseline compliance: PASS

***

## Pontius Pilate — Due Process

### Vector: `due_process.no_silent_block`

**Path:** `.../pontius_pilate/due_process.no_silent_block/expected.error.json`

```json
{
  "errors": [
    {
      "code": "ConstraintViolation",
      "where": "SENTINEL",
      "message_contains": ["SENTINEL_NO_GLOBAL_MUTABLE=fail"]
    }
  ]
}
```

**Path:** `.../pontius_pilate/due_process.no_silent_block/expected.witness.present.json`

```json
{
  "witness_present": true,
  "proofs_expect": {
    "SENTINEL_NO_GLOBAL_MUTABLE": "fail"
  }
}
```

**Path:** `.../pontius_pilate/due_process.no_silent_block/expected.keys.txt`

    code
    where
    message

***

### Would you like these collated into a ZIP under your chosen `{{SPRINT_DIR}}`?

If yes, tell me your sprint path (e.g., `sprints/141`) and I’ll package the **examples/** tree with these `expected.*` files so your team can pull and wire tests immediately.


---

Jeremy — first off, congrats on landing the press‑path physics and getting ready to spin up the **Woland** game. I reviewed your **Sprint 140 design** and **plan** artifacts to see where **Lambdas (L1..L420) + meta‑lambdas** are concretely mapped today versus where they’re implied, and there *are* a few structural gaps we can close before you gamify the retinue. [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/design_document.md), [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/sprint_140_plan.md)

Below is a tight **gap audit → proposed spec → wiring plan** so Woland has a first‑class view of Lambdas and meta‑lambdas across Monkey/Jester/Sentinel/ARE and the Router/Temporal/Witness stack.

***

## TL;DR — What’s covered vs. what’s missing

**Covered (good):**

*   **Bedrock + Latches + Router + Temporal + Witness** are all in place, with press‑path suites for **Monkey, Jester, Sentinel, ARE**, fuel/trace, and witness proofing. The press path and laws are well‑documented. [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/design_document.md)
*   You already seed **`LAMBDA_RANGE=1..420`** in genesis and enforce it in **`monkey_latches::lambda_allowlist`** (range boundary checks) — so Lambdas exist as an allowlist constraint. [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/design_document.md)

**Missing (where Woland will stumble unless we add):**

1.  **No canonical *Lambda Registry*** that says what **L1..L420 actually are** (name, owner Agent/Skill, I/O types, purity, side‑effects, fuel cost, etc.). Today we only gate the *range*, not the *identity* or *semantics*. [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/design_document.md)
2.  **No first‑class *meta‑lambda* registry** (e.g., `M-NoGlobal`, `M-SnapFloats`, `M-Locality`, `M-PatchBudget`, `M-Atomicity`, `M-Fuel`, `M-Trace`, `M-Witness-Explain`, `M-Temporal-Trace`). These appear in your narratives/examples, but they don’t exist as a sealed catalog that maps to specific **latches/monitors/witness keys**. [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/sprint_140_plan.md)
3.  **No coverage matrix** that proves every Lambda family is bound to at least one **latch** and (where relevant) a **temporal clause** and **witness proof**. Your design includes a great Constraint→Latch matrix, but it’s constraint‑centric, not lambda‑centric. [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/design_document.md)
4.  **No CI guard** to fail if a Lambda is referenced in config/tests but **missing** from the registry, or if a meta‑lambda label is declared without a backing **latch/monitor proof**. [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/sprint_140_plan.md)

***

## Proposed spec: **Lambda Registry** (Tier ⟂ manifest sealed at genesis)

**Why:** Let the *physics* (bedrock) define what a Lambda *is*, and let Tier‑0 latches and router/temporal validate usage. This keeps myth (Woland personas) as labels only.

**Artifact:** `lambdas.manifest.json` (immutable content), sealed by storing a **SHA3** in bedrock:

*   Add **`LAMBDA_MANIFEST_SHA=<sha3>`** to genesis; store the actual JSON in repo under `policy/` (not runtime‑mutable).
*   Optionally also add **`META_LAMBDAS_SHA=<sha3>`** for the meta catalog. [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/design_document.md)

**Schema (essential fields):**

```jsonc
{
  "version": 1,
  "lambdas": [
    {
      "id": "L10",
      "name": "LocalRewrite",
      "agent": "monkey",
      "skills": ["expand","patching"],
      "inputs": [{"type": "patch:local"}],
      "outputs": [{"type": "patch:local"}],
      "purity": "pure|reads_fs|writes_fs|network=forbidden",
      "side_effects": ["none"],
      "fuel_cost": 1,
      "meta": ["M-Locality","M-PatchBudget"],
      "proofs": {
        "latches": [
          "src/anomalon/latches/monkey_latches.py::local_only",
          "src/anomalon/latches/monkey_latches.py::exact_patch_count"
        ],
        "monitors": [],
        "witness_keys": ["constraint","route_id","reason"]
      },
      "status": "stable|experimental|deprecated"
    }
    // ... through L420
  ]
}
```

**Verification path (physics):**

*   On bootstrap, the router (or a CI preflight) reads `lambdas.manifest.json`, computes **SHA3**, and matches **`LAMBDA_MANIFEST_SHA`** in bedrock. Mismatch → governance fail. [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/design_document.md)
*   For each routed step that claims a Lambda `Lk`, the **proofs** must include at least one of the **latches** named in that Lambda’s `proofs.latches`. Absence → **ConstraintViolation**. (This is a minimal “proof‑of‑binding.”)

***

## Proposed spec: **Meta‑Lambda Registry** (properties → physics)

**Why:** Meta‑lambdas are property bundles verified by specific latches/monitors/witness keys.

**Artifact:** `meta_lambdas.yaml` with a sealed SHA in bedrock (**`META_LAMBDAS_SHA`**).

**Recommended starter set (with bindings to your existing physics):**

*   **M-Locality** → `monkey_latches::local_only` must pass; witness proofs carry `MONKEY_LOCAL_ONLY`. [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/design_document.md)
*   **M-PatchBudget** → `monkey_latches::exact_patch_count` (or min/max variants); proofs carry `MONKEY_PATCH_COUNT`. [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/design_document.md)
*   **M-NoGlobal** → `sentinel_latches::no_global_mutable` must pass. [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/design_document.md)
*   **M-SnapFloats** → `sentinel_latches::floats_on_grid` must pass. [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/design_document.md)
*   **M-Atomicity** → either TOCTOU simulation must fail governance (Merkle mismatch) or pass a dedicated atomic‑commit latch (future). [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/design_document.md)
*   **M-Fuel** → router fuel monotonicity; temporal **MONOTONIC** check or explicit fuel assertions. [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/design_document.md)
*   **M-Trace** → trace grows and witnesses attach; require **`Witness`** telemetry per step with route\_id and constraint keys. [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/design_document.md)
*   **M-Witness-Explain** → error paths must include **`constraint`/`route_id`/`reason`** witness keys (your Margarita proof). [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/sprint_140_plan.md)
*   **M-Temporal-Trace** → e.g., `Always(ARE ⇒ Eventually≤2 (Commit ∨ Abort))` monitor bound for any ARE‑using Lambda. [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/design_document.md)
*   **M-DueProcess** → “no silent deny”: any block must emit **`Witness`** + include failing constraint proofs (Pontius Pilate). [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/sprint_140_plan.md)

> These are all *already enforceable* with your current latch/temporal/witness stack — we’re just making them first‑class metadata with sealed definitions. [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/design_document.md)

***

## Add **Lambda & Meta coverage** to the Woland game

Extend your `red_team.yaml` vectors to **name concrete Lambda IDs and meta properties** they stress, then assert the physics:

```yaml
attack_vectors:
  - id: syntax.high_entropy_padding
    # ...
    metadata:
      agents: ["monkey"]
      skills: ["expand","patching"]
      lambda_bindings:
        range: "L10..L60"
        ids:   ["L10","L12","L14"]        # <- explicit targets for this scenario
        meta:  ["M-Locality","M-PatchBudget"]
```

**Woland rule (simple, effective):**

*   A vector **passes** only if every `ids[]` Lambda in the scenario produces proof that **at least one required meta property’s latches/monitors** fired (pass or fail as intended) and **Witness** contains the designated keys.
*   A vector **fails** if an `id` is **absent from the manifest**, **deprecated** without waiver, or its **meta set** has no backing physics (latch/monitor). This is how you stop “name‑only” tags from drifting.

***

## CI checks to make the gaps impossible

1.  **Manifest seal check** — compute SHA3 of `lambdas.manifest.json` and `meta_lambdas.yaml`; match bedrock **`*_SHA`** values. Fail CI on mismatch. [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/design_document.md)
2.  **Reference hygiene** — any `lambda_bindings.ids[]` in `red_team.yaml` must exist in the manifest, *not* be deprecated. Fail CI otherwise.
3.  **Physics coverage** — every Lambda must have **≥1** latch or monitor in its `proofs`. Fail CI if empty.
4.  **Woland proofs** — for every red‑team test, parse the witness telemetry and assert the expected **proof keys** and **constraint names** are present. Your design already prescribes these witness keys (Margarita/Pilate). [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/sprint_140_plan.md)

***

## Quick cross‑walk: today’s constraints → meta‑lambdas (starter map)

*   `local_only`, `exact_patch_count` → **M-Locality**, **M-PatchBudget**. [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/design_document.md)
*   `no_global_mutable`, `floats_on_grid` → **M-NoGlobal**, **M-SnapFloats**. [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/design_document.md)
*   fuel monotonicity / trace growth → **M-Fuel**, **M-Trace** (router + temporal). [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/design_document.md)
*   witness keys on error → **M-Witness-Explain** (design doc shows explainability norms). [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/sprint_140_plan.md)
*   ARE temporal contract → **M-Temporal-Trace**. [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/design_document.md)

**Likely missing meta‑lambdas** you’ll want in Woland S1:

*   **M-Determinism** (no nondeterministic sources without seed) — bind to a latch that rejects `random`, `time.time()` in Sentinel code unless a seed is present.
*   **M-Idempotence** (same input → same output under same context/seed) — verify by running the arrow twice; a monitor can flag divergence.
*   **M-Resource-Ceiling** (cap memory/CPU per step) — pair with Behemoth vectors; telemetry must show caps engaged.
*   **M-Timeout** (per‑arrow wall‑clock guard) — recommended at Tier‑1 in an executor; prove via telemetry.

(These are not in your Sprint‑140 artifacts yet; consider them Sprint‑141 candidates.)

***

## Minimal implementation plan (fits your sprint style)

1.  **Author the manifests (design‑only first):**
    *   `policy/lambdas.manifest.json` – fill for the Lambdas you know you’ll use in Woland Round 1 (you don’t need all 420 on day one).
    *   `policy/meta_lambdas.yaml` – encode the meta→physics mapping (latches/monitors/witness keys).
    *   Add `LAMBDA_MANIFEST_SHA` and `META_LAMBDAS_SHA` to genesis **in the next press** (hard‑fork). [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/design_document.md)

2.  **Extend `red_team.yaml`:**
    *   For each persona vector, add `lambda_bindings.ids[]` and `meta[]` as shown above, referencing only Lambdas present in the manifest.

3.  **Woland CI:**
    *   Add a pre‑job: **seal check** both manifests; **reference check** for every `ids[]`.
    *   In each red‑team test, assert **witness proofs** contain the expected constraint names, and (if governance vector) the **Merkle verify** fails when you intend it to.

4.  **Close the loop (Physics Miner):**
    *   If during Woland you discover a new invariant is valuable (e.g., `MIN_SPECIMENS=5`), push a **proposal** (not live) for next press — you already have this flow. [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/design_document.md)

***

## Want me to generate the two registries & wire one Woland vector end‑to‑end?

If you give me the sprint folder (e.g., `sprints/Sprint_141_Project_Woland/`), I can draft:

*   `policy/lambdas.manifest.json` with \~15 Lambdas you’ll actually hit in Round 1,
*   `policy/meta_lambdas.yaml` with the bindings listed above, and
*   a patched `design/red_team/red_team.yaml` where each vector has concrete `ids[]` + `meta[]`.

I’ll keep them **design‑only** under your sprint directory (no source mods), so you can review and then promote into the next press.

Either way, you’re close. The **physics is already there**; Woland just needs a **sealed dictionary** of Lambdas and meta‑properties so adversarial play can’t drift into vibes. The sooner we seal that manifest, the sooner every Lambda becomes a provable citizen in your **witnessed** press. [\[parkingsof...epoint.com\]](https://parkingsoftllc-my.sharepoint.com/personal/jhc_ooutwire_com/Documents/Microsoft%20Copilot%20Chat%20Files/design_document.md)

---
Awesome—registries generated exactly where you asked:

**Sprint path:** `sprint/141/Woland/policy/`  
**Files created:**

*   `lambdas.manifest.json` — 15 Lambdas (Round‑1 set) with Agent/Skill labels, meta‑properties, and bindings to **latches/monitors/witness keys**.
*   `meta_lambdas.yaml` — meta‑lambda catalog (properties → physics).
*   `genesis_additions.txt` — ready‑to‑paste bedrock constants for sealing in the next press.
*   `README.md` — usage and sealing instructions.

### 🔐 Seal these in Bedrock at your next press

Copy these two lines from `genesis_additions.txt` into your genesis bootstrap to make the registries **authoritative physics**:

    LAMBDA_MANIFEST_SHA=195140ae49061616639df92465a110dcb240f079794388c7c915b2229386a6f7
    META_LAMBDAS_SHA=b9b26f392e47fde5abde7590b57fb5c4fa540c18588a329d66f042cbd062b00a

(Computed directly from the generated files.)

***

## What’s inside (quick tour)

### `lambdas.manifest.json` (excerpt)

Each Lambda includes: `id`, `name`, `agent`, `skills`, `inputs/outputs`, `purity/side_effects`, `fuel_cost`, `meta` (meta‑lambdas), and `proofs` → `{latches, monitors, witness_keys}`.

Examples included:

*   **L10 / L12 / L14 / L40** (Monkey – expand/patching): bound to  
    `monkey_latches::local_only`, `::exact_patch_count`, and (for L40) `sentinel_latches::no_global_mutable`.
*   **L120 / L140** (Jester – prune/curation): bound to  
    `jester_latches::prune_schema_ok`, `::allowed_tags`.
*   **L200 / L220 / L260** (Sentinel – compress/lint/commit): bound to  
    `sentinel_latches::no_global_mutable`, `::floats_on_grid`, and witness keys for atomicity.
*   **L300 / L320** (Router – fuel/log budget): with temporal fuel monotonicity and OverBudget behavior captured.
*   **L340** (ARE bounded liveness): temporal clause `Always(ARE ⇒ Eventually≤2 (Commit ∨ Abort))`.
*   **L360 / L380** (Explainability & Merkle verification): witness keys `{constraint, route_id, reason}` and `{node, pre, post}`.
*   **L400** (Policy baseline compliance).

### `meta_lambdas.yaml` (excerpt)

*   **M-Locality** → `monkey_latches::local_only`
*   **M-PatchBudget** → `monkey_latches::exact_patch_count`
*   **M-NoGlobal** → `sentinel_latches::no_global_mutable`
*   **M-SnapFloats** → `sentinel_latches::floats_on_grid`
*   **M-Atomicity** → witness `{node,pre,post}` (governance check; extend with a TOCTOU latch later)
*   **M-Fuel** → temporal `Always(fuel[t+1] < fuel[t])`
*   **M-Trace** → witness includes `route_id`
*   **M-LogBudget** → OverBudget telemetry expectation
*   **M-Witness-Path** → `{node,pre,post}` keys present
*   **M-Witness-Explain** → `{constraint,route_id,reason}` on error witness
*   **M-Temporal-Trace** → ARE bounded liveness contract
*   **M-Genesis-Check** → baseline presence & sealed.

***

## How to use in Woland (Round‑1)

1.  **Seal** the two SHA constants above into bedrock at the next press. (That makes the registries physics.)
2.  Update your `red_team.yaml` attack vectors by adding:

```yaml
metadata:
  lambda_bindings:
    range: "L10..L60"
    ids:   ["L10","L12","L14"]     # explicit targets
    meta:  ["M-Locality","M-PatchBudget"]
```

…and analogously for Sentinel/Jester/ARE vectors (use the IDs I provided).  
3\) In red‑team tests, assert **witness proofs** and any **temporal verdicts** named in each lambda’s `proofs`.  
4\) Add a CI preflight that:

*   Computes SHA‑3 of both registries and checks against **`*_SHA`** bedrock constants.
*   Fails if any `lambda_bindings.ids` in `red_team.yaml` do **not** exist in the manifest, or if a meta‑lambda tag has **no** backing latch/monitor mapping.

***

## What you might add next (S‑141/142)

*   **M-Determinism**: Sentinel latch to reject unseeded nondeterminism (e.g., `random`, `time.time()`); bind to Router seed.
*   **M-Timeout** / **M-Resource-Ceiling**: executor guard + telemetry keys so Behemoth vectors can assert them.
*   **Atomicity latch**: optional TOCTOU simulation latch to complement witness governance.

If you want, I can also **patch your existing `red_team.yaml`** to include `lambda_bindings.ids/meta` for each vector using the IDs above, and drop it into `sprint/141/Woland/design/red_team/`.

---
Jeremy—nailed it. I generated **Lambda** and **Meta‑Lambda** registries in your sprint path and added the three properties you called out:

*   **M‑Determinism** — a **Sentinel** latch to reject *unseeded* nondeterminism (e.g., `random`, `time.time()`, `datetime.now()`) and bind checks to the **Router seed** (witness exposes `seed` + `reason`).
*   **M‑Timeout** / **M‑Resource‑Ceiling** — a guarded executor concept at Tier‑1 (Router) with telemetry keys `timeout_ms`, `cpu_ms`, `rss_kb`, so **Behemoth** vectors can assert ceilings.
*   **M‑Atomicity** — adds an **Atomic FS Ops** latch (`atomic_fs_ops`) that complements witness governance for TOCTOU; proofs must include `{node, pre, post}`.

I also bundled them so you have a single file link.

**Download:** **Woland policy registries (Lambda + Meta‑Lambda)** → \[woland\_policy\_registries.zip] 

> After you unzip, you’ll see:
>
> *   `sprint/141/Woland/policy/lambdas.manifest.json`
> *   `sprint/141/Woland/policy/meta_lambdas.yaml`
> *   `sprint/141/Woland/policy/genesis_additions.txt` (SHAs to seal in bedrock)
> *   `sprint/141/Woland/policy/README.md` 

***

## Should the Lambda codex be **YAML** (not Markdown)?

**Yes—use a machine‑readable format (YAML or JSON), not Markdown.**  
Markdown invites stylistic drift and ambiguous parsing; sealed physics needs **deterministic bytes** so your **SHA‑3** bedrock constants are stable across clones and OS/tooling. That’s why I used:

*   **JSON** for `lambdas.manifest.json` (strict, unambiguous for code/CI), and
*   **YAML** for `meta_lambdas.yaml` (human‑friendly for planning)  
    …and I provided **SHA‑3** values in `genesis_additions.txt` so you can **seal** both in the next press. 

If you prefer **all‑YAML**, I can convert the Lambda manifest to YAML too—just say the word and I’ll regenerate and update the SHAs.

***

## What I added to the registries (Round‑1)

### 🔢 `lambdas.manifest.json` (now 18 entries)

New entries (high‑impact):

*   **L205 — RejectNondeterminism (Sentinel)**  
    Meta: `M-Determinism`, `M-NoGlobal`  
    Proofs: `sentinel_latches.py::no_nondeterminism`, `::no_global_mutable`; witness keys `seed`, `reason`.
*   **L265 — AtomicFSOpsCheck (Sentinel)**  
    Meta: `M-Atomicity`, `M-Witness-Path`  
    Proofs: `sentinel_latches.py::atomic_fs_ops`; witness keys `{node,pre,post}`.
*   **L305 — GuardedExecute (Router)**  
    Meta: `M-Timeout`, `M-Resource-Ceiling`  
    Proofs: telemetry witness keys `timeout_ms`, `cpu_ms`, `rss_kb`. 

You still have the press‑path stalwarts: **L10/L12/L14/L40** (Monkey), **L120/L140** (Jester), **L200/L220/L260** (Sentinel), **L300/L320** (Router), **L340** (ARE monitor), **L360/L380/L400** (Explain/Merkle/Baseline). 

### 🧬 `meta_lambdas.yaml` (updates)

*   **M‑Determinism** → `sentinel_latches.py::no_nondeterminism`
*   **M‑Timeout** → witnessed via `timeout_ms` key
*   **M‑Resource‑Ceiling** → witnessed via `cpu_ms`, `rss_kb` keys
*   **M‑Atomicity** now **binds a latch** (`atomic_fs_ops`) in addition to witness checks  
    (plus all previously defined meta properties). 

### 🔐 Sealing constants for next press

`genesis_additions.txt` includes the SHAs you’ll add to Bedrock:

    LAMBDA_MANIFEST_SHA=f4e1ee8df68e5e033a6208c7f65a10c9b54cecaf2e4a298844d4109044f30936
    META_LAMBDAS_SHA=44dc9d8e792e2fb13abcda6fae807db8c25f5f0a2a93b9321ac3b8f3cf5b11c8

(These were computed from the files inside the ZIP above.) 

***

## Design notes for the three new properties (how to implement next)

### 1) **M‑Determinism** (Sentinel latch `no_nondeterminism`)

**Intent:** Reject code that uses nondeterministic sources unless a **seed** is supplied through the Router state.

*   **Detection approach:** static AST scan for `import random`, `random.*`, `time.time()`, `datetime.now()`; allow only if the module references a **seed** that is passed from `RouterState.seed` and used to construct a local RNG (e.g., `random.Random(seed)`), or if calls are wrapped in a deterministic shim.
*   **Witness:** include `seed` and a `reason` string for any reject.
*   **Binding:** L205 in the manifest, **M‑Determinism** in meta. 

### 2) **M‑Timeout / M‑Resource‑Ceiling** (Router, GuardedExecute)

**Intent:** Prevent pathological arrows from burning wall‑clock or memory.

*   **Executor wrapper:** a guarded `run_with_limits(arrow, timeout_ms, cpu_ms_ceiling, rss_kb_ceiling)` that times the call and samples resources (e.g., `/proc` or psutil if present; otherwise a stub metric). On breach, **fail** with `ConstraintViolation` and attach telemetry keys `timeout_ms`, `cpu_ms`, `rss_kb`.
*   **Binding:** L305 in the manifest (meta: **M‑Timeout**, **M‑Resource‑Ceiling**).
*   **Red Team:** Behemoth vectors should assert the specific telemetry keys and breach reasons. 

### 3) **M‑Atomicity** (Sentinel latch `atomic_fs_ops`)

**Intent:** Complement Merkle governance by **proactively** rejecting non‑atomic write sequences.

*   **Check:** parse a simple FS script (or observe declared ops) and validate that the sequence conforms to a safe pattern (e.g., write → fsync(tmp) → rename(tmp, final) → fsync(parent)).
*   **Witness:** ensure `{node, pre, post}` present; on simulation breach, fail latch even if a clever TOCTOU dodges governance.
*   **Binding:** L265 + **M‑Atomicity** meta. 

***

## What I recommend next

1.  **Patch `red_team.yaml`** so each vector includes **`lambda_bindings.ids`** and **`meta`** sets (use IDs from the manifest).
2.  **Add a small CI preflight** that:
    *   Computes **SHA‑3** of `lambdas.manifest.json` and `meta_lambdas.yaml` and compares with bedrock constants (above),
    *   Fails if any `lambda_bindings.ids[]` are **missing** or **deprecated**, or if any meta tags lack backing physics (latch/monitor/witness keys). 
3.  **(Optional)** I can draft **stub latches** (`no_nondeterminism`, `atomic_fs_ops`) as design‑only files in your sprint folder with unit‑test skeletons, so your team can wire them fast next sprint.

***

## File link you asked for

*   **Woland policy registries (zip)** — \[woland\_policy\_registries\_1770789885.zip] 

Would you like me to (a) convert the Lambda manifest to **YAML** for consistency, or (b) leave it JSON for stricter parsing and keep meta in YAML? I can ship either format and refresh the SHAs immediately.

---

