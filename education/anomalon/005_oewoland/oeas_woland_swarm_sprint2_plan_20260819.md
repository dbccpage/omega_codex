# OEAS Sprint 2 — Larger-Cast Woland Swarm: Run It, Capture Everything

**Doc id:** `OEAS-WOLAND-SPRINT2-PLAN-v0.1`
**Status:** `DESIGN_CANDIDATE / PROPOSED` (implementation-ready; not a promotion)
**Date:** 2026-08-19
**AuthorityEffect:** `None`
**Prepared for:** Gemini implementation → human review → PR merge
**Division of labour:** design authored here; implementation by Gemini; review + merge by the human operator.

> Interface-level plan for **Sprint 2**. `AuthorityEffect: None` — candidate contracts only,
> no certification/promotion. `LocalGreen` never implies `GlobalGreen`.

---

## 0. Purpose in one paragraph

Make the **larger-cast Woland Swarm actually run** on the Sprint-1 OEAS base class, driven
**turn-by-turn by Antigravity as the LLM (zero API cost)**, triggered by `/omega-ag-workflow <prompt>`,
and **capture everything losslessly**. The swarm exists to **expose bullshit** — it is a mirror, not an
answer-optimizer. **Wrong answers are the gold; the right answer is luck.** The product is the complete
adversarial transcript — every prompt, mutation, response, failed argument, hallucination, and killed
candidate — because that corpus is what later feeds convergence toward one cohomological method. The run
shape revives the v0 **7-Act Universal Narrative**; the verdict is a byproduct.

---

## 1. Design tenets (bind all decisions)

1. **Expose bullshit.** Woland is a mirror on weak claims (Bulgakov's anti-sycophancy). Every device earns its place by breaking bullshit.
2. **Wrong answers are gold; total loss-less capture is the product.** Keep the original prompt, every mutation, every LLM turn, every failed critique round, every hallucination, every dead candidate — verbatim, content-addressed, never summarized away.
3. **Adversarial depth over quick collapse.** Multi-candidate × multi-round attack *manufactures* failures worth keeping. A symbol-game that prunes too fast, or a Fable-style success-optimizer, throws away the gold.
4. **Front-door re-entry, not mass parallelism.** A wrong answer + its trace re-enters as a new carrier (CODA Ω₀₀₀ / v0 antibodies + guided mutation). We iterate; we do not spin up 300 agents.
5. **Converge, don't special-case.** Collect data across many bouts → learn the best management → slowly converge on one cohomological method applied regardless of problem set. QM + geometry/topology later.
6. **Seams only for heavy math (Sprint-1 rule holds).** SBE drift detection, the real cohomological valuator, and motif-driven operator synthesis ship as trivial defaults behind ports; real math drops in later.

---

## 2. Scope

**IN (Sprint 2):**

1. Rewrite `run_swarm` into the **7-Act bout** that walks a scene, fills every seat, runs multi-candidate → multi-round adversarial critique → disjoint gates → terminal → healing → re-entry.
2. **Council-YAML-driven larger-cast profile** (retinue = seats with `E_*` operators; techne skills = side-character asides).
3. **Agent-turn seat ModelPort** (Antigravity fills each seat via the `swarm_api` machine-block; API-ready port for OpenRouter/Gemini later).
4. **Loss-less capture**: four streams + **cemetery** (dead findings + cause-of-death) + **antibody store** + **prompt genealogy**, all under `_intelligence/`.
5. **Turn-stepper CLI / composition-root**, and **replace `.agents/workflows/omega-ag-workflow.md`** with the larger-cast driver (4-host mirrored).
6. **Acceptance demo**: `add two integers` provokes and captures a rich adversarial argument (typing / x86 / compilers), losslessly.

**OUT (Sprint 3+):** real SBE Bloch-drift detection; the real cohomological valuator; motif-mining operator synthesis; the live API (OpenRouter/Gemini) transport; the fermion-sign-problem run; `symbol_game` move (still Track A).

---

## 3. The run shape — the 7-Act Universal Narrative on the base class

Revived from the v0.0.1 run transcripts (`courage/.intelligence/.narratives/.archive/uns_*.md`). Each Act names the base-class primitive that carries it and the stream it writes. **The UNS novella *is* the 7-Act narrative.**

| Act | v0 role | What it does | Base-class primitive | Emits |
| --- | --- | --- | --- | --- |
| **I. Catalyst & Perception** | perceive() + QUIP | Measure the incoming prompt (entropy/coherence/decidability/hostility); **load antibodies from compost history**; decompose into a reasoning DAG of local sections. | `WorkPacketV1` + `EvaluatorEpochV1` (frozen probes/weights) + antibody loader (§7) | UTS (COMM/PROCESS), DDA `C` (context exposure) |
| **II. Retinue Debate** | Begemot ×N + Koroviev | **N candidates (default 3)** → cheap **NO-CODE / compile gate** → **multi-round adversarial critique** (counterexample-driven, rigor score) up to **3 rounds/candidate, cap 10**. | `CandidateProposalV1` ×N; `ChallengeV1(challenge_kind∈{LOGIC,COUNTERMODEL,PROVENANCE,SECURITY,TEST,OWNERSHIP,REPLAY})` per round | UTS (COMM), DDA `R`/`M`, **cemetery** for killed candidates |
| **III. Epistemic Sieve** | Woland | Ratify/reject each critique; when valid, **synthesize a corrected artifact**; track a **purity trajectory** (SBE density matrix) as the "structure built" signal. | `adjudicate_woland_scene(...)` fold → one `AgentResultV1`; `ValuatorPort` (purity/H¹/H²) | UTS, DDA `E`/`Λ` (repair/lift) |
| **IV. Sandbox** | Margarita | **Static/safety audit orthogonal to correctness** (unsafe blocks, non-termination, exfiltration, obfuscation) → PASS/REJECT. | a CRITIC/TESTER seat (`challenge_kind=SECURITY`) | UTS, DDA `M` on reject |
| **V. Terminal Verdict** | Master | One terminal verdict over all candidates: **`COMPOSTED` / `PROMOTED` / `CRYSTALLIZED`**, with an explicit `failure_modes[]`. Multi-factor (epistemic_value **and** quality **and** compile), not one scalar. | `select_woland_candidate` → `CandidateSelectionProposalV1`; `SwarmRunReceiptV1.selection_proposal` | UTS, DDA `T` (terminalization) |
| **VI. Intern's Report** | Intern | Data-pipeline integrity audit + **failure-pattern accumulation** (`3× failures → ANTIBODY READY`). | pure audit over the emitted streams | UTS (PROCESS), antibody store (§7) |
| **VII. Crystallization / Re-entry** | Abadonna | On success: propose a Tower address **gated behind an explicit `--auto-promote` flag** (promotion ≠ consecration). On near-miss: **guided-mutation re-entry** — emit `structural_deficiencies` + `concrete_fixes` + `next_run_guidance`, record parent→child in **genealogy**, re-enter the front door. | front-door re-entry edge (§6); `SwarmRunReceiptV1` | UNS (the sealed novella), genealogy, DDA `D`/`I` |

**Consecration gate (distinct from the terminal verdict).** Multi-turn OPEN/LOCKED numeric checks (purity ≥ 0.85, `H¹ = 0`, entropy ≤ 1.0, top-2 concentration ≥ 80%, non-trivial code, docs) with a deferred Woland veto. **"Promoted ≠ consecrated"** — the swarm proposes; a separate human-flagged step commits. This is the v0 ancestor of the house human-promotion firewall; keep it, `AuthorityEffect: None`.

---

## 4. The larger cast (council-YAML-driven)

The base-class Woland profile today is a reduced engineering variant. Sprint 2 makes the profile **read the council YAMLs** so the full cast is **data, not code** (the arena already does this):

- Source: `omega_engine_governance/anomalon_councils/the_master_and_margarita/wolands_retinue.yaml` (22 characters, each with `cognitive_operator` `E_*` + `residual_sort`; `swarm_order` `hella→begemot→koroviev→woland→master→bezdomny`; `max_critique_rounds: 10`) + `scenes.yaml` (10 scenes with operator-algebra `multicategory_term`s).
- **Retinue = adversarial seats.** Add an optional `cognitive_operator: str` to `SeatRequirementV1` (prompt framing only; no new semantics). Map each character → `SeatRequirementV1(trust_domain, required_operations=(skill_id,), required_colours, cognitive_operator)`.
- **Techne specialists = side-character asides.** python-dev, antipattern-scanner, soviet-inspector, soviet-builder (the existing engineering-profile bindings) become the **`SkillPort` aside registry** — "passers-by in the city" cast into a scene when a residual calls for domain expertise.
- **Cast reconciliation (v0):** the *operational* v0.0.1 cast is **Begemot** (generator), **Koroviev** (critique), **Woland** (sieve), **Margarita** (sandbox), **Master** (verdict), **Abadonna** (crystallization), **Intern** (audit). Bind the council characters onto these seven functional roles; the richer v0.0.0 per-role contracts (Jester/Ω-pruner, Yeshua truth-witness, Hella dedup-gate) inform the seat prompts.

Adversarial-device placement follows `scenes.yaml`: **nocebo** = Koroviev (`variety_seance`, `griboedov_massolit`, `nikanor_bosoy`), **placebo** = Margarita (`manuscripts_dont_burn`, `satans_great_ball`), **surprise** = Begemot nine-dot (`griboedov_massolit`), **gauge-break** = Polina (`kitchen_of_sadovaya_50`), **Pilate capricious authority** (`yershalaim_balcony_trial`: authority outcome ≠ truth value).

---

## 5. Bout topology (Act II, the adversarial core)

Defaults (confirmed): **3 candidates × up to 3 critique rounds/candidate, hard cap 10** (council `max_critique_rounds`), per-scene configurable.

1. **Fan-out.** Begemot emits N=3 candidates via N seat turns (`CandidateProposalV1` each; the seat prompt demands *diversity*, and on `add two integers` demands the model *argue* — typing, machine model, compiler, overflow — not just return `a+b`).
2. **Cheap gates first.** `NO-CODE`/empty and a compile/parse gate filter candidates before spending adversary budget (v0 technique #2).
3. **Counterexample-driven critique.** Each surviving candidate is attacked up to 3 rounds; a critic **must construct a witness** (`ChallengeV1.evidence_refs` non-empty; an opinion without a counterexample is unconstructible — mirror the arena's `Finding` rule) and assign a rigor score. Loop stops on 2 dry rounds or the cap of 10.
4. **Disjoint gates (do not collapse).** Correctness (Koroviev, `challenge_kind∈{LOGIC,COUNTERMODEL,TEST}`) ⟂ safety (Margarita, `SECURITY`) ⟂ quality (Master verdict). Four-axis separation.
5. **Fold + advance.** `adjudicate_woland_scene(seat_results)` → one `AgentResultV1(status, residual_codes)`; `scheduler.advance` fires scene transitions on the merged status/residual.

**`run_swarm` gap to close (from review):** today it calls `model.propose(initial_packet)` once per circuit as a lone PRODUCER and ignores `scene.required_seat_ids`; `ChallengeV1` / `adjudicate_woland_scene` / `select_woland_candidate` exist but are unwired. Rewrite the loop to: look up `current_scene`; for each `seat_id in scene.required_seat_ids` obtain a `WolandSeatResultV1` via a **seat-aware turn**; fold; advance; at the gate assemble `CandidateProductivityAssessmentV1`s and `select_woland_candidate`; at seal emit the receipt + genealogy.

---

## 6. Ports and the front-door re-entry

- **Agent-turn seat `ModelPort` (Antigravity now; API-ready).** Generalize `ModelPortV1.propose(packet, context_bytes)` to a per-`(scene_id, seat_id)` turn that can return PRODUCER (`CandidateProposalV1`), CRITIC (`ChallengeV1`), TESTER/EVALUATOR/SELECTOR results — either a new `SeatPortV1` or widen the return. Turn contract = `swarm_api`: `compile_prompt`/`create_turn` → Antigravity fills a ` ```machine ``` ` block → `parse_machine_block` + `validate_reply_residual` (`AUTHORITY_EFFECT` must equal `"None"`; `RESIDUAL_COLOUR∈{Open,Closed,Exact}`; `Exact` without dual-witness downgrades to `Open`). Required fields `DEFAULT_REQUIRED_REPLY_FIELDS`. **Two adapters behind one port:** `AntigravityAgentTurnAdapter` (used now, no sockets) and an `OearsApiTurnAdapter` **scaffold** (OpenRouter/Gemini, off by default — the future live channel).
- **`SkillPort` asides.** `invoke_aside(skill_id, context_bytes)` casts a techne specialist into a scene, fired by residual type; detect-only, never self-admits.
- **`ValuatorPort` (purity/cohomology, trivial default).** Shaped for the v0 residual classes — `H¹ semantic detachment`, `H² formal bound violation`, `H¹=0` = cleared — and a rising SBE-purity trajectory; ship a trivial valuator now, real cohomological engine later.
- **`ContinuationPort` (Prime-002 seam).** Permissive default; budget bound `#ops ≤ ⌊B/δ⌋` and the 10-round cap.

**Front-door re-entry (first-class edge, not a retry):** a `COMPOSTED`/near-miss terminal + its DDA trace produces `next_run_guidance` + `structural_deficiencies` + `concrete_fixes`; these become **antibodies** (hard constraints loaded at Act I of the next run once a failure recurs `3×`) and a new `WorkPacketV1` whose parent is recorded in **`prompt_genealogy`**. This is the v0 immune system; it is *the* self-improvement loop.

---

## 7. Loss-less capture (the whole point)

Everything lands under `_intelligence/`, content-addressed (`payload_sha256`), privacy-classed (public/internal/redacted) per the Intelligence-Spine doctrine. **Nothing decision-relevant is summarized away.**

| Store | Content | Stream / path |
| --- | --- | --- |
| **UTS** | the complete transcript: original prompt, every mutation, every seat turn (prompt **and** reply payloads), every failed round, every hallucination | superset jsonl (`crates/runtime/universal_trace.py`) |
| **UNS** | the sealed **7-Act novella** (human-readable, some math) | md (`crates/runtime/universal_narrative.py`) |
| **DDA** | obstruction/structure actions only (`{E,R,C,I,Λ,D,M,T}`) | pure jsonl (`crates/discrete_deformation_algebra`) |
| **Symbol-Game** | packet projection (`PacketEnvelopeV2`) — wire the currently-unexercised path | jsonl |
| **Cemetery** | **every dead finding / killed candidate + cause-of-death** (revive v0 `.headstone.json`) — the gold seam | `_intelligence/_woland/cemetery/` |
| **Antibodies** | recurring failures compost into hard constraints (`3× → ANTIBODY READY`) | antibody store |
| **Genealogy** | parent→child run lineage of re-entries | `prompt_genealogy.jsonl` |

No-loss is fitness-tested: a state-changing circuit that emits no IE fails the run; a killed candidate with no headstone fails the run.

---

## 8. Trigger, CLI, and workflow replacement

- **Turn-stepper CLI / composition-root** (the deferred OEOS neutral host): `begin --profile woland --objective "<prompt>"` → state-id + first compiled seat prompt; `submit-turn --state <id> --reply <file>` → advance one turn, emit next prompt or terminal. State persists in `_intelligence/` (OEOS CAS). Binds `SwarmRuntimeV1` (agent-turn Model, `crates/runtime`+DDA emitters, deterministic scheduler, trivial valuator/continuation).
- **Replace `.agents/workflows/omega-ag-workflow.md`** with the larger-cast driver: `/omega-ag-workflow <prompt>` → Antigravity drives the stepper loop (begin → for each seat turn, the agent produces the `machine`-block reply → submit → repeat through the 7 Acts → seal → collect streams). 4-host mirror the change (`.agents` canon → `.claude`/`.codex`/`.grok`; Gemini stays off the mirror roster). De-lint per the skill's own `RULE_MARKDOWN_DELINTING_001`.

---

## 9. Colour-vocabulary reconciliation

Three unrelated namespaces must be projected explicitly (define in a small pure module + test):

1. `swarm_api` reply `RESIDUAL_COLOUR` ∈ `{Open, Closed, Exact}` (the turn contract).
2. OEAS seat capability colours ∈ `{Audit, Receipt, State, Code, Ledger}` (`WolandSeatBindingV1.required_colours`).
3. Council `residual_sort` ∈ `{isolation_residual, gauge_break_residual, exactness_witness_residual, …}`.

Define: reply `RESIDUAL_COLOUR` + council `residual_sort` → `AgentResultV1.residual_codes` (the identifiers that gate `SceneTransitionV1`). Seat colours stay a *capability* check, orthogonal to residuals.

---

## 10. Acceptance criteria & the test ladder

**Smoke test (the graduation gate for Sprint 2): `write a Python function that adds two integers`.** PASS = the swarm **generates and losslessly captures a rich, multi-topic adversarial argument** (typing, x86, compiler behaviour, overflow, coercion) across ≥2 candidates and ≥2 critique rounds, with killed candidates in the cemetery and a sealed 7-Act UNS — **not** merely that it returns `a + b`. The depth-on-a-trivial-prompt is the proof.

**North star (Sprint 3+): the fermion sign problem** — the real target where the failure corpus becomes seriously valuable.

**Engineering tests:**

1. Architecture-boundary AST test still green (OEAS imports only kernel+stdlib; application imports no adapters/engine crates).
2. Multi-seat bout: a scripted run fills all `scene.required_seat_ids`, builds `ChallengeV1`s, folds via `adjudicate_woland_scene`, selects via `select_woland_candidate`.
3. Multi-candidate × multi-round: 3 candidates, ≥1 killed with a headstone; loop honors 2-dry-round stop and the cap of 10.
4. No-loss: a circuit emitting zero IEs fails; a killed candidate with no cause-of-death fails.
5. DDA purity holds on real agent output.
6. Front-door re-entry: a `COMPOSTED` near-miss produces `next_run_guidance`, records genealogy, and (after `3×`) loads an antibody at Act I.
7. Turn contract: `AUTHORITY_EFFECT != "None"` reply → `Refusal`.
8. Fixture-reply mode makes the whole thing deterministic in CI (zero agent, zero API).

---

## 11. Work breakdown for Gemini (ordered; first-runnable milestone marked)

1. `SeatRequirementV1.cognitive_operator` (optional) + council-YAML profile loader (`wolands_retinue.yaml` + `scenes.yaml` → `SceneGraphV1`/seats).
2. Seat-aware `ModelPort`/`SeatPortV1` + `AntigravityAgentTurnAdapter` (via `swarm_api`); `OearsApiTurnAdapter` scaffold (off).
3. **Rewrite `run_swarm`**: per-scene seat loop → multi-candidate fan-out → cheap gates → multi-round `ChallengeV1` critique → `adjudicate_woland_scene` → `select_woland_candidate` → terminal (`COMPOSTED/PROMOTED/CRYSTALLIZED`).  ← **first runnable bout (milestone 2a)**
4. Loss-less capture: cemetery + headstones, antibody store, genealogy; wire the SGT path; extend UNS renderer to the 7-Act novella.
5. Front-door re-entry edge (guided mutation + antibody load + genealogy).
6. Consecration gate (distinct) + promotion≠consecration flag.
7. Turn-stepper CLI / composition-root; **replace `omega-ag-workflow.md`** + 4-host mirror.
8. Colour-vocabulary projection module.
9. `SkillPort` aside registry (techne specialists).
10. Tests §10 incl. the `add two integers` acceptance demo (fixture-reply for CI, live-agent for the real run).

---

## 12. Deferred (Sprint 3+)

Real **SBE Bloch-drift** detection (unitary-vs-teleport, Mahalanobis, phase-coherence/Zeno freeze) behind the ValuatorPort; the real **cohomological valuator**; **motif-mining operator synthesis** (grow immune operators from the failure distribution); **reasoning-topology enforcement** (force branching where `linear` DAGs correlate with parse errors); the **live API** transport (OpenRouter primary someday, Gemini); **diamond-pattern registry** (DP-001…005, evidence-bound axioms); the **fermion-sign-problem** run; and the `symbol_game` move (Track A).

---

## 13. Cross-references

- Sprint-1 base class: `01_architecture/oeas/oeas_base_class_sprint1_interface_design_20260819.md`
- OEAS philosophy + kernel classes: `documentation/oeas_design_spec.md`
- Intelligence spine (no-loss / IE taxonomy): `01_architecture/intelligence_spine_events_dda_actions_no_loss_20260810.md`
- Council cast/scenes: `omega_engine_governance/anomalon_councils/the_master_and_margarita/{wolands_retinue,scenes}.yaml`
- Turn contract: `omega_engine/crates/symbol_game/ui/api/swarm_api.py`
- v0 old-flow (revive from): `dbccpage/omega_engine_archive@main` — `omega_engine_v0.0.1/courage/.intelligence/.narratives/.archive/uns_*.md` (7-Act narratives); `omega_engine_v0.0.0/.prompts/the_master_and_margarita/*`, `.prompts/the_four_horsemen/*` (Diamond Press), `.prompts/score_bullshit*.md`, `.skills/anti-bullshit-audit/SKILL.md`, `…/141/Woland/codex/{diamond_patterns,reasoning_kernel_codex}.json`, `…/121/documents/The Symmetry Breaking Engine….md`
- Current workflow being replaced: `.agents/workflows/omega-ag-workflow.md` + `omega-ag-arena.md`

---

**AuthorityEffect: None.** Design candidate for human review; no promotion, no certification.
`LocalGreen` never implies `GlobalGreen`. Wrong answers are gold; keep everything.
