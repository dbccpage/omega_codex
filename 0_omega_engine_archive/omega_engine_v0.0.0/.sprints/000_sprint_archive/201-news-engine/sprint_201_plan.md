# Sprint 201 Plan: "The War Truth Pipeline"

**Date:** 2026-02-13
**Theme:** Operationalizing the News Engine for Cognitive Warfare Analysis (US/RU/UA Context).
**Goal:** Scrape real-world war coverage, audit it using the Frankfurtian Judge + Cognitive Warfare Database, and expose the "Truth".

---

## Executive Summary

The infrastructure (`scrape_worker`, `claims_judge`, `cognitive_warfare` DB) is in place.
Sprint 201 focuses on **Targeting** (feeding specific sources) and **Integration** (connecting the Judge to the War Department).

We move from "Building the Engine" to "Driving the Tank".

---

## Stories

### STORY-201-001: The War Feed (Seeding)

**Priority:** P0 (Immediate)
**Goal:** Populate `news.sources` with specific US, Russian, and Ukrainian endpoints.
**Target List:**

* **US:** CNN, Fox News, NY Times (War Section), Washington Post.
* **Ukraine:** Kyiv Independent, Ukrinform.
* **Russia:** Meduza (Opposition), TASS/RT (State - for baseline extraction), Moscow Times.
**Deliverable:** `scripts/seed_war_sources.py`

### STORY-201-002: The War Department Integration

**Priority:** P0 (Critical)
**Goal:** Upgrade `ClaimsJudge` to consult `CognitiveWarfareService`.
**Logic:**

1. Detect `detection_signals` in valid claims using the CWDB regex/keywords.
2. Retrieve linked `exploits` via the new `signal_exploit_mappings` table.
3. Inject this "Exploit Context" into the Frankfurtian Score prompting or result.
**Deliverable:** Modified `backend/engines/claims_judge.py`.

### STORY-201-003: The Persona Profiler (Voland's Map)

**Priority:** P1
**Goal:** Apply `scrape_sagas.py` style "Speaker Extraction" to News.
**Logic:**

* Extract "Attributed Statements" (e.g., "Zelenskyy said...", "Putin claimed...").
* Store these as "Persona Events".
* Allow longitudinal analysis of specific actors.
**Deliverable:** Update `text_processor.py` or new `persona_extractor.py`.

### STORY-201-004: The Truth Dashboard

**Priority:** P2
**Goal:** A simple CLI or View to compare "Bullshit Density" across sources.
**Query:** "Show me average falsifiability score for 'Ukraine' by Source."
**Deliverable:** `scripts/war_dashboard.py`

### STORY-201-005: The Invariance Test (Advanced)

**Priority:** P3 (Research)
**Goal:** Verify if a "Truth" holds across translation (EN <-> RU <-> UA).
**Logic:**

* If `Truth(EN)` is isomorphic to `Truth(RU)`, the claim has high **Epistemic Value**.
* If `Narrative(EN)` contradicts `Narrative(RU)`, we detect **Cognitive Warfare** (Narrative Splitting).
**Deliverable:** Prototype script using Translation API + Logic Extractor.

---

## Execution Strategy (Tonight)

1. **Run Planning:** (Done - this document).
2. **Execute Story 201-001:** Run `seed_war_sources.py`.
3. **Ignition:** Start `feed_manager`, `scrape_worker`, `text_processor`.
4. **Verification:** Check `news.raw_scrapes` for incoming Russian/Ukrainian HTML.

---

## Risk Register

* **Paywalls:** NYT/WaPo might block scrapers. *Mitigation:* Use known bypass headers or focus on RSS summaries first.
* **Geo-blocking:** Russian sites (TASS/RT) might be blocked or block US IPs. *Mitigation:* Verify connectivity; might need proxy (out of scope for P0).
* **Language:** Text Processor needs to handle Cyrillic (should be fine with UTF-8, but `newspaper4k` detection checks needed).
