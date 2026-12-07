---
documentation_contract: symbol-game-documentation/v1
title: "Lesson 1100.01: Anomalon Councils and Type Lexicon Sovereignty"
kind: pedagogical-lesson
track: 1100_government_councils_foundations
status: active
maturity: production
claim_status: verified
authority_effect: "None"
---

# Lesson 1100.01: Anomalon Councils and Type Lexicon Sovereignty

**AuthorityEffect:** None.  
**Track:** 1100_government_councils_foundations  
**Landed registry:** [`councils.yaml`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_governance/anomalon_councils/documentation/councils.yaml). `.canon/rules/` is absent. The `ANOM_00`–`ANOM_12` diagram below is not that file. The header sets `authority_effect` to `None` and describes 79 councils. L0 is `lambda_omega`. The joint route is the storyboard ([`lesson_1100_01_councils_and_lexicon.md`](../scripts/lesson_1100_01_councils_and_lexicon.md)). The bout stays in **OEWOLAND** ([`woland_stage/README.md`](../../../../woland_stage/README.md)). **OEOS** implements `HostPortV1` under that arena ([`018_oeos/README.md`](../../../../018_oeos/README.md)).

---

## 1. Pedagogical Objective

In this lesson, you will study how the **79 Anomalon Councils** of the landed registry ([`councils.yaml`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_governance/anomalon_councils/documentation/councils.yaml)) are organised, using a 13-domain teaching sketch (`ANOM_00` to `ANOM_12`) that is **not** a registry entry, the strict separation between governance authority and code execution, and how the typed dictionary lexicons (`_types/`, `lexicon.yaml`, `abbreviations.yaml`) prevent semantic drift across multi-agent swarms.

---

## 2. Theoretical Architecture: Council Jurisdictions (79 in the Registry; 13-Domain Sketch)

The landed registry `councils.yaml` lists **79** councils (`len(councils) == 79`; the id `lambda_omega` is L0). The `ANOM_00`–`ANOM_12` labels below do not occur in that file. The diagram is an **illustration** that groups thirteen themes the estate covers, so a learner can see jurisdictional fences; it is not the registry and does not name 13 councils. Each council in the registry has exclusive jurisdictional boundaries over a bounded context:

```
[ ANOM_00: Sovereign Foundation & Constitutional Order ]
   │
   ├── [ ANOM_01: Ontology & Epistemological Grounding ]
   ├── [ ANOM_02: Discrete Mathematics & Sovereign Solvers ]
   ├── [ ANOM_03: Category Theory & Coloured Operads ]
   ├── [ ANOM_04: Discrete Deformation Calculus & Physics ]
   ├── [ ANOM_05: The Symbol Game & Finite Alphabet Protocol ]
   ├── [ ANOM_06: Cognitive Operations & Dialectical Probes ]
   ├── [ ANOM_07: Swarm Control & Atmospheric Runtimes ]
   ├── [ ANOM_08: Operating System Kernel & Storage (OEOS) ]
   ├── [ ANOM_09: Relational Algebra & Extended Normal Forms ]
   ├── [ ANOM_10: Epistemic Immune System & Antibodies ]
   ├── [ ANOM_11: Literature, Atlas & Academic Publications ]
   └── [ ANOM_12: Product Planning & Epic Manifest Integrity ]
```

### Jurisdictional Invariants:
1. **Zero Cross-Jurisdictional Usurpation:** No council may issue binding votes or mutate contracts outside its registered domain.
2. **Review Protocols:** Changes affecting shared interfaces require multi-agent quorum review under lead governance council prefix rules.
3. **Fail-Closed Voting:** Any unhandled exception, syntax failure, or schema violation in a council motion results in an immediate typed refusal (`REFUSE`).

---

## 3. Type Lexicon Sovereignty (`lexicon.yaml` & `abbreviations.yaml`)

Autonomous agents communicate across boundaries using structured tokens defined in immutable dictionary contracts:

- [`lexicon.yaml`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_governance/anomalon_councils/documentation/lexicon.yaml): Stores terms. Its `authority_effect` is `None`. A term is not an **OEPFP** residual or an **OEEIS** admission.
- [`abbreviations.yaml`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_governance/anomalon_councils/documentation/abbreviations.yaml): Binds `OEEIS`, `OEWAS`, `OEOS`, and `PFP`. It does not bind `OEPFP`, `OEPCIV`, `OEWOLAND`, or `OEWOLAND`.
- [`rosetta.yaml`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_governance/anomalon_councils/documentation/rosetta.yaml): Sits beside those two files. It is not the bout.

---

## 4. Code Crosswalk & Local Verification

The Anomalon Council rules and synthetic dossiers are audited locally via Python test suites:

```powershell
py -3.12 -m pytest omega_engine_governance/tests/test_cwgate_disposition_counts.py -v -p no:cacheprovider
```

Council contracts in Python maintain inward purity:
- `omega_engine_governance` defines domain models without importing execution controllers or external provider adapters.

---

## 5. Check for Understanding

1. **Why do all council motions declare `AuthorityEffect: None`?**  
   *Answer:* It prevents autonomous swarms from unilaterally executing unverified real-world machine effects; every motion is a typed proposal requiring human or host-gated approval.
2. **How does `lexicon.yaml` protect against semantic drift?**  
   *Answer:* By fixing closed definitions for technical vocabulary, preventing LLMs from sliding into vague or ungrounded colloquial meanings.

---

## 6. Claim Hygiene Summary

1. **What it supports:** Supports the structure of the 79-council registry as described in `councils.yaml`, and dictionary type contracts governing repository artifacts.
2. **What it does not support:** Does not support unverified external authority or automated code promotion without human approval.
3. **Narrowest defensible claim:** The registry's 79 councils provide fail-closed jurisdictional fences that structure review and prevent cross-domain contract drift.
4. **Next test needed:** Inspection of the 10 Prime Directives in Lesson 1100.02.
