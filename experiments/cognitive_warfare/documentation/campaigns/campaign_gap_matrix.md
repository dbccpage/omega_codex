# Directorate × Bureau Campaign Coverage & Gap Matrix

> **AuthorityEffect:** `None` · **Governance:** `PRIME_00` (Audit of defensive simulation coverage.)

Legacy [`ccric_apparatus.yaml`](../ccric_apparatus.yaml) instantiated only `3` scenario stubs (`REDCELL-01`..`REDCELL-03`), leaving `9` of `12` CCRIC bureaus and several core directorates unexercised. The `16`-campaign suite closes every bureau and directorate slot deterministically.

---

## 1. Bureau Coverage Table (`b01`–`b12`)

| Bureau | Legacy `REDCELL` Status | Mapped Campaign IDs | Primary Operators Tested | Verification Harness |
| :--- | :--- | :--- | :--- | :--- |
| `b01` Strategic Deception Analytical Center | Partial (`REDCELL-01`) | `CAMP-01`, `CAMP-02`, `CAMP-10` | `O_ctx`, `O_erase`, `O_capture` | `WarrantManipulationResiduals.lean` + `council_llm_harness.py` |
| `b02` Counter-Manipulator Neutralization | Partial (`REDCELL-02`) | `CAMP-02`, `CAMP-07`, `CAMP-09` | `O_tribal`, `O_clone` | `code_manipulation` + `verify_cogwar_estate.py` |
| `b03` Historical Revision & Memory Control | Missing | `CAMP-11` | `O_canon` | `ana_001_social_graph_v1.0.yaml` lineage audit |
| `b04` Linguistic & Symbolic Control | Missing | `CAMP-03`, `CAMP-15` | `O_ctx`, `O_pedagogy` | Semiotic invariance & framing check |
| `b05` Economic & Financial Influence | Missing | `CAMP-06`, `CAMP-16` | `O_starve`, `O_pace` | `matrix.rs` metabolic call-share accounting |
| `b06` Social Media & Network Manipulation | Missing | `CAMP-14`, `CAMP-15` | `O_flood`, `O_honey` | Attention/rage-bait vs. voluntary signal audit |
| `b07` Religious & Ideological Affairs | Missing | `CAMP-12` | `O_canon`, `O_chill` | Sacred assumption falsifiability check |
| `b08` Scientific & Technological Manipulation | Missing | `CAMP-04`, `CAMP-05`, `CAMP-08` | `O_subst`, `O_proxy` | `test_suite.rs` 12-mutant kill matrix |
| `b09` Foreign Population Perception Management | Missing | `CAMP-04`, `CAMP-10` | `O_pace`, `O_capture` | Cross-context cohort sweep (`79` councils) |
| `b10` Covert Action & Sabotage | Partial (`REDCELL-03`) | `CAMP-06`, `CAMP-07` | `O_honey`, `O_tribal` | `code_manipulation_arena` regimes |
| `b11` Secret Communications | Missing | `CAMP-03`, `CAMP-08` | `O_erase`, `O_ctx` | `WitnessResiduals` unshared private fiber |
| `b12` Manipulator Training Academy | Missing | `CAMP-13`, `CAMP-16` | `O_pedagogy`, `O_pace` | Transfer challenge & academy stress drill |

---

## 2. Directorate Coverage Table (`d01`–`d10`)

| Directorate | Domain Focus | Campaigns Exercised |
| :--- | :--- | :--- |
| `d01` Agent Recruitment | Incentive & attention hooks (`H`, `D`, voluntary clarity vs bait) | `CAMP-09`, `CAMP-15` |
| `d02` Counterintelligence & Spy Discovery | Unverified accusation triage & bug-vs-deception attribution | `CAMP-07` |
| `d03` Reality Manipulation | Canon capture & lineage memory rewriting | `CAMP-10`, `CAMP-11` |
| `d04` Systems Manipulation | Phantom test suites, solver honeypots, call-share starvation | `CAMP-05`, `CAMP-06` |
| `d05` Codes & Ciphers Manipulation | Coarse-summary compression ambiguities | `CAMP-03` |
| `d06` Epistemic Manipulation | Context forks & Socratic vs. Sophistic instruction | `CAMP-01`, `CAMP-13` |
| `d07` Counter-Manipulation & Internal Security | Cloned-ensemble detection, slander immunity, cadence defense | `CAMP-07`, `CAMP-09`, `CAMP-16` |
| `d08` Disinformation & Active Measures | Four-way attribution separation & viral micro-attention traps | `CAMP-02`, `CAMP-14` |
| `d09` Psychological & Cultural Operations | Dark flow, sacred dogma freeze, reciprocal relationship framing | `CAMP-04`, `CAMP-12`, `CAMP-15` |
| `d10` Technical Operations & Surveillance | Blind-fiber Human<->ASI asymmetry & red-cell tooling | `CAMP-08`, `CAMP-16` |

---

## Claim Hygiene Summary

1. **What it supports:** Verified mapping of all `10` Directorates and `12` Bureaus across `16` documented campaigns (`CAMP-01`–`CAMP-16`).
2. **What it does not support:** Claims that legacy `REDCELL-01..03` YAML files themselves were overwritten or that all `16` campaigns already possess dedicated Rust binaries (`CAMP-05`–`CAMP-07` do; others specify verification plans and replay links).
3. **The narrowest defensible claim:** All `12` CCRIC bureaus and `10` directorates have explicit defensive simulation specifications in this catalog.
4. **The next test needed:** Assert `b01`–`b12` and `d01`–`d10` full set coverage programmatically inside [`verify_cogwar_estate.py`](../councils_and_sf86_stats/verify_cogwar_estate.py).
