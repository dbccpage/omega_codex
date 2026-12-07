# Directorate × Bureau × Channel Campaign Coverage & Gap Matrix (`CAMP-01`–`CAMP-124`)

> **AuthorityEffect:** `None` · **Governance:** `PRIME_00` (Audit of defensive simulation coverage across `124` campaigns.)

Legacy [`ccric_apparatus.yaml`](../ccric_apparatus.yaml) instantiated only `3` scenario stubs (`REDCELL-01`..`REDCELL-03`). The expanded **`124`-campaign suite (`CAMP-01`–`CAMP-124`)** covers every directorate (`d01`–`d10`), bureau (`b01`–`b12`), operator (`14`), substrate (`4`), interaction channel (`H2H`, `C2H`, `H2C`, `C2C`), defense registry UID (`6`), and basis domain (`27`) deterministically — across the full `124`-campaign catalog, within the `CAMP-17`–`CAMP-24` metatheory slice, and within the `CAMP-25`–`CAMP-124` `100`-campaign dedicated-file expansion.

---

## 1. Bureau Coverage (`b01`–`b12`)

| Bureau | Legacy `REDCELL` Status | Total Campaigns | Sample Coverage |
| :--- | :--- | :---: | :--- |
| `b01` Strategic Deception Analytical Center | Partial (`REDCELL-01`) | `36` | `36` campaigns (`CAMP-01`, `CAMP-02`, `CAMP-10`, `CAMP-17`, `CAMP-21`, …, `CAMP-122`) |
| `b02` Counter-Manipulator Neutralization | Partial (`REDCELL-02`) | `24` | `24` campaigns (`CAMP-02`, `CAMP-07`, `CAMP-09`, `CAMP-22`, `CAMP-23`, …, `CAMP-124`) |
| `b03` Historical Revision & Memory Control | Missing | `19` | `19` campaigns (`CAMP-11`, `CAMP-18`, `CAMP-41`, `CAMP-43`, `CAMP-44`, …, `CAMP-121`) |
| `b04` Linguistic & Symbolic Control | Missing | `29` | `29` campaigns (`CAMP-03`, `CAMP-15`, `CAMP-18`, `CAMP-21`, `CAMP-25`, …, `CAMP-118`) |
| `b05` Economic & Financial Influence | Missing | `22` | `22` campaigns (`CAMP-06`, `CAMP-16`, `CAMP-20`, `CAMP-24`, `CAMP-27`, …, `CAMP-124`) |
| `b06` Social Media & Network Manipulation | Missing | `24` | `24` campaigns (`CAMP-14`, `CAMP-15`, `CAMP-17`, `CAMP-23`, `CAMP-26`, …, `CAMP-122`) |
| `b07` Religious & Ideological Affairs | Missing | `12` | `12` campaigns (`CAMP-12`, `CAMP-18`, `CAMP-40`, `CAMP-42`, `CAMP-43`, …, `CAMP-113`) |
| `b08` Scientific & Technological Manipulation | Missing | `48` | `48` campaigns (`CAMP-04`, `CAMP-05`, `CAMP-08`, `CAMP-19`, `CAMP-20`, …, `CAMP-123`) |
| `b09` Foreign Population Perception Management | Missing | `21` | `21` campaigns (`CAMP-04`, `CAMP-10`, `CAMP-17`, `CAMP-30`, `CAMP-31`, …, `CAMP-113`) |
| `b10` Covert Action & Sabotage | Partial (`REDCELL-03`) | `34` | `34` campaigns (`CAMP-06`, `CAMP-07`, `CAMP-20`, `CAMP-22`, `CAMP-27`, …, `CAMP-124`) |
| `b11` Secret Communications | Missing | `25` | `25` campaigns (`CAMP-03`, `CAMP-08`, `CAMP-19`, `CAMP-21`, `CAMP-25`, …, `CAMP-122`) |
| `b12` Manipulator Training Academy | Missing | `19` | `19` campaigns (`CAMP-13`, `CAMP-16`, `CAMP-23`, `CAMP-24`, `CAMP-34`, …, `CAMP-124`) |

## 2. Directorate Coverage (`d01`–`d10`)

| Directorate | Domain Focus | Total Campaigns | Sample Coverage |
| :--- | :--- | :---: | :--- |
| `d01` Agent Recruitment | Agent Recruitment | `19` | `19` campaigns (`CAMP-09`, `CAMP-15`, `CAMP-17`, `CAMP-26`, `CAMP-31`, …, `CAMP-115`) |
| `d02` Counterintelligence & Spy Discovery | Counterintelligence & Spy Discovery | `19` | `19` campaigns (`CAMP-07`, `CAMP-22`, `CAMP-23`, `CAMP-29`, `CAMP-32`, …, `CAMP-122`) |
| `d03` Reality Manipulation | Reality Manipulation | `28` | `28` campaigns (`CAMP-10`, `CAMP-11`, `CAMP-17`, `CAMP-23`, `CAMP-25`, …, `CAMP-122`) |
| `d04` Systems Manipulation | Systems Manipulation | `41` | `41` campaigns (`CAMP-05`, `CAMP-06`, `CAMP-19`, `CAMP-20`, `CAMP-22`, …, `CAMP-123`) |
| `d05` Codes & Ciphers Manipulation | Codes & Ciphers Manipulation | `18` | `18` campaigns (`CAMP-03`, `CAMP-21`, `CAMP-25`, `CAMP-28`, `CAMP-33`, …, `CAMP-119`) |
| `d06` Epistemic Manipulation | Epistemic Manipulation | `49` | `49` campaigns (`CAMP-01`, `CAMP-13`, `CAMP-18`, `CAMP-19`, `CAMP-21`, …, `CAMP-121`) |
| `d07` Counter-Manipulation & Internal Security | Counter-Manipulation & Internal Security | `29` | `29` campaigns (`CAMP-07`, `CAMP-09`, `CAMP-16`, `CAMP-22`, `CAMP-23`, …, `CAMP-124`) |
| `d08` Disinformation & Active Measures | Disinformation & Active Measures | `35` | `35` campaigns (`CAMP-02`, `CAMP-14`, `CAMP-17`, `CAMP-21`, `CAMP-26`, …, `CAMP-124`) |
| `d09` Psychological & Cultural Operations | Psychological & Cultural Operations | `37` | `37` campaigns (`CAMP-04`, `CAMP-12`, `CAMP-15`, `CAMP-18`, `CAMP-20`, …, `CAMP-118`) |
| `d10` Technical Operations & Surveillance | Technical Operations & Surveillance | `29` | `29` campaigns (`CAMP-08`, `CAMP-16`, `CAMP-19`, `CAMP-24`, `CAMP-27`, …, `CAMP-124`) |

## 3. Interaction Channel Coverage (`H2H`, `C2H`, `H2C`, `C2C` in `CAMP-17`–`CAMP-124`)

| Channel | Total Campaigns | Characteristic Defense Anchors |
| :--- | :---: | :--- |
| `H2H` (Human-to-Human) | `56` | `Terms`/`holds_on` headers, blind provenance stripping, cohort stratification, blinded commit-then-reveal balloting, append-only dissent ledgers |
| `C2H` (Computer-to-Human) | `71` | `12/12` mutant-kill gates, `Err(SingularMatrix)` surfacing, Farkas & `#print axioms` checks, `Qualia != Residual` labels, `audited_window` breakers |
| `H2C` (Human-to-Computer) | `53` | Prompt-hash pinning, strict non-`bool` integer ingress, immutable task/budget snapshots, `Phi_1 == 0`/`Gamma_2 == 0` gates, Blackrod/Thanatos `T1`–`T5` |
| `C2C` (Computer-to-Computer) | `54` | `transmission_no_promotion` swarm handoffs, stigmergic verification, held-out mutation audits, recomputed digest custody, Disjoint Capability Law |

## 4. Operator Coverage (`14` Operators Across `CAMP-01`–`CAMP-124`)

| Operator | Level | Total Campaigns | Sample Coverage |
| :--- | :--- | :---: | :--- |
| `O_ctx` | Level 1 (Presentation/Context) | `41` | `41` campaigns (`CAMP-01`, `CAMP-03`, `CAMP-17`, `CAMP-21`, `CAMP-23`, …, `CAMP-122`) |
| `O_erase` | Level 1 (Presentation/Context) | `55` | `55` campaigns (`CAMP-02`, `CAMP-03`, `CAMP-08`, `CAMP-19`, `CAMP-23`, …, `CAMP-123`) |
| `O_subst` | Level 1 (Presentation/Context) | `35` | `35` campaigns (`CAMP-05`, `CAMP-16`, `CAMP-19`, `CAMP-22`, `CAMP-28`, …, `CAMP-123`) |
| `O_flood` | Level 1 (Presentation/Context) | `20` | `20` campaigns (`CAMP-14`, `CAMP-24`, `CAMP-33`, `CAMP-36`, `CAMP-46`, …, `CAMP-124`) |
| `O_pace` | Level 1 (Presentation/Context) | `22` | `22` campaigns (`CAMP-04`, `CAMP-14`, `CAMP-16`, `CAMP-20`, `CAMP-32`, …, `CAMP-115`) |
| `O_starve` | Level 2 (Drive/Incentive) | `20` | `20` campaigns (`CAMP-06`, `CAMP-07`, `CAMP-20`, `CAMP-24`, `CAMP-27`, …, `CAMP-124`) |
| `O_proxy` | Level 2 (Drive/Incentive) | `28` | `28` campaigns (`CAMP-04`, `CAMP-05`, `CAMP-19`, `CAMP-20`, `CAMP-27`, …, `CAMP-118`) |
| `O_honey` | Level 2 (Drive/Incentive) | `21` | `21` campaigns (`CAMP-06`, `CAMP-15`, `CAMP-21`, `CAMP-27`, `CAMP-29`, …, `CAMP-120`) |
| `O_tribal` | Level 2 (Drive/Incentive) | `19` | `19` campaigns (`CAMP-07`, `CAMP-11`, `CAMP-17`, `CAMP-18`, `CAMP-23`, …, `CAMP-112`) |
| `O_pedagogy` | Level 2 (Drive/Incentive) | `14` | `14` campaigns (`CAMP-13`, `CAMP-15`, `CAMP-21`, `CAMP-22`, `CAMP-41`, …, `CAMP-115`) |
| `O_capture` | Level 3 (Meta-Governance) | `31` | `31` campaigns (`CAMP-08`, `CAMP-10`, `CAMP-16`, `CAMP-22`, `CAMP-24`, …, `CAMP-124`) |
| `O_canon` | Level 3 (Meta-Governance) | `22` | `22` campaigns (`CAMP-11`, `CAMP-12`, `CAMP-18`, `CAMP-37`, `CAMP-41`, …, `CAMP-121`) |
| `O_clone` | Level 3 (Meta-Governance) | `16` | `16` campaigns (`CAMP-09`, `CAMP-17`, `CAMP-23`, `CAMP-26`, `CAMP-42`, …, `CAMP-122`) |
| `O_chill` | Level 3 (Meta-Governance) | `18` | `18` campaigns (`CAMP-10`, `CAMP-12`, `CAMP-18`, `CAMP-24`, `CAMP-31`, …, `CAMP-124`) |

## 5. Defense Registry (`6` UIDs) & Basis Domains (`27` Domains) Across `CAMP-17`–`CAMP-124`

### 5.1 Defense Registry UIDs

| Defense UID | Total Campaigns | Sample Coverage |
| :--- | :---: | :--- |
| `defense:anti_collusion_isolation` | `36` | `36` campaigns (`CAMP-17`, `CAMP-21`, `CAMP-23`, `CAMP-25`, `CAMP-26`, …, `CAMP-122`) |
| `defense:clean_architecture_inward_gate` | `37` | `37` campaigns (`CAMP-22`, `CAMP-24`, `CAMP-27`, `CAMP-29`, `CAMP-32`, …, `CAMP-124`) |
| `defense:disjoint_lineage_quorum_audit` | `38` | `38` campaigns (`CAMP-17`, `CAMP-18`, `CAMP-23`, `CAMP-26`, `CAMP-31`, …, `CAMP-122`) |
| `defense:farkas_certificate_check` | `37` | `37` campaigns (`CAMP-19`, `CAMP-23`, `CAMP-28`, `CAMP-30`, `CAMP-34`, …, `CAMP-122`) |
| `defense:lean4_axiom_whitelist_gate` | `32` | `32` campaigns (`CAMP-19`, `CAMP-22`, `CAMP-25`, `CAMP-28`, `CAMP-29`, …, `CAMP-123`) |
| `defense:rate_limiting_circuit_breaker` | `42` | `42` campaigns (`CAMP-20`, `CAMP-21`, `CAMP-24`, `CAMP-27`, `CAMP-31`, …, `CAMP-124`) |

### 5.2 Basis Domains (`27` Domains in `basis_registry.json`)

| Basis Domain | Total Campaigns | Sample Coverage |
| :--- | :---: | :--- |
| `addiction` | `11` | `11` campaigns (`CAMP-20`, `CAMP-36`, `CAMP-37`, `CAMP-38`, `CAMP-39`, …, `CAMP-115`) |
| `cognitive_exploits` | `19` | `19` campaigns (`CAMP-21`, `CAMP-31`, `CAMP-37`, `CAMP-47`, `CAMP-48`, …, `CAMP-118`) |
| `cognitive_science` | `14` | `14` campaigns (`CAMP-24`, `CAMP-31`, `CAMP-36`, `CAMP-45`, `CAMP-46`, …, `CAMP-113`) |
| `cognitive_warfare` | `22` | `22` campaigns (`CAMP-17`, `CAMP-30`, `CAMP-32`, `CAMP-40`, `CAMP-48`, …, `CAMP-124`) |
| `complex_systems` | `19` | `19` campaigns (`CAMP-24`, `CAMP-26`, `CAMP-27`, `CAMP-49`, `CAMP-57`, …, `CAMP-124`) |
| `computer_science` | `22` | `22` campaigns (`CAMP-19`, `CAMP-28`, `CAMP-39`, `CAMP-55`, `CAMP-56`, …, `CAMP-123`) |
| `countries` | `5` | `CAMP-17`, `CAMP-40`, `CAMP-96`, `CAMP-110`, `CAMP-112` |
| `death_and_dying` | `8` | `CAMP-20`, `CAMP-31`, `CAMP-32`, `CAMP-40`, `CAMP-51`, `CAMP-57`, `CAMP-92`, `CAMP-124` |
| `epistemology` | `24` | `24` campaigns (`CAMP-18`, `CAMP-25`, `CAMP-29`, `CAMP-41`, `CAMP-44`, …, `CAMP-110`) |
| `flow_state` | `7` | `CAMP-20`, `CAMP-35`, `CAMP-38`, `CAMP-53`, `CAMP-102`, `CAMP-107`, `CAMP-115` |
| `forensics` | `25` | `25` campaigns (`CAMP-22`, `CAMP-29`, `CAMP-43`, `CAMP-58`, `CAMP-62`, …, `CAMP-123`) |
| `government` | `17` | `17` campaigns (`CAMP-24`, `CAMP-26`, `CAMP-32`, `CAMP-43`, `CAMP-49`, …, `CAMP-124`) |
| `information_theory` | `23` | `23` campaigns (`CAMP-23`, `CAMP-28`, `CAMP-33`, `CAMP-41`, `CAMP-46`, …, `CAMP-121`) |
| `large_language_models` | `17` | `17` campaigns (`CAMP-21`, `CAMP-33`, `CAMP-36`, `CAMP-50`, `CAMP-54`, …, `CAMP-121`) |
| `mathematics` | `19` | `19` campaigns (`CAMP-19`, `CAMP-28`, `CAMP-34`, `CAMP-55`, `CAMP-56`, …, `CAMP-119`) |
| `mi_al` | `10` | `10` campaigns (`CAMP-19`, `CAMP-33`, `CAMP-38`, `CAMP-50`, `CAMP-54`, …, `CAMP-121`) |
| `networks` | `16` | `16` campaigns (`CAMP-17`, `CAMP-26`, `CAMP-27`, `CAMP-49`, `CAMP-58`, …, `CAMP-122`) |
| `news` | `6` | `CAMP-24`, `CAMP-30`, `CAMP-47`, `CAMP-97`, `CAMP-103`, `CAMP-106` |
| `number_as_universe` | `7` | `CAMP-22`, `CAMP-34`, `CAMP-56`, `CAMP-87`, `CAMP-90`, `CAMP-94`, `CAMP-123` |
| `pedagogy` | `11` | `11` campaigns (`CAMP-21`, `CAMP-39`, `CAMP-42`, `CAMP-45`, `CAMP-46`, …, `CAMP-113`) |
| `philosophy` | `15` | `15` campaigns (`CAMP-21`, `CAMP-29`, `CAMP-44`, `CAMP-50`, `CAMP-51`, …, `CAMP-113`) |
| `physics` | `7` | `CAMP-23`, `CAMP-25`, `CAMP-35`, `CAMP-56`, `CAMP-88`, `CAMP-89`, `CAMP-108` |
| `quantum_theory` | `5` | `CAMP-23`, `CAMP-34`, `CAMP-62`, `CAMP-88`, `CAMP-120` |
| `religion` | `7` | `CAMP-18`, `CAMP-41`, `CAMP-42`, `CAMP-43`, `CAMP-44`, `CAMP-52`, `CAMP-101` |
| `semiotics` | `13` | `13` campaigns (`CAMP-18`, `CAMP-25`, `CAMP-30`, `CAMP-42`, `CAMP-52`, …, `CAMP-118`) |
| `software_architecture_and_development` | `23` | `23` campaigns (`CAMP-22`, `CAMP-27`, `CAMP-35`, `CAMP-37`, `CAMP-55`, …, `CAMP-123`) |
| `unification_chain` | `5` | `CAMP-23`, `CAMP-34`, `CAMP-54`, `CAMP-94`, `CAMP-122` |

---

## Claim Hygiene Summary

1. **What it supports:** Deterministic mapping of all `10` Directorates (`d01`–`d10`), `12` Bureaus (`b01`–`b12`), `14` operators, `4` substrates, `4` interaction channels (`H2H`, `C2H`, `H2C`, `C2C`), `6` defense UIDs, and `27` basis domains across `124` documented campaigns (`CAMP-01`–`CAMP-124`), including `100` dedicated numbered campaign files (`CAMP-25`–`CAMP-124`).
2. **What it does not support:** Claims that legacy `REDCELL-01..03` YAML files were altered or that every campaign already has an empirical live-model run outside the `124` recorded live rulings in `live_paraphrase_runs.jsonl`.
3. **The narrowest defensible claim:** Every CCRIC directorate, bureau, operator, defense registry anchor, interaction channel, and basis domain has verifiable campaign coverage in `campaigns_catalog.json` checked by `verify_cogwar_estate.py` and `test_campaigns_catalog.py`.
4. **The next test needed:** Run `verify_cogwar_estate.py`, `test_campaigns_catalog.py`, and `test_campaign_eval_scenarios.py` after every campaign or harness update.
