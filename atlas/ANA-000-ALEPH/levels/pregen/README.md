# Pre-Genesis Original-System Encyclopedia (`levels/`)

<!-- markdownlint-configure-file { "MD013": false } -->

**AuthorityEffect:** None.  
**Scope:** Reorganized original-system encyclopedia integrating the twelve paper-and-pencil exercises (`01_two_touches.md` through `12_may_i_write.md`, integrated from the prior `education/levels/` directory), the condensed record of the four external audio discussions (`../docs/pre_genesis_sources_and_listed_history.md` (historical path, retired/not in current tree)), and the Pre-Genesis inscription notation (`../grammar/pre_genesis.ebnf`, `../grammar/pre_genesis_conformance_cases.json`).

---

## 1. Custody & Authority Separation

Every source woven into this encyclopedia sits at a distinct evidential layer. Readers should keep these four layers apart:

1. **Condensed external audio discussions (`AuthorityEffect: None`):** §5 of the sources note (`../docs/pre_genesis_sources_and_listed_history.md#5-condensed-record-of-the-four-external-audio-discussions`, historical path, not in current tree) records the four external two-host discussions of `19L57G1` (`ream` / Greenfield derivations) as reported speech. The verbatim transcript files have been removed. That record carries no operational authority and does not supersede repository code, Lean 4 modules, or DAG records. Where a discussion mentions a label not found as a verified Lean theorem name (`unit_bare`, `bool_empty`, `absolute_no_outside_unformulable`), this encyclopedia explicitly marks it as a **transcript-reported label** rather than a verified Lean theorem name.
2. **Paper-and-pencil teaching exercises (`01`–`12`):** Interactive comparison exercises designed to expose where a compressed record, an undeclared rule, an unanchored symmetry, or a missing citation drops a distinction needed by the next reader.
3. **Host wire notation (`pre_genesis.ebnf`):** `../grammar/pre_genesis.ebnf` (historical path, retired/not in current tree) and its 40 conformance cases in `../grammar/pre_genesis_conformance_cases.json` (historical path, retired/not in current tree) provide later host notation for the inscriptions observed in the Pre-Genesis trials. Parsing a word establishes syntactic conformance only; it supplies no carrier, transition, or observation predicate. The four syntactic states are absent input, `""`, `<>`, and `{}`. The ground carrier is not one of them.
4. **Mechanized Lean 4 and Rust artifacts:** The active mathematics is `fm/lean/Aleph`. The `PreMssnListed` owner is `../../../../../fm/lean/Aleph/0.4.4.0.72.ListedHistorySummary.lean` (historical path, retired/not in current tree). [`../lean4/PreGenesisOwe05Bridge.lean`](../../../../fm/lean/Aleph/Core/0.1.PreGenesisBridge.lean) and `../lean4/ListedHistorySummary.lean` (historical path, retired/not in current tree) are historical. The `AnomalonCosmos` index is `../../../../../fm/lean/SourceTaxonomy.md` (historical path, retired/not in current tree).

---

## 2. Encyclopedia Chapters (Reading Order)

| Order | Chapter | Primary Focus | Integrated Sources |
| --- | --- | --- | --- |
| **01** | [01_containerless_ground_and_grammar.md](01_containerless_ground_and_grammar.md) | Containerless bare `<>`, Challenge 0 quiescence, Challenge 1 `supply_no_op`, side-free ordering residue, and the complete `pre_genesis.ebnf` specification (`6` productions, `3` starts, `40` conformance cases). | Audio Transcripts `01`, `03`, `04`; `../grammar/pre_genesis.ebnf`, `pre_genesis_conformance_cases.json`, `../grammar/README.md` |
| **02** | [02_experience_reports_and_hidden_contributions.md](02_experience_reports_and_hidden_contributions.md) | Collapsed experience words, adjectival vs. adverbial readings, response rules vs. private matching, swatch crossings, frame-score reversals, and saturated-grip hidden contributions. | Exercises `01`–`06`; `Aleph/0.2.4.0.22.Beginning.lean`, `Aleph/0.2.5.0.0.BypassContact.lean`, historical `WORK_QUEUE.md` at `4d1e6e58` |
| **03** | [03_primitive_difference_cut_and_non_transitivity.md](03_primitive_difference_cut_and_non_transitivity.md) | The 9-candidate / 72-cell Primitive Difference matrix (`W`/`A1`, `A3`, `PDA`), `D2` vs. `S2`, observer symmetry breaking, nested boundary addresses, folded-slip cuts, non-transitive width tolerance, and pocketed box searches. | Audio Transcripts `03`, `04`; Exercises `07`–`09`; `Aleph/0.0.2.3.0.PrimDiff.lean`, `PrimitiveDifference.lean`, `PreGenesisOwe05Bridge.lean` |
| **04** | [04_cost_metrics_scaling_and_metatheory.md](04_cost_metrics_scaling_and_metatheory.md) | Minimum two-item augmentation, $\mu_1$ vs. $\mu_2$, `2-rule` and finite pair-separation closure ($N(N-1)/2$), simplicial ladder scaling and its non-forcing countermodel, metatheoretic cost accounting, the effectual outside dichotomy, and Conjecture F1. | Audio Transcripts `01`, `02`, `03`; `PresentationRelativity.lean` |
| **05** | [05_decision_memory_authority_and_handoff.md](05_decision_memory_authority_and_handoff.md) | Joint-endorsement loss, keep-order and citation collisions, compact decision cards, mismatched citations vs. shared allowance vs. lost write acknowledgments, and typed handoff to `S(n)`, `MSS-N`, `Genesis`, and `WDP`. | Exercises `10`–`12`; `Aleph/0.3.5.0.2.DecisionMemory.lean`, `ANA-003-GEN/docs/decision_memory/` |

---

## 3. Complete Source-to-Encyclopedia Cross-Reference Map

### 3.1 Condensed audio discussions

The verbatim files are gone. The remaining record is §5 of the sources note (`../docs/pre_genesis_sources_and_listed_history.md#5-condensed-record-of-the-four-external-audio-discussions`, historical path, not in current tree).

| Source track | Topic focus | Encyclopedia destinations |
| --- | --- | --- |
| Custody recount (`../docs/pre_genesis_sources_and_listed_history.md#51-custody-recount-and-reading-rule`, historical path, not in current tree) | Track metadata, SHA-256 digests, and `AuthorityEffect: None` summary (`739` turns, `14,505` spoken words). | [README](README.md) (§1), [Ch. 01](01_containerless_ground_and_grammar.md), [Ch. 03](03_primitive_difference_cut_and_non_transitivity.md), [Ch. 04](04_cost_metrics_scaling_and_metatheory.md) |
| Track 01: Structure from Obstruction (`../docs/pre_genesis_sources_and_listed_history.md#52-track-01--structure-from-an-external-obstruction`, historical path, not in current tree) | Bare `<>`, Challenge 0 inertia, observational collapse, no endogenous demand generator, 1- vs. 2-item augmentation, $\mu_1$ vs. $\mu_2$, `2-rule`, $K_4$ ladder invariant, non-forcing countermodel, $N(N-1)/2$ termination, `1,200`/`3,000` guards, `15`-step continuation, unbounded unknown. | [Ch. 01](01_containerless_ground_and_grammar.md) (§1–§2), [Ch. 04](04_cost_metrics_scaling_and_metatheory.md) (§1–§4) |
| Track 02: Emergence vs. Metatheory Cost (`../docs/pre_genesis_sources_and_listed_history.md#53-track-02--self-assembly-against-a-metatheoretic-cost-account`, historical path, not in current tree) | Autonomous emergence vs. metatheoretic cost accounting ("plotted dirt vs. DNA"), inertia, $\mu_1$ vs. $\mu_2$, ladder invariance, Euler characteristic and $d^2 = 0$, non-forcing higher cells, Lean 4 refusals of backward QM/holonomy/CPTP projections, cost bill. | [Ch. 01](01_containerless_ground_and_grammar.md) (§2), [Ch. 04](04_cost_metrics_scaling_and_metatheory.md) (§1–§5) |
| Track 03: Primitive Difference, Irreflexivity & Choice Cost (`../docs/pre_genesis_sources_and_listed_history.md#54-track-03--irreflexivity-the-effectual-outside-and-choice-cost`, historical path, not in current tree) | Blank-envelope `<>`, Challenge 0 inertia, `supply_no_op` ("alien book"), 9-candidate / 72-cell matrix (`W`, `PDA`, `no_witness_on_subsingleton`), effectual outside dichotomy ("basketball referee"), `absolute_no_outside_unformulable` (transcript-reported), unfilled parallel boundaries, successive-state time (3 unearned elements), Conjecture F1. | [Ch. 01](01_containerless_ground_and_grammar.md) (§1–§2), [Ch. 03](03_primitive_difference_cut_and_non_transitivity.md) (§1), [Ch. 04](04_cost_metrics_scaling_and_metatheory.md) (§4, §6–§7) |
| Track 04: Containerless Primitive Difference (`../docs/pre_genesis_sources_and_listed_history.md#55-track-04--containerless-difference-observation-and-boundary-address`, historical path, not in current tree) | Project `19L57G1` (`ream`), containerless bare `<>`, side-free carrier and ordering residue, `A1` (`unit_bare`, transcript-reported) vs. `A3` (`bool_empty`, transcript-reported), logical-overwrite collapse collisions, `D2` vs. `S2` and `symmetric_no_equivariant_classifier`, blind protocol quarantine, nested boundary addresses, unformulable exterior. | [Ch. 01](01_containerless_ground_and_grammar.md) (§1–§3), [Ch. 03](03_primitive_difference_cut_and_non_transitivity.md) (§1–§2) |

### 3.2 Paper-and-Pencil Exercises (`01`–`12`)

| Exercise | Original File (Archived Source) | Encyclopedia Section & Anchor |
| --- | --- | --- |
| **01** | `01_two_touches.md` | [Ch. 02 — Two touches, one word](02_experience_reports_and_hidden_contributions.md#two-touches-one-word) |
| **02** | `02_one_seeing.md` | [Ch. 02 — One seeing, two readings](02_experience_reports_and_hidden_contributions.md#one-seeing-two-readings) |
| **03** | `03_what_did_hearing_change.md` | [Ch. 02 — What did hearing change?](02_experience_reports_and_hidden_contributions.md#what-did-hearing-change) |
| **04** | `04_follow_the_swatch.md` | [Ch. 02 — Follow the swatch](02_experience_reports_and_hidden_contributions.md#follow-the-swatch) |
| **05** | `05_six_frames_of_waiting.md` | [Ch. 02 — Six frames of waiting](02_experience_reports_and_hidden_contributions.md#six-frames-of-waiting) |
| **06** | `06_whose_stroke_reached_me.md` | [Ch. 02 — Whose stroke reached me?](02_experience_reports_and_hidden_contributions.md#whose-stroke-reached-me) |
| **07** | `07_swap_the_names.md` | [Ch. 03 — Swap the names](03_primitive_difference_cut_and_non_transitivity.md#swap-the-names) |
| **08** | `08_three_castles.md` | [Ch. 03 — Can three castles share a label?](03_primitive_difference_cut_and_non_transitivity.md#can-three-castles-share-a-label) |
| **09** | `09_cross_off_a_box.md` | [Ch. 03 — Which box can you cross off?](03_primitive_difference_cut_and_non_transitivity.md#which-box-can-you-cross-off) |
| **10** | `10_does_tom_still_stand.md` | [Ch. 05 — Does Tom still stand?](05_decision_memory_authority_and_handoff.md#does-tom-still-stand) |
| **11** | `11_which_keep_is_zero.md` | [Ch. 05 — Which keep is entry zero?](05_decision_memory_authority_and_handoff.md#which-keep-is-entry-zero) |
| **12** | `12_may_i_write.md` | [Ch. 05 — May I write the record?](05_decision_memory_authority_and_handoff.md#may-i-write-the-record) |

### 3.3 `pre_genesis.ebnf` Productions, Public Starts, and Conformance Cases

| Grammar Element | Role | Encyclopedia Section |
| --- | --- | --- |
| `pre_genesis_regime` | Public start: `{ [ inscription, { ",", inscription } ] }` | [Ch. 01 — Productions & Public Starts](01_containerless_ground_and_grammar.md#4-the-pre_genesisebnf-notation) |
| `inscription` | Public start: `ground_token \| occupied_token` | [Ch. 01 — Productions & Public Starts](01_containerless_ground_and_grammar.md#4-the-pre_genesisebnf-notation) |
| `ground_token` | Public start: literal `"<>"` (`[0x3C, 0x3E]`) | [Ch. 01 — Productions & Public Starts](01_containerless_ground_and_grammar.md#4-the-pre_genesisebnf-notation) |
| `occupied_token` | Non-start production: `"<", payload, ">"` | [Ch. 01 — All Six Productions](01_containerless_ground_and_grammar.md#42-all-six-productions) |
| `payload` | Non-start production: `payload_glyph, { payload_glyph }` | [Ch. 01 — All Six Productions](01_containerless_ground_and_grammar.md#42-all-six-productions) |
| `payload_glyph` | Non-start production: `"a" \| "b"` | [Ch. 01 — All Six Productions](01_containerless_ground_and_grammar.md#42-all-six-productions) |
| `PG_001`–`PG_040` | Forty positive and negative conformance cases across the 3 public starts, including the list-semantics controls | [Ch. 01 — Conformance Cases](01_containerless_ground_and_grammar.md#45-all-30-conformance-cases-pg_001pg_030) |

---

## 4. Companion Documents in `ANA-000-PREGEN`

- **Composed Primary Sources & Constructive Listed-History Note:** `../docs/pre_genesis_sources_and_listed_history.md` (historical path, retired/not in current tree)
- **Paper Overview & Claim Cards (`ANA000-GND-01..04`):** [`../paper.md`](../../paper.md) and `../paper_claim_ledger.md` (historical path, retired/not in current tree)
- **Pre-Genesis teaching record:** `../docs/pre_genesis_teaching.md` (historical path, retired/not in current tree)
- **Pre-Genesis primary sources:** `../docs/pre_genesis_primary_sources.md` (historical path, retired/not in current tree)
- **Pre-Genesis Grammar & Conformance Cases:** `../grammar/README.md` (`../../ANA-051-PFP-SYMGAME/rewriting/ANA-000-PREGEN_README.md`, historical path, not in current tree)
- **Pre-Genesis Wire Rewriting Strategies (`PG1`–`PG8`):** `../rewriting/rewriting_strategies_pregen_wire.md` (historical path, retired/not in current tree)
- **Mechanized Pre-Genesis Bridge (`OWE-05` $\leftrightarrow$ `Beginning.lean`):** [`../lean4/PreGenesisOwe05Bridge.lean`](../../../../fm/lean/Aleph/Core/0.1.PreGenesisBridge.lean)

---

## 5. Claim-Hygiene Summary

1. **What this encyclopedia supports:** A unified, source-indexed guide connecting the four external audio transcripts (`01`–`04`), the twelve interactive teaching exercises (`01`–`12`), the `pre_genesis.ebnf` wire notation (`6` productions, `3` public starts, `40` conformance cases), and the corresponding Lean 4 declarations under `fm/lean/AnomalonCosmos/` and `ANA-000-PREGEN/lean4/`.
2. **What it does not support:** Independent formal verification of spoken transcript assertions, empirical generalization across unrecorded LLM runs, or closure of the open `OWE-05` external semantic license.
3. **Narrowest defensible claim:** Under `AuthorityEffect: None`, these six files organize the Pre-Genesis teaching exercises, transcript concepts, and `pre_genesis.ebnf` syntax while separating spoken analogies from checked Lean 4 theorems and declared `Terms`.
4. **Next test needed:** Replay `check_pre_genesis.py`, run `pytest` on `test_pre_genesis_grammar.py`, and run automated link, anchor, `Terms`, and Claim Hygiene checks across all files under `ANA-000-PREGEN/`.
