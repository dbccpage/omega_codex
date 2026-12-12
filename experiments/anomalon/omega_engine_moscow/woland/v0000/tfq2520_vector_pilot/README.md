# `experiments/swarm3/tfq2520_vector_pilot` — Cross-Corpus Vector Retrieval + Woland Pilot on `tfq_2520`

This experiment runs an end-to-end retrieval, falsification, Lean 4 / Rust verification, and Woland Trial/Operad-bundle pilot on the open `omega_codex` node [`tfq_2520_ops_lean_gap.md`](file:///c:/Users/a343o/source/repos/omega_codex/dag/derivations/36_foc035_observer_presheaf/tfq_2520_ops_lean_gap.md) (`OPS-LEAN-GAP`, stage `OBSERVER_PRESHEAF`, status `OPEN`) and its companion witness obligation [`tfq_2513_ops_z2_witness_false_negatives.md`](file:///c:/Users/a343o/source/repos/omega_codex/dag/derivations/36_foc035_observer_presheaf/tfq_2513_ops_z2_witness_false_negatives.md) (`OPS-Z2-WITNESS-FALSE-NEGATIVES`).

Per [`experiments/README.md`](file:///c:/Users/a343o/source/repos/omega_codex/experiments/README.md), everything in this folder has **`AuthorityEffect: None`** and nothing here promotes a DAG node or mutates `dag/`, `atlas/`, `lean4/`, `code/rust/`, or `anomalon/`.

---

## 1. Terms (`holds_on`) & Source Receipts

- **Declared `Terms` for this pilot slice:**
  1. Scenario outcomes are restricted to finite discrete Bell `(2,2,k)` covers (`k = 2` or `k = 4`) and 3-context path/triple covers.
  2. Weighted empirical models carry exact integer counts (`Nat`/`Int`) or exact reduced rationals (`Rat { num, den : i128 }`, denominator `> 0`, zero floats).
  3. Lean checks are compiled with pinned toolchain `leanprover/lean4:v4.33.0` core only (zero Mathlib, zero `sorry`, zero `Classical.choice`, zero `native_decide`).
  4. Retrieved external papers are treated strictly as untrusted source proposals until host checks replay them against explicit support tables.
- **Anchored Source Revisions:**
  - `omega_codex` `HEAD`: `591be97e7832fdd69ca10eff9d95fe0559487361`
  - Existing Lean imports reused: [`LggrFiniteResults.lean`](file:///c:/Users/a343o/source/repos/omega_codex/lean4/FiniteQuantum/LggrFiniteResults.lean) and [`ObserverPresheafReceiptLimits.lean`](file:///c:/Users/a343o/source/repos/omega_codex/lean4/ObserverPresheaf/ObserverPresheafReceiptLimits.lean)
  - OpenAI Vector Stores queried: `vs_6afe8c5b70008191b26eb42c46186f49` (`anomalon_vec_store_001`) and `vs_6aff20e304608191aae6483eab1d590b` (`anomalon_vec_store_002`)
  - Astra 6.2 Responses API ID: `resp_0abd5238037525eb006aff698abd9487d29ab31f98ec8d795b` (`gpt-6.2-astra`, `input_tokens=40881`, `output_tokens=3103`, `total_tokens=43984`)

---

## 2. Retrieved Documents & Host-Reproduced Findings

Full retrieval metadata (`43` distinct `file_id`s across both vector stores, every entry carrying an exact 64-hex `sha256`) is logged in [`retrieved_files_manifest.json`](file:///c:/Users/a343o/source/repos/omega_codex/experiments/swarm3/tfq2520_vector_pilot/retrieval/retrieved_files_manifest.json) and [`triage_ledger.jsonl`](file:///c:/Users/a343o/source/repos/omega_codex/experiments/swarm3/tfq2520_vector_pilot/retrieval/triage_ledger.jsonl). Key promoted records:

| Corpus | `file_id` | Filename | `sha256` (prefix) | Role in Pilot |
|---|---|---|---|---|
| `ana_library` | `file-NYc6ZxKBSDg9c3miChfK4B` | [`LIB-001079_1701________________.md`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/swarm3/tfq2520_vector_pilot/retrieval/retrieved_files_manifest.json) | `3640824b1584...` | Caru (2017, arXiv:1701.00656v1) `(2,2,4)` Table 1 counterexample + Section 4 Z-path audit |
| `ana_library` | `file-J9CpPoXDbNdy4UKcMAymCc` | [`LIB-001097_1807________________.md`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/swarm3/tfq2520_vector_pilot/retrieval/retrieved_files_manifest.json) | `cb939ca2baf2...` | Caru (2018, arXiv:1807.04203) joint-model false-positive context |
| `omega_codex` | `file-Yac9JAj13EBdFA4k1uohe1` | `tfq_2520_ops_lean_gap.md` | `b9fca224c2fd...` | Primary owed node specification (`OPS-LEAN-GAP`) |
| `omega_codex` | `file-6suBiAAZ6NoQg62u6HLjJp` | `tfq_2513_ops_z2_witness_false_negatives.md` | `9a65df05ba45...` | Open `Z2` silent-witness obligation |
| `tfqm` | `file-4XCkZQiuBLmGcETyAujvGn` | `tfq_2508_ops_nge_not_contextuality.md` | `19f384fd8a77...` | Arc-cover `NoGlobalExtension` separation reference |

### Two Host-Reproduced Defects Caught During Critique

1. **Literal Section 4 Subscript Defect (`LIB-001079` p. 8):** Section 4 writes the Z-path for `s0 = (a1, b1) -> (0, 0)` as `{s0, (a2,b1)->(0,0), (a2,b2)->(0,1), [(a1,b1)->(1,1)] - [(a1,b1)->(1,0)] + [(a1,b1)->(0,0)]}`. Both [`caru_section4_literal_subscript_refuted`](file:///c:/Users/a343o/source/repos/omega_codex/experiments/swarm3/tfq2520_vector_pilot/lean4/ObserverPresheafPilot.lean#L649-L651) and [`test_negative_control_caru_section4_literal_subscript_rejected`](file:///c:/Users/a343o/source/repos/omega_codex/experiments/swarm3/tfq2520_vector_pilot/rust/tests/pilot_verification.rs#L130-L145) reject this literal transcription because `(1, 0)` is absent (`0`) from `S_{a1,b1}`; moving the triple to `(a1, b2)` yields an exact valid `F_Z S` and `F_{Z_2} S` compatible family.
2. **Cohomological False Negative Even in Probabilistic No-Signalling `(2,2,4)` (`tfq_2520` / `tfq_2513`):** The integer-weighted distribution `caru10` (divisor `10`, rational entries `(3/10, 1/5, 1/5, 3/10)` on `(a1,b1)`, etc.) satisfies `delta0 e = 0` (`NoSignalling`), has `22` positive cells matching Appendix A Table 1, has an explicit `{-1, 0, 1}` compatible family in both `F_Z S` and `F_{Z_2} S` anchored at **every one of the 22 allowed local sections**, yet has **`0 / 256` global assignments** and exact dual LP witness `⟨y, e⟩ = 0/1`, `min_g (A^T y)_g = 1/1` (`NCF(e) = 0`).

---

## 3. Verified Formal Artifacts & Reproducible Commands

- **Lean 4.33.0 Core Module:** [`ObserverPresheafPilot.lean`](file:///c:/Users/a343o/source/repos/omega_codex/experiments/swarm3/tfq2520_vector_pilot/lean4/ObserverPresheafPilot.lean) (`20` exported theorems; `#print axioms` reports only `no axioms`, `[propext]`, or `[propext, Quot.sound]` — zero `sorryAx`, zero `Classical.choice`, zero `native_decide`):
  - `delta0_eq_zero_iff_noSignalling` (`[propext]`): `(∀ edge x, delta0 e edge x = 0) ↔ NoSignalling e` for any `BellModel k`.
  - `delta1Triple_comp_delta0Triple_eq_zero`, `coboundary_shift_diff_eq` (`[propext, Quot.sound]`): `delta1 (delta0 alpha) = 0` and coboundary-shift invariance on the 3-context triple nerve (`tfq_2509`).
  - `zero_cocycle_blind_on_bell2` (`[propext, Quot.sound]`): both `bellNC2` (globally supported) and `prBox2` (no global section across `16` assignments) satisfy `delta0 = 0` (`tfq_2510`).
  - `strongContextuality_iff_no_positive_subdist` (`[propext]`) and `no_positive_joint_meas_of_strongContextuality` (`[propext, Quot.sound]`, connecting directly to `LggrFiniteResults.Meas`): empty global support iff every pointwise-feasible noncontextual weight vanishes (`tfq_2504`, `tfq_2520`).
  - `maximal_family_unique_global_extension` (`no axioms`) and `arc_cover_nge_witness_counts` (`[propext]`): every maximal-cover matching family glues uniquely, while on `bellNC2`'s arc cover `2` of `4` matching families have `NoGlobalExtension` (`tfq_2506`–`tfq_2508`).
  - `caru10_pos_iff_table1`, `caru10_mass_ten`, `caru10_noSignalling`, `caru10_strongly_contextual`, `caru10_every_feasible_meas_mass_zero`, `caru_section4_literal_subscript_refuted`, `caru_all_22_sections_check`, `caru10_all_22_sections_extend_in_FZ_and_FZ2`, and `naive_cohomological_completeness_refuted` (`[propext]` / `[propext, Quot.sound]` / `no axioms`).
- **Standalone Zero-Float Rust Crate:** [`Cargo.toml`](file:///c:/Users/a343o/source/repos/omega_codex/experiments/swarm3/tfq2520_vector_pilot/rust/Cargo.toml), [`lib.rs`](file:///c:/Users/a343o/source/repos/omega_codex/experiments/swarm3/tfq2520_vector_pilot/rust/src/lib.rs), [`pilot_probe.rs`](file:///c:/Users/a343o/source/repos/omega_codex/experiments/swarm3/tfq2520_vector_pilot/rust/src/bin/pilot_probe.rs), [`pilot_verification.rs`](file:///c:/Users/a343o/source/repos/omega_codex/experiments/swarm3/tfq2520_vector_pilot/rust/tests/pilot_verification.rs) (`8/8` integration tests pass offline, including `vorobev_path3_glue`, `is_gyo_acyclic`, exact `Rat` dual LP certificate, and positive/signalling mutations).
- **Woland `Trial` & Candidate Operad Bundle:** [`trial_receipt.json`](file:///c:/Users/a343o/source/repos/omega_codex/experiments/swarm3/tfq2520_vector_pilot/operad_bundle/trial_receipt.json), [`witness_record.json`](file:///c:/Users/a343o/source/repos/omega_codex/experiments/swarm3/tfq2520_vector_pilot/operad_bundle/witness_record.json), [`woland-cech-vanishing-not-global-section.md`](file:///c:/Users/a343o/source/repos/omega_codex/experiments/swarm3/tfq2520_vector_pilot/operad_bundle/woland-cech-vanishing-not-global-section.md), [`woland-cech-vanishing-not-global-section.json`](file:///c:/Users/a343o/source/repos/omega_codex/experiments/swarm3/tfq2520_vector_pilot/operad_bundle/woland-cech-vanishing-not-global-section.json), [`candidate_antibody_attachment.json`](file:///c:/Users/a343o/source/repos/omega_codex/experiments/swarm3/tfq2520_vector_pilot/operad_bundle/candidate_antibody_attachment.json), and [`retrieval_provenance.json`](file:///c:/Users/a343o/source/repos/omega_codex/experiments/swarm3/tfq2520_vector_pilot/operad_bundle/retrieval_provenance.json):
  - `Trial`: `arm="vector_store_woland_pilot"`, `task="tfq_2520"`, `success=true`, `failures_reproduced=2`, `defect_reduction=2`, `final_defects=0`, `tokens=43984`, `wall_seconds="91.7847785"`, `cost_usd="0.000000"` (`gpt-6.2-astra` pricing unpinned; exact token counts kept).
  - Self-digestion Verdict: `status="CANDIDATE"`, `reason="SINGLE_RUN_SUPPORT"`, `fires_in=1` across `2` corpus runs; validated against `oewas.typed-capability.v1` (`woland.digested_guidance.v1`, `authority_effect="None"`), plus `CANDIDATE_ANTIBODY` (`human_thymus_admitted=false`).

### Offline Verification Command (Zero API Keys Required)

```powershell
pwsh -NoProfile -File experiments/swarm3/tfq2520_vector_pilot/harness/verify_pilot.ps1
```

---

## 4. Claim Hygiene Summary

1. **What it supports:** Under finite Bell `(2,2,k)` presheaf and 3-context path `Terms`, Lean `4.33.0` core checking and exact-rational Rust tests support the coboundary equivalence `delta0 e = 0 ↔ NoSignalling e`, strong-contextuality weight collapse, maximal-cover vs arc-cover gluing separation, Vorob'ev 3-path gluing, rejection of the literal `LIB-001079` Section 4 subscript `(a1,b1)->(1,0)`, an explicit denominator-`10` `(2,2,4)` no-signalling model where all `22` local sections extend over both `Z` and `Z_2` while global support is empty (`NCF = 0`), and schema-valid Woland `Trial` + single-run `CANDIDATE` operad serialization traced to `43` logged vector-store `file_id`s.
2. **What it does not support:** It does not discharge arbitrary `n`-measurement / `m`-context general presheaf equivalences for `tfq_2520` (`OPS-NCF-LHV-EQUIVALENCE`, general arbitrary-hypergraph Vorob'ev theorem + converse), does not link `code/rust/lggr/` directly to a promoted DAG node, does not make `cech-vanishing-not-global-section` an `ADMITTED` cross-run rule (`MIN_SUPPORT_RUNS = 2`), and does not establish token pricing or cost-per-defect comparisons across model families.
3. **The narrowest defensible claim:** Cross-corpus OpenAI vector retrieval (`vs_6afe8c5b70008191b26eb42c46186f49` + `vs_6aff20e304608191aae6483eab1d590b`) combined with host Lean `4.33.0` / exact-rational Rust checks reproduced two finite defects on `tfq_2520`/`tfq_2513` (`LIB-001079` Section 4 subscript violation and `(2,2,4)` `F_Z`/`F_{Z_2}` false-negative counterexample), verified `20` bounded core Lean theorems (`{propext, Quot.sound}` only) and `8` Rust tests, and recorded a schema-valid exact-rational `Trial` (`43,984` tokens, `91.7847785 s`) and single-run `CANDIDATE` operad bundle (`AuthorityEffect: None`).
4. **The next test needed:** Run a second independent pilot on another owed `omega_codex` node (such as [`tfq_2513`](file:///c:/Users/a343o/source/repos/omega_codex/dag/derivations/36_foc035_observer_presheaf/tfq_2513_ops_z2_witness_false_negatives.md) general parity-holonomy vs LP comparison or `M17` / [`DER-10568`](file:///c:/Users/a343o/source/repos/omega_codex/PLAN.md#L3466-L3471) `CognitiveWarfare.UnitCatalogue`) over the same vector-store + Woland harness, pin `gpt-6.2-astra` pricing rates, and test whether `cech-vanishing-not-global-section` fires cleanly or misses in a genuinely independent second run before considering multi-run operad acceptance or formal DAG promotion into `lean4/` and `code/rust/`.
