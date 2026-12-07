# Proposition 2 Dark-Copy Boundary (`CH-11`, `UM-07`, `SD-08`, `UMS-08`, and Genesis Rung-8 Disambiguation)

**AuthorityEffect:** None.

**Scope & Terms:** Zero-float Python (`int`, `bool`, `Fraction`), standalone Lean `4.33.0` (`import Init`, `0 Classical.choice`, `0 sorryAx`), and 2-provider PFP/COPP-v2 study of Proposition 2 (`U × {0, 1}`, [`paper.md`](../paper.md) §5, [`UnifiedPullbackObstruction.lean`](../lean4/UnifiedPullbackObstruction.lean)). Claims hold on declared **terms** (`Terms`, `supplies_terms`, `holds_on`); LLM outputs carry `AuthorityEffect: None`.

---

## 1. Identifier Disambiguation: `SD-08` (`#sd-08`), `CH-11`, `UM-07`, `UMS-08`, and Genesis Rung 8

| Identifier | Repository Location | Meaning & Status | Resolution Role |
| --- | --- | --- | --- |
| **`CH-11`** | [`paper_claim_ledger.md`](../paper_claim_ledger.md#ch-11) (`#ch-11`) | Shared-stalk coupling (`r(u)=1_X ∉ s(V₀)={0_X}` on `ω₁`) / `SM` against `(u,0)`. `OPEN_BRIDGE`. | Pointwise pullback (`U ×_X V`). |
| **`UM-07`** | [`paper_claim_ledger.md`](../paper_claim_ledger.md#um-07) (`#um-07`) | `9`-state `M_refl`, `GR-BIND`, and `C_D≈2.351246` leave `P_D=False` unexcluded without an added law. `OPEN_BRIDGE`. | Enactment / acquaintance boundary. |
| **`SD-08` (Chalmers)** | [`paper_claim_ledger.md`](../paper_claim_ledger.md#sd-08) (`#sd-08`), [`sustained_witnessed_difference_program.md`](sustained_witnessed_difference_program.md#advance-6--participant-continuity-algebra--adverbial-mode-separation-sd-07-sd-08) | Split into `SD-08A` (constitutive `(Q,W,F)` dark-copy, `OPEN_BRIDGE`), `SD-08B` (`LEAN4_CHECKED`), `SD-08C` (`OWE-10706`, `OPEN_BRIDGE`), `SD-08D` (two-arm transport/phase, `OPEN_BRIDGE`). | Enacted-process dark-copy frontier under `U`-factored transitions/kernels. |
| **`UMS-08`** | [`ultimate_mystery_synthesis.md`](ultimate_mystery_synthesis.md#6-consolidated-synthesis-ledger-and-final-four-point-summary) §6 (`UMS-08`) | Whether `SM` or non-null stalk coupling excludes `U × {0}` at `u`. `OPEN_BRIDGE`. | Synthesis row paired with `CH-11`, `UM-07`, `SD-08`. |
| **`SD-08` (Genesis Rung 8)** | [`tfq_0471_rung8_element_count_across_iso.md`](../../../dag/derivations/02_genesis/tfq_0471_rung8_element_count_across_iso.md) | Legacy `19L57G1` Rung 8 stutter/iso count (`CleanBasisIso` on `A×{0,1} ↔ B×{0,1}`). | Kept distinct from Chalmers `SD-08` (`#sd-08`). |

> **Provenance:** Packets [`prop2_dark_copy_escapes.yaml`](../packets/prop2_dark_copy_escapes.yaml) and [`prop2_dark_copy_adversary.yaml`](../packets/prop2_dark_copy_adversary.yaml) predate Wave 7–8 `SD-08` (`#sd-08`), so their raw prompts cite Genesis Rung 8 `SD-08`; both stay byte-preserved under [`prop2_dark_copy_swarm_receipt.json`](../evidence/prop2_dark_copy_swarm_receipt.json).

---

## 2. Product-Lift Boundary

The mechanized theorems check trace invariance on declared product terms and identify which pullback comparisons separate copies:

1. **Product-Extension Survival (`LEAN4_CHECKED`, `EXACT_PY_CHECKED`):** Lifting `9`-state `M_refl` (`18` states), `GR-BIND` tuples, lexical revision `ω₁`/`ω₂` (`"glowed" ↦ "haloed"`), and `CleanBasisIso` counts onto `U × {0,1}` keeps every trace identical across `false` and `true` (`lifted_mealy_dark_copy_invariant`, `mRefl_dark_copy_all_traces_invariant`, `gr_bind_separates_swapped_pairs_yet_dark_copy_invariant`, `sd08_cross_basis_count_invariant_preserves_dark_copy`).
2. **Pullback Underdetermination & Comparator Horn (`LEAN4_CHECKED`, `EXACT_PY_CHECKED`):** On `(U × Bool) ×_X V`, `FactorsThrough Prod.fst r` forces identical null lifts across `(u, false)` and `(u, true)` (`no_u_factoring_stalk_separates_dark_copy`) and `(U × Bool) ×_X V ≃ (U ×_X V) × Bool` (`pullback_product_rebracket_coexistence`). Separating one copy for common `(s, V₀)` forces `¬ FactorsThrough Prod.fst r` (`pullback_separation_entails_non_factoring_stalk`); if `r` factors through `phys : U -> P` and `phys c = phys u`, exclusion transfers to `c` (`physical_parity_stalk_preserves_null_lift`, `excluding_u_over_parity_excludes_comparator`).
3. **Quantifier & Stalk Refinements (`LEAN4_CHECKED`, `EXACT_PY_CHECKED`):** Excluding one `v₀ ∈ V₀` fails when `|V₀| ≥ 2` (`designated_null_vs_all_null_separation`, `FiniteCountermodel[D]`). At fixed `(s, V₀)`, exclusion is `r(u) ∉ s(V₀)` (`compatible_null_lift_iff_in_image`).
4. **Non-Product Coupling (`LEAN4_CHECKED`, `EXACT_PY_CHECKED`):** `FactorsAsProduct step readout ↔ PhysicalFactors step readout ∧ KeepsBit step` (`factors_as_product_iff_physical_and_keeps_bit`): `uFactoredStep stepU flipB` preserves physical traces (`e_flip_only_preserves_physical_traces`); `hiddenCoupledStep(u,b)=(b,b)` + `muteReadout=false` preserves emitted traces while failing `FactorsAsProduct` (`mute_readout_coupled_step_witness`); under `FullPhysicalReadout` (initial + 1-step exposing `u`), `PhysicalFactors ↔ FullTraceInvariant` and (given `KeepsBit`) `FactorsAsProduct ↔ FullTraceInvariant` (`physical_factors_iff_full_trace_invariant`, `product_factors_iff_full_trace_given_keeps_bit`).
5. **Wave 7–8 & Open Terms:** Proposition 2 covers weighted kernels (`dark_copy_preserves_all_protocol_distributions` in [UnifiedPullbackObstruction.lean](../lean4/UnifiedPullbackObstruction.lean); cf. [EnactedProcessCalculus.lean](../lean4/EnactedProcessCalculus.lean)) when lifted operations fix the bit and factor through `U`. `CH-11`, `UM-07`, `SD-08A/C/D`, and `UMS-08` stay `OPEN_BRIDGE`.

---

A phase hidden from a bystander can still affect a participant’s later measurement. Gemini Carbon’s four-phase example makes this operational difference explicit and shows why it leaves the constitutive-presence question open. [Phase records and the disturbance test](phase_records.md)

## 3. Systematic Evaluation of Non-Constitutive Candidate Escapes

| Candidate Escape Route | Lean `4.33.0` & Python Result | Countermodel / Premise Gap (`(task, comparison class, cost)`) |
| --- | --- | --- |
| **1. Re-probing (`X_reprobe`) & comparator** | `OBSTRUCTED` (`reprobing_invariance_countermodel`, `16/16` models) | *Task:* separate `subj_O` from dark lift via `r_reprobe` matching `comp_C`; *Class:* finite pullbacks with `r(subj_O)=r(comp_C)` and inhabited `(subj_O, vivid)`; *Cost:* `|U|+|X|+|V|=6`. Either `s(bot)=r(subj_O)` keeps `(subj_O, bot)` (`2/4`) or `s(bot)!=r(subj_O)` drops `(comp_C, bot)` (`2/4`). |
| **2. Indexical revision (`ω₁` vs `ω₂`)** | `OBSTRUCTED` (`referential_lexical_revision_separates_omega1_omega2_yet_preserves_dark_copy`) | *Task:* separate live `"glowed"->"haloed"` (`ω₁`) from `ω₂` on `U × {0,1}`; *Class:* `U`-factored lifts; *Cost:* `2×2×2 = 8` states. `ω₁ != ω₂` inside `U` (`AB-PHEN-01`) yet `false`/`true` match. |
| **3. `M_refl` (`S_refl × {0,1}`)** | `OBSTRUCTED` (`mRefl_dark_copy_all_traces_invariant`, `16,956` pairs) | *Task:* detect `PERTURB(.faultZ)` via `SELF_AUDIT` and separate `e=0,1`; *Class:* `Mealy (S_refl × Bool) ReflInput ReflOutput`; *Cost:* `18` states (`9×2`). Identical across all finite words in Lean and lengths `1..3` in Python. |
| **4. `GR-BIND` tuple incidence** | `OBSTRUCTED` (`gr_bind_separates_swapped_pairs_yet_dark_copy_invariant`) | *Task:* separate swapped pairs and `e=0,1`; *Class:* `U`-factored tuple readouts on `U × {0,1}`; *Cost:* `8` cases. Breaks flat-bag collision while staying identical across `false`/`true`. |
| **5. Organizational / fading qualia** | `OBSTRUCTED` (`coherence_clause_allows_unnoticed_gap_without_law`) | *Task:* force `siliconLevel != .bot` from `bioLevel=.vividRim` without a law; *Class:* `(bioLevel, siliconLevel, psychophysicalLaw, noticedShift)` obeying `(law && bio != sil) -> noticed`; *Cost:* `16` assignments (`2` witnesses). `(vividRim, bot, False, False)` satisfies coherence; this tests the implication with false antecedent (fixed-bit product lift supplies no `e`-changing replacement). |
| **6. Genesis `SD-08` (`CleanBasisIso`)** | `OBSTRUCTED` (`sd08_cross_basis_count_invariant_preserves_dark_copy`) | *Task:* transport `4` clean tuples across `A <-> B` under `U × {0,1}`; *Class:* lifted `(a,e)->(iso a,e)`; *Cost:* `16` states. Agrees across `A <-> B` and `e=0,1`. |
| **7. Non-product physical coupling** | `EQUIVALENCE` (`physical_factors_iff_full_trace_invariant`, `product_factors_iff_full_trace_given_keeps_bit`, `4,112` systems) | *Task:* separate `(u, false)` from `(u, true)` physically; *Class:* `(step, readout)` on `|U| in {1,2}` (`4,112` systems) and arbitrary `U`; *Cost:* `|U|+|X|+|V|=5` for `FiniteCountermodel[F]` (`hiddenCoupledStep` + `muteReadout`). Under `KeepsBit`, separating full-state traces equals `¬ FactorsAsProduct`. |

---

## 4. Bounded Two-Provider Swarm Summary (`AuthorityEffect: None`)

Executed via [`run_prop2_dark_copy_swarm.py`](../code/python/run_prop2_dark_copy_swarm.py) (allowlist `["openai", "sakana"]`, `max_retries=0`, SHA-256 digests in [`prop2_dark_copy_swarm_receipt.json`](../evidence/prop2_dark_copy_swarm_receipt.json)):

| Call ID | Role / Model | Mode / s | In / Out Tok | Harvested Output |
| --- | --- | --- | ---: | --- |
| `01_escapes_fugu_ultra` | Stage 1 · `sakana:fugu-ultra` | `high` / `372.750` | `1,710 / 7,570` | `OBSTRUCTED`; separated `SD-08` vs `UMS-08`; `e`-flip vs physical coupling. |
| `02_escapes_gpt62_astra` | Stage 1 · `openai:gpt-6.2-astra` | `high` / `66.141` | `2,058 / 2,514` | `(u,0) in U × {0,1}` vs `(u,bot) in U ×_X V`; `count != readout`. |
| `03_escapes_gpt62_sol` | Stage 1 · `openai:gpt-6.2-sol` | `high` / `65.953` | `2,048 / 5,071` | Pullback rebracketing; `AB_BIT_NOT_NULL_FIBRE`, `AB_FIXED_COPY_NOT_SWITCH`, `AB_LABEL_CHANGE_NOT_PHYSICAL_COUPLING`. |
| `04_adversary_fugu_ultra` | Stage 2 · `sakana:fugu-ultra` | `high` / `1,152.063` | `1,519 / 17,422` | `FiniteCountermodel[A..F]`; `PhysicalFactors` vs `ProductFactors`, `FullO` iff, `AB_CAND_FIXED_NULL_QUANTIFIER`. |
| `05_adversary_gpt62_sol` | Stage 2 · `openai:gpt-6.2-sol` | `high` / `116.875` | `1,700 / 10,110` | `fullIff`, `hiddenCase`, multi-null `V₀` witness. |
| `06_adversary_gpt62_astra` | Stage 2 · `openai:gpt-6.2-astra` | `high` / `183.203` | `1,710 / 10,627` | Audited `AB-PHEN-01..08`, `AB-MINED-01..06`, `Non-U-factoring` vs `s/V₀`. |
| `07_triage_gpt54_mini` | Stage 3 · `openai:gpt-5.4-mini` | `low` / `7.578` | `4,889 / 1,186` | Normalized 6 deep responses (`0` new math claims). |
| `08_hygiene_gpt4o_mini` | Stage 3 · `openai:gpt-4o-mini` | `none` / `2.313` | `1,439 / 151` | Pre-screened summary (`0` hygiene/`Terms` hits). |

Checked in [`Prop2DarkCopyResolution.lean`](../lean4/Prop2DarkCopyResolution.lean) (`30` theorems: `22 []`, `8 [propext]`, `0 Classical.choice`, `0 sorryAx`) and [`prop2_dark_copy_audit.py`](../code/python/prop2_dark_copy_audit.py) (`9/9` tests, `0` floats).

---

## 5. Four-Point Claim Hygiene Summary

1. **Supports:** `U × {0,1}` preserves traces of `M_refl`, `GR-BIND`, `ω₁`/`ω₂`, and `CleanBasisIso`; for fixed `(s, V₀)`, differing null availability forces differing stalk values and transfers across parity-matched comparators; full-state trace invariance matches `PhysicalFactors` (`FactorsAsProduct` under `KeepsBit`).
2. **Does not support:** Refuting `U × {0,1}` for a physical duplicate, closing `CH-11`, `UM-07`, `SD-08A/C/D`, or `UMS-08`, comparator panpsychism, or treating LLM outputs (`AuthorityEffect: None`) as verified.
3. **Narrowest claim:** Without an independent constitutive/psychophysical law (or rejecting duplicate product factorization `U × {0,1}`), no `U`-factoring physical, self-auditing, tuple-binding, re-probing, coherence, or cross-basis-count constraint separates `(u, false)` from `(u, true)`, keeping `CH-11`, `UM-07`, `SD-08`, and `UMS-08` at `OPEN_BRIDGE`.
4. **Next test needed:** Run `lean experiments/chalmers/lean4/Prop2DarkCopyResolution.lean`, `py -3.12 experiments/chalmers/code/python/prop2_dark_copy_audit.py -v`, and `py -3.12 experiments/chalmers/code/python/check_unified_package.py --verify-history` offline.
