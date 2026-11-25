# Noncancelling Boundary Semantics and Classical Computation Terms in Omega Codex

**Status:** Mechanized kernel checked (`Lean 4.33.0`, `import Init` only, `54` theorems, `0 sorryAx`, `0 Classical.choice`) + Host-executed Coloured Operad & Thymus PFP campaign (`Waves 1–4`, `vs_6b06e5c94f448191bf41f8880f83ebbf`)  
**AuthorityEffect:** `None` (operational specification, formal kernel, and recorded evidence; does not unilaterally promote parent repository tracks or certify external physical hypotheses)

---

## Executive Answer

The most exact mathematical result established here narrows the textbook headline:

> **Zero-sum-freedom characterizes noncancelling additive boundary semantics: a finite aggregate has nonzero support iff at least one contributing weight is nonzero.**

In Omega Codex (`U0 -> Layer 9`), a computation claim is assessed on four declared `Terms`:

$$\text{Classical Boundary Terms} \;\equiv\; \Big(\underbrace{T_1\text{: Carrier License \& Operational Encoding}}_{\text{propositional coverage } + \text{ DecidableEq } X},\;\underbrace{T_2\text{: Local Rewrites, Causal Interchange \& Priced Supply}}_{\text{grammar } \perp \text{ cost}},\;\underbrace{T_3\text{: CommAddMonoid \& Zero-Sum-Free Coefficients}}_{\text{noncancelling aggregation vs readout}},\;\underbrace{T_4\text{: Boundary Map \& Observable Mode}}_{\text{endpoint vs history}}\Big)$$

Within this declaration:

1. **Before bits (`T1` — propositional vs operational):** A bare fixed-point-free involution $p : X \to X$ (`U0` / inscription `<>`) supplies neither `0/1` names, `DecidableEq X`, nor whole-carrier coverage. Propositional `OrbitCovers X a p` (`∀ x : X, x = a ∨ x = p a`) gives two-point reading existence (`orbit_covers_iff_two_point_readings`), while an executable encoder `encodeCarrierBool : X → Bool` with roundtrip inverse (`operational_carrier_equiv_bool`) requires an `OperationalCarrierLicense` supplying `DecidableEq X` alongside `OrbitCovers`.
2. **Local rules, causal quotient, and priced resources (`T2`):** Finite local rewrite rules generate schedules quotiented modulo disjoint commuting interchanges (`InterchangeEqv` / `HistoryEqv`). Overlap supplies no automatic disjoint-interchange justification (even though overlapping updates can commute in particular systems). Finite-state iteration on `Fin n` repeats within `n` steps (`finite_state_iter_repeats`), while an unbounded counter `natIter (· + 1) 0` never repeats (`unbounded_counter_no_repeat`); fresh ancillas and erasures carry explicit prices or retained records, and allowed program grammar stays independent of step cost.
3. **Why `ZeroSumFree` governs noncancelling boundary aggregation — and not physical substrate (`T3`):** Pushing weights $w$ over finite fibres of a boundary map $q : E \to B$ in a commutative additive monoid `M : CommAddMonoid S`, $(q_* w)(b) = \sum_{e:\,q(e)=b} w(e)$, commutes with faithful Boolean support **iff** `M` is zero-sum-free (`pushforward_comm_monoid_support_iff_zero_sum_free`). Wait: **cancellation can move between aggregation (`T3`) and readout (`T4`)**! In `z_vs_natPair_readout_shift`, the classical calculation `1 + (-1) = 0` uses signed `Int` (cancelling at aggregation), whereas storing positive and negative channels separately in `Nat × Nat` (`natPairMonoid`) is zero-sum-free (`(1, 0) + (0, 1) = (1, 1) ≠ (0, 0)`) and cancels only at postponed readout `diffReadout (p, n) = p - n = 0`. Thus `ZeroSumFree` classifies a **presentation of noncancelling boundary semantics** rather than a metaphysically separate machine kind.
4. **Where relaxation of `T3` sits relative to Quantum Computation (`T3 -> QM`):** Dropping `ZeroSumFree(M.zero, M.add)` permits nonzero additive cancellation (`Int`, $\mathbb{Z}[i]$, $\mathbb{Z}[\zeta_{2^n}]$) before readout — admitting interference without assuming $\mathbb{C}^N$ — while full quantum computation additionally requires gate-composition laws, admissible gate sets, adjoint/unitary structure, probabilistic readout normalization, and a uniform circuit grammar and cost model.
5. **Boundary map & quotient composition (`T4`):** Through `pushforward_comp`, composable projections `E →[q] B →[f] C` whose intermediate carrier `bs` is duplicate-free and contains the image of the source carrier under `q` (`∀ e ∈ carrier, q e ∈ bs`) satisfy `(f ∘ q)_* w = f_* (q_* w)`. In `swap1212_schedule_vs_class_pushforward`, pushing unit `Nat` weights across `Swap2` schedules `[[0, 2], [2, 0]]` on `"1212"` via causal equivalence (`InterchangeEqv [0, 2] [2, 0]`) yields weight `2` at endpoint `"2121"` from `2` schedules inside `1` causal class. An observable respects its declared quotient only if compatible on identified representatives or aggregated over fibres when nonzero-weight histories contribute.

---

## 1. Document Roles Within `experiments/z_jhc`

Several drafts and tools coexist in `experiments/z_jhc` and carry distinct certification roles (without conflating hypothesis prose with checked Lean proofs):

| Role | Artifacts | Scope & Status |
|---|---|---|
| **Philosophical Hypothesis Drafts** | [what_is_computation.md](pfp_classical_computation/what_is_computation.md), [what_is_classical_computation.md](pfp_classical_computation/what_is_classical_computation.md) | Uncertified companion prose drafts for human review; `what_is_computation.md` withdraws an earlier draft treating the 4-slot spec as a cosmological permit rather than descriptive assessment terms. |
| **Operational PFP Specification** | [workflow_classical_computation.yaml](pfp_classical_computation/yaml/workflow_classical_computation.yaml), [operad_catalog.yaml](pfp_classical_computation/yaml/operad_catalog.yaml), `yaml/packets/` | Two-level PFP packet/stage schemas (`11` stages in [packet.yaml](pfp_classical_computation/packet.yaml)), Thymus screening rules, and `WF56` `10`-operation typed catalogue. |
| **Formal Kernel (`Lean 4.33.0`)** | [ClassicalComputationDefinitive.lean](pfp_classical_computation/lean4/ClassicalComputationDefinitive.lean) | Standalone (`import Init` only) `54`-theorem check (`10` zero-axiom `[]`, remaining `[propext]` / `[propext, Quot.sound]`, `0 Classical.choice`, `0 sorryAx`). Compiled locally; not inside CircleCI's 3-module `lean` job. |
| **Host Pipeline & Committed Evidence** | [oracles.py](pfp_classical_computation/pfp_cc/oracles.py), [operad_runner.py](pfp_classical_computation/pfp_cc/operad_runner.py), [evidence/](pfp_classical_computation/evidence/), [replay_fixtures/](pfp_classical_computation/evidence/replay_fixtures/) | Zero-float host validators, isolated Lean wrapper compiler, Wave `1–4` receipts (`$3.870596` priced OpenAI/Sakana subtotal; `nvidia`/`groq`/`cerebras` unreported), and `3` sanitized self-contained offline replay fixtures. |

---

## 2. Countermodels Carrying the Mathematical Distinctions

A separate lexical substring gap audit ([textbook_definition_audit.json](pfp_classical_computation/evidence/textbook_definition_audit.json)) checks whether sampled definitions in [classical_computation_definitions.md](classical_computation_definitions.md) mention words such as `orbit`, `ancilla`, `grammar`, and `quotient` (`5/7` lexical gaps flagged). Because substring absence can be masked by vocabulary alone, the mathematical distinctions rest on explicit countermodels rather than lexical counts:

1. **Unanchored Free Involution / Missing Coverage (`T1`, Rank 19):** On `Fin 4` with `fin4TwoCycle = [1,0,3,2]` anchored at `0`, iterates satisfy `orbitWalk_parity` (`step 6 = 0`, `step 7 = 1`) and stay inside `{0, 1}`, refuting `OrbitCovers` (`fin4TwoCycle_orbit_unreached`). Even with `OrbitCovers`, extracting `encode : X → Bool` requires `[DecidableEq X]` (`OperationalCarrierLicense`).
2. **Chart 2-Colorability Without Partner Descent (`T1`, Rank 24):** **Triangle** (`triangleFam`) is neither 2-colorable (`false`) nor supports partner descent (`false`); **Square** (`squareCompetingFam`) is 2-colorable (`[F,T,F,F]`) yet fails partner descent (`false` via linked poles `(0,F)` and `(3,F)` having inequivalent opposites in `squareQ`); **Isolated** (`isolatedChartFam`) satisfies both (`true`, `true`).
3. **Disjoint Commutation vs Overlapping Rewrites (`T2`, Rank 20):** On `"1212"`, `[0, 2]` and `[2, 0]` reach `"2121"` via `disjoint_swaps_commute` and satisfy `InterchangeEqv [0, 2] [2, 0]` with `lists_equal = false`. On `"1122"`, offset `1` followed by offset `2` reaches `"1221"`, whereas offset `2` cannot fire initially, supplying no commuting diamond (`commutes = false`).
4. **Finite-Support Wire Parity vs `everywhereFlip` (`T2`, Rank 25):** Toggling `["101","01","101","11","01"]` cancels even duplicates modulo `2` to `["11"]` (`canonSupport_preserves_action`). Any finite list `L` leaves the all-zero word of length `maxWordLen L + 1` unchanged (`M = 3 → "0000"`), whereas `everywhereFlip` flips every bit (`everywhereFlip_not_finite_wire`).
5. **Finite-State Completeness vs Arbitrary Prefix Scan (`T2`/`T4`, Rank 22):** Arbitrary bounded checking (`findGeneratorMismatch_none_spec`) establishes equality only for `k < bound` (`genPrefixA` vs `genPrefixB` agree for `k < 15` and diverge at `15`). Scanning all `g1.states * g2.states` product states yields `∀ k, fsEmit g1 k = fsEmit g2 k` via constructive pigeonhole repetition (`fsGen_product_scan_complete`, checked with `fin_pigeonhole_repeat` and `0 Classical.choice`), illustrated finitely by `6`-cycle vs `4`-cycle generators (`g6_g4_product_bound = 24`, `first_mismatch_step = 3`).
6. **Finite-Transcript Information Limit (`T4`, Rank 27):** Any terminating `QueryTree S` reading a dyadic thread on `[0, 3, 5, 9]` produces the identical result on a twin thread flipped at index `max + 1 = 10`, obstructing faithful realization without retained thread access (`no_finite_transcript_realizer`).
7. **Associativity & Monoid Laws Beyond Binary Support (`T3`, Finding #3):** The earlier binary signature (`add zero zero = zero`, `ZeroSumFree`) suffices for two-element support (`pushforward_support_iff_zero_sum_free`), yet fails 3-element regrouping as shown constructively by `nonAssoc3_zero_comm_zsf_but_not_assoc` (`0` identity, commutative, `ZeroSumFree`, with `(1 + 1) + 2 = 1 ≠ 2 = 1 + (1 + 2)`). Upgrading `ClassicalComputationTerms` to carry `monoid : CommAddMonoid M` supplies full associativity, commutativity, and identity for order-independent `pushforward` and `pushforward_comp`.

### 2.1 Zero-Sum-Free Classification Table (`T3`)

| Weight Monoid | Additive Identity | `ZeroSumFree` / Faithful Support | Minimal Two-Element Witness / Note | Lean / Host Status |
|---|---|---|---|---|
| `Bool_OR` | `false` | `true` | `false \|\| false = false`, rest `true` | `bool_or_zero_sum_free` (`[propext]`) |
| `Nat_Add` | `0` | `true` | `x + y = 0 ⇒ x = 0 ∧ y = 0` | `nat_add_zero_sum_free` (`[]`) |
| `Nat × Nat` (`natPairMonoid`) | `(0, 0)` | `true` | Componentwise `(0, 0)`; cancellation shifts to readout `p - n` | `natPair_zero_sum_free` (`[propext]`) |
| `Tropical_Nat_Min` | `none` ($\infty$) | `true` | `min(∞, ∞) = ∞`; any finite entry stays finite | `tropMin_zero_sum_free` (`[propext]`) |
| `Int_Add` | `0` | `false` | `1 + (-1) = 0` | `int_add_not_zero_sum_free` (`[]`) |
| `F2_XOR` | `false` | `false` | `true XOR true = false` | `xor_not_zero_sum_free` (`[]`) |
| `Z_i_Add` ($\mathbb{Z}[i]$) | `(0, 0)` | `false` | `(1, 0) + (-1, 0) = (0, 0)` (or `(0, 1) + (0, -1) = 0`) | `gi_not_zero_sum_free` (`[]`) |
| `Z8_Cyclotomic_Add` ($\mathbb{Z}[\zeta_8]$) | `(0, 0, 0, 0)` | `false` | `(1, 0, 0, 0) + (-1, 0, 0, 0) = 0` | Checked in `VS_01` host oracle & Lean bridge |

*(Full multiway grammar/output-length separation remains in [WitnessedOccurrenceCost.lean](../../lean4/Computation/WitnessedOccurrenceCost.lean), [MultiwayCausalInvariance.lean](../computation/from_u0_to_computation/lean4/FromU0ToComputation/MultiwayCausalInvariance.lean), and [BoundaryProjectionBridge.lean](../../lean4/Computation/BoundaryProjectionBridge.lean); nonzero classical pushforward weights alone do not establish bounded-error complexity classes such as `BPP`.)*

---

## 3. Grade 5 Campaign Solutions (`OWE-05`, `OWE-350`, `OWE-10` — Ranks 19, 20, 22, 24, 25, 27)

All six aligned finite targets from [next_15_targets.md](../grade5_campaign/next_15_targets.md) are checked constructively in [ClassicalComputationDefinitive.lean](pfp_classical_computation/lean4/ClassicalComputationDefinitive.lean) and executable host oracles. Parent `OWE` tracks stay **`OPEN`** as independently confirmed in `gpt-6.2-astra`'s vector-store red-team review ([wave4_vector_store_receipt.json](pfp_classical_computation/evidence/wave4_vector_store_receipt.json)).

| Track & Rank | Target Summary | Concrete Witness & Lean Status | Parent Track Status |
|---|---|---|---|
| **OWE-05 / Rank 19** | `fin4TwoCycle` orbit parity vs `OrbitCovers` | `step 6 = 0`, `step 7 = 1`, `orbitCovers_fin4 = false` (`fin4TwoCycle_orbit_unreached`); operational decoder added (`operational_carrier_equiv_bool`). | **OPEN** — native whole-$X$ coverage and reading binding. |
| **OWE-05 / Rank 24** | 2-colorability vs partner descent | Triangle `(F, F)`, Square `(T, F)`, Isolated `(T, T)` (`squareCompetingFam_no_descended_partner`). | **OPEN** — same parent `OWE-05` gap. |
| **OWE-350 / Rank 20** | Local `Swap2` interchange & overlap | `"1212"` moves `[0,2]`/`[2,0]` give `"2121"` (`lists_equal=false`, `InterchangeEqv=true`), composed in `swap1212_schedule_vs_class_pushforward`; `"1122"` pair `(1,2)` `commutes=false`. | **OPEN** — native `R7` primitive transport & encode/decode. |
| **OWE-350 / Rank 25** | Finite wire support vs `everywhereFlip` | `["101","01","101","11","01"]` canonizes to `["11"]`; `"0000"` escapes `M = 3` (`everywhereFlip_not_finite_wire`). | **OPEN** — same `OWE-350` transport gap. |
| **OWE-10 / Rank 22** | Finite-state generator scan & completeness | Prefix `[0..14]` divergence at `15`; `g6`/`g4` mismatch at `3` within `24`; `fsGen_product_scan_complete` establishes `∀ k` equality when `m * n` scan returns `none`. | **OPEN** — unrestricted ambient thread completion. |
| **OWE-10 / Rank 27** | Finite transcript vs twin thread | Queried `[0,3,5,9]` gives minimal beyond-query flip `10` (`no_finite_transcript_realizer`); lazy thread retention defeats this specific obstruction. | **OPEN** — requires completeness/continuity/shrinking prefix fibres. |

---

## 4. Empirical PFP Workflow Architecture, Verification Hardening, & Results

The workflow `WF_ZJHC_CLASSICAL_COMPUTATION` ([workflow_classical_computation.yaml](pfp_classical_computation/yaml/workflow_classical_computation.yaml)) routes proposals through one unified verification entrypoint (`evaluate_raw_reply`) shared by both live dispatch and offline replay (`replay_run_directory`):

- **Hardened Verification Gates (Post-PR #580 Review):**
  - *Unified Replay & Checker Versioning:* Both dispatch and replay execute local JSON Schema validation (`validate_json_schema`), exact zero-float `Int`/`F2_XOR`/`Z[i]` cancellation checks, full repository document citation resolution (`verify_corpus_citation_exists`), and isolated Lean 4.33.0 compilation. Replay enforces exact `checker_digest` equality (`CHECKER_VERSION_MISMATCH` on drift), removes silent checker auto-upgrades, and provides an explicit non-destructive `revalidate_run_directory` path (`omega.pfp.revalidation-receipt.v1`).
  - *Host-Owned Lean Type Wrapper & Subprocess Isolation:* `verify_lean_snippet` permits `import Init` only, rejects `#eval`/`#exec`/`IO`/`System`/`Lean.`/`sorry`/`axiom` statically, compiles candidates against host-owned theorem signatures (`HostVerifyWrapper`) via the resolved direct toolchain compiler (`elan which lean`) in a stripped environment with scoped `TEMP`/`TMP`/`cwd`, and records `lean_version`, `candidate_sha256`, and `wrapper_sha256`.
  - *Dynamic Operad Binding (`WF56`):* `audit_operad_catalog` resolves and tests the `host_body` named by every operation in [operad_catalog.yaml](pfp_classical_computation/yaml/operad_catalog.yaml) (`10/10` `HOST_VERIFIED` across all implemented bodies, plus negative control `coincidental_swap_decoy` `REFUSED`), turning unimplemented or decoy bindings into hard failures ([operad_catalog_audit.json](pfp_classical_computation/evidence/operad_catalog_audit.json)).
  - *Per-Campaign Budget Ledger:* `BudgetLedger` tracks settled spend plus open `RESERVED` estimates across all providers, refuses unreported-rate providers unless explicitly configured, and isolates fresh runs under `runs/campaigns/<id>/` while leaving historical [budget_ledger.json](pfp_classical_computation/evidence/budget_ledger.json) immutable. Note on historical campaign expenditure: the recorded `$3.870596` in [budget_ledger.json](pfp_classical_computation/evidence/budget_ledger.json) is the **priced-provider subtotal** (`openai` + `sakana` published upper bounds); calls to `nvidia`, `groq`, and `cerebras` returned no invoice amount (`PROVIDER_UNREPORTED`).

### 4.1 Campaign & Evidence Inventory (Waves `1–4` + Committed Replay Fixtures)

Because raw Wave `1–4` run directories stay gitignored locally (`experiments/**/runs/`), the repository commits the wave summary receipts plus `3` self-contained offline replay fixtures in [replay_fixtures/](pfp_classical_computation/evidence/replay_fixtures/) (`fx_cal01_valid`, `fx_lean_sorry_rejected`, `fx_lean_prob_accepted`) produced via `execute_single_dispatch`:

| Wave / Slice | Target & Models | Recorded Outcome & Source |
|---|---|---|
| **Static Immune & Operad Preflight** | Thymus (`WF55`), `WF56` `10`-op catalog | `4` `SELF_TOLERANT_CANDIDATE`, `1` `RETIRED_AUTOIMMUNE`; `10/10` bound catalog bodies `HOST_VERIFIED` + decoy `REFUSED` ([thymus_screening_receipt.json](pfp_classical_computation/evidence/thymus_screening_receipt.json), [operad_catalog_audit.json](pfp_classical_computation/evidence/operad_catalog_audit.json)). |
| **Wave 1** (`19` runs) | `nv_bolt4b`, `groq:gpt-oss-20b`, `cerebras:qwen-3.8-27b`, `nv_minimax`, `gpt-4o-mini` | `8/19` accepted; `9` structured failure signatures chained into [wf55_failure_rule_ledger.jsonl](pfp_classical_computation/evidence/wf55_failure_rule_ledger.jsonl) ([wave1_mining_receipt.json](pfp_classical_computation/evidence/wave1_mining_receipt.json)). |
| **Wave 2 — Seam 2 & Held-Out** | `gpt-4o-mini` `logit_bias`, `G0` vs `G2` (`10` panels) | Baseline and `logit_bias` produced identical invalid JSON (`sha256:0493c820...e624`); `G2` (`5/10`) beat `G0` (`3/10`) while staying `REJECTED_BY_TRIAL` due to `nv_minimax` `H2` regression ([seam2_logit_probe_receipt.json](pfp_classical_computation/evidence/seam2_logit_probe_receipt.json), [wave2_paired_trial_receipt.json](pfp_classical_computation/evidence/wave2_paired_trial_receipt.json)). |
| **Wave 3 — Frontier V1** | `nemotron120b`, `mistral1t`, `kimi_k3pro`, `fugu-max`, `fugu-ultra-v2.0`, `gpt-6.2-sol`, `gpt-6.2-astra` | `gpt-6.2-astra` accepted (`verdict: "residual"`); `gpt-6.2-sol` issued `TYPED_REFUSAL` on V1's omitted `g6`/`g4` spec; `nemotron120b` hit `4096` reasoning tokens; `mistral1t`/`kimi` timed out at `180s`; `fugu-max` missed `rank_25`/`rank_22`; `fugu-ultra-v2.0` missed `rank_24`/`rank_22` ([wave3_frontier_receipt.json](pfp_classical_computation/evidence/wave3_frontier_receipt.json)). |
| **Wave 4 — Vector Store `vs_6b06e5c94f448191bf41f8880f83ebbf`** | Paired `VS_01`, `V2` synthesis (`sol62`), red-team (`astra62`), `nemotron120b @ 16k` | `gpt-6.2-sol` refused without VS and passed `VS_01` (`6` `file_search` calls) + `V2` (`8` `file_search` calls); `gpt-6.2-astra` passed `VS_02` (`18` `file_search` calls, `verdict: "repair"`); `nemotron120b` completed at `16,384` tokens passing `5/6` Grade 5 targets (missing `rank_20`); `w4_lean_sol62_verified` truncated at `6,144` output tokens ([wave4_vector_store_receipt.json](pfp_classical_computation/evidence/wave4_vector_store_receipt.json)). |

---

## 5. Claim Hygiene Summary

1. **What it supports:** Under Omega Codex's declared finite terms, (a) a bare fixed-point-free involution (`U0`) supplies neither Boolean labels nor carrier coverage without `(a, p, OrbitCovers)`, and turning that coverage into an executable `X → Bool` decoder additionally requires `DecidableEq X` (`OperationalCarrierLicense`); (b) over any `CommAddMonoid M` with `[DecidableEq M]`, finite boundary pushforward commutes with faithful Boolean support iff `ZeroSumFree M.zero M.add` holds, while associativity (`CommAddMonoid`) is independently required for regrouping (`pushforward_comp` vs `nonAssoc3_zero_comm_zsf_but_not_assoc`), and cancellation can shift between aggregation (`Int`) and readout (`Nat × Nat` + `diffReadout`) (`54` Lean 4.33.0 theorems, `0 Classical.choice`, `0 sorryAx`); (c) the hardened PFP verifier unifies live dispatch and replay, checks Lean types via host-owned wrappers in isolated execution, validates exact cancellation pairs and schemas locally, binds all `10` operad catalog bodies dynamically, and verifies `3` committed replay fixtures offline.
2. **What it does not support:** It does not derive computation or cost solely from forced horn closure without supplied terms (`T1`–`T4` parameters are declared fields rather than derived necessity theorems); it does not discharge parent obligations `OWE-05`, `OWE-350`, or `OWE-10`; relaxing `T3` permits cancellation without supplying full quantum composition/unitarity/readout terms; raw Wave `1–4` run directories stay local outside Git (only receipts and `3` sanitized fixtures are committed); and CircleCI's `lean` job builds core workspace modules rather than this standalone `experiments/z_jhc/` file.
3. **Narrowest defensible claim:** `ZeroSumFree(0, +)` on a `CommAddMonoid` characterizes noncancelling finite additive boundary aggregation (`supp(q_* w) = q_* (supp ∘ w)`), separable from carrier licensing (`T1`), rewrite grammar and resource pricing (`T2`), and boundary-quotient readout choice (`T4`), checked constructively in standalone Lean `4.33.0` and enforced fail-closed by the `WF_ZJHC_CLASSICAL_COMPUTATION` Python/Lean verification suite.
4. **Next test needed:** Build the quantum sibling PFP specification adding multi-step gate weight composition, admissible gate families, scaled unitarity/adjoint terms, and quadratic Born readout normalization alongside `T3` cyclotomic phases ($\mathbb{Z}[\zeta_{2^n}]$), plus parent `OWE-350`/`OWE-10` transport proofs and immutable public archival of sanitized full-campaign replay bundles.
