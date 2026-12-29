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

## 3. Grade 5 Campaign Checked Subclaims (`OWE-05`, `OWE-350`, `OWE-10` — Ranks 19, 20, 22, 24, 25, 27)

Checked subclaims and finite witnesses for the six aligned ranks from [the Grade 5 rank index](../../../../../dag/derivations/integration/grade5_directed_search/README.md#ranked-acceptance-tests) live in [ClassicalComputationDefinitive.lean](pfp_classical_computation/lean4/ClassicalComputationDefinitive.lean) and executable host oracles. Two explicit acceptance items in `next_15_targets.md` remain **unfinished**: **Rank 20 completeness** (completeness of adjacent independent interchange for arbitrary same-endpoint accepted paths, or a separating pair and invariant) and **Rank 25 unambiguous boundary support codec + both round-trip lemmas on canonical supports**. Parent `OWE` tracks stay **`OPEN`** as independently confirmed in `gpt-6.2-astra`'s vector-store red-team review ([wave4_vector_store_receipt.json](pfp_classical_computation/evidence/wave4_vector_store_receipt.json)).

| Track & Rank | Target Summary | Checked Subclaim & Remaining Target Gap | Parent Track Status |
|---|---|---|---|
| **OWE-05 / Rank 19** | `fin4TwoCycle` orbit parity vs `OrbitCovers` | Checked: `step 6 = 0`, `step 7 = 1`, `orbitCovers_fin4 = false` (`fin4TwoCycle_orbit_unreached`); operational decoder added (`operational_carrier_equiv_bool`). | **OPEN** — native whole-$X$ coverage and reading binding. |
| **OWE-05 / Rank 24** | 2-colorability vs partner descent | Checked: Triangle `(F, F)`, Square `(T, F)`, Isolated `(T, T)` (`squareCompetingFam_no_descended_partner`). | **OPEN** — same parent `OWE-05` gap. |
| **OWE-350 / Rank 20** | Local `Swap2` interchange & overlap | Checked subclaim: `"1212"` moves `[0,2]`/`[2,0]` reach `"2121"` (`lists_equal=false`, `InterchangeEqv=true`), composed in `swap1212_schedule_vs_class_pushforward`; `"1122"` pair `(1,2)` `commutes=false`; `normalize_examples` on fixed lists. **Unfinished:** general completeness of independent interchange for same-endpoint accepted paths (or a separating pair + invariant). | **OPEN** — native `R7` primitive transport & encode/decode. |
| **OWE-350 / Rank 25** | Finite wire support vs `everywhereFlip` | Checked subclaim: `["101","01","101","11","01"]` canonizes to `["11"]` (`canonSupport_preserves_action`); `"0000"` escapes `M = 3` (`everywhereFlip_not_finite_wire`). **Unfinished:** unambiguous boundary support codec and both round-trip lemmas on canonical sorted duplicate-free supports. | **OPEN** — same `OWE-350` transport gap. |
| **OWE-10 / Rank 22** | Finite-state generator scan & completeness | Checked: Prefix `[0..14]` divergence at `15`; `g6`/`g4` mismatch at `3` within `24`; `fsGen_product_scan_complete` establishes `∀ k` equality when `m * n` scan returns `none`. | **OPEN** — unrestricted ambient thread completion. |
| **OWE-10 / Rank 27** | Finite transcript vs twin thread | Checked: Queried `[0,3,5,9]` gives minimal beyond-query flip `10` (`no_finite_transcript_realizer`); lazy thread retention defeats this specific obstruction. | **OPEN** — requires completeness/continuity/shrinking prefix fibres. |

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

# What is Classical Computation?

AuthorityEffect: None.

The notes were read from the snapshots mapped by [`source_pin_manifest.json`](_encyclopedia_intake/source_pin_manifest.json) at commit `9a4cf3ec08b886775fef538e391a5ba0bdb8350e` (with the five `experiments/z_jhc/*.md` Reader E intake files pinned at `fa12cfefa81d5aaa00d358686b4e203f7fdab9dc`). The names `dag_derivations` and `owe_05_bundle` are intake names. Those trees are not directories in this pull request. `classical_computation_definitions.md` is in this tree, and its bytes match the textbook-audit receipt. This collation is not a certified definition and not a Lean proof.

The files do not install one definition. They hold two textbook descriptions, one shared wording that is not a checked theorem, and checked pieces that hold only on the terms the source names. The items in the last section stay open.

## Descriptions the textbook replies use

`classical_computation_definitions.md` records two model replies. They describe classical computation as a step-by-step transformation of bits, each a definite 0 or 1, by a finite instruction set on a deterministic Turing machine or a von Neumann machine, using Boolean gates and classical hardware. They set that stack against qubits.

The tape, the bit, Boolean gates, and the von Neumann organ are descriptions those replies use. The file does not choose between the replies, and it does not derive the stack. The Kimi section in that file is a separate reply about `U0`, not a second definition of that stack.

## A priced rewrite wording

`chatgpt_vs_jeremy_what_is_a_computation.md` and `gemini_carbon_high.md` use another wording, and they agree with each other on it. A computation is not a tape-and-head machine assumed at the start. It is a sequence of finite local rewrites whose resources and rules are priced on declared terms.

Both say that holding the carrier, the pairing, and the run charge fixed, and changing only the legal program grammar, can flip a `PEqualsNP` verdict. Both say a quantum computation is the same finite boundary sum except that the weights may carry signs or discrete phases, so two paths can sum to zero. Both say that Rule 90 has a linear shortcut and that Rule 30 and Rule 110 break that shortcut without proving that no shortcut exists.

Neither file is a checked theorem that this wording is the definition.

## What the checked notes hold

A declared rule relation on words has one-step replacement in a context, and `Reach` is its reflexive-transitive closure (`der_182_rewriting.md`, `tfq_1286_comp_c2_word_rewriting.md`). Genesis `Step3` is not shown to be one of those steps (`tfq_1290_comp_c2_step3_not_word_step.md`).

On a supplied two-slot carrier with decidable equality and a selected point `a`, reading `a` as false gives mutually inverse maps to `Bool` that send the involution to `not`. Difference-and-constant formulas do not express `and`. With a supplied NAND, every `n`-input Boolean function has a NAND formula of size at most `10·2^n − 7`. That bound is an upper bound for the construction, not a minimum (`der_183_boole_from_difference.md`).

For injective fixed-width coding of `N` letters into Bool strings, a code exists if and only if `N ≤ 2^w`, so at `N = 2^k` the exact width is `k`. The legacy width `clog N + 1` is one more than that letter-code floor (`der_184_binary_coding.md`). Separately, `tfq_1312_comp_c8_binary_coding.md` states that the letter-by-letter code of width `clog 2 |alphabet| + 1` is an injective monoid homomorphism with `decodeWord`, including when the target alphabet is the two separated marks. That code is not an isomorphism of free monoids, and the file claims no simulation of a machine over the original alphabet.

If the number of NAND straight-line circuits on `n` inputs with `s` gates is strictly less than `2^(2^n)`, some truth table of length `2^n` is computed by none of them (`der_185_circuit_counting.md`). The Shannon asymptotic and Lupanov's matching upper bound are cited, not carried.

`dag_derivations/08_spine/obligation_derivations/computation.md` records a discharged tableau. For a bounded-tap machine the CNF has a model exactly when a branch sequence accepts, with clause count at most `w + t·w·2^(k+1) + 1` and gate width at most `k+2`. The same note says standard TM class correspondence and fixed rewriting-system completeness have separate requirements. It also records that clean-tape P and NP agree in both directions with polynomially clocked machines in that output convention. The finite tables in that census do not place a language in P or NP.

A fixed composite TM0 halts from the stated start exactly when `Code.eval` is defined, and the reachable marks lie in a finite set that includes 1250 tape marks (`tfq_1305_comp_c6_tm0_halting_equivalence.md`, `tfq_1306_comp_c6_finite_marks.md`). The output form on that tape is a different claim and is open (`tfq_1307_comp_c6_tm0_output_form_open.md`).

`der_191_poly_time_classes.md` defines P and NP over a declared cost model; `PEqualsNP` holds in the degenerate `fnModel`, and that older note says it is not the Clay question and records the Turing-machine cost-model instance as owed. At this article's pinned commit `9a4cf3e`, that Turing-machine construction is already implemented (as summarized in `dag_derivations/08_spine/obligation_derivations/computation.md`): `TMSequencing.model` constructs a `CostModel` from clean-program runs, `TapeWitnessGuard.transport` and `machine_laws` supply pairing, projection, and transport, and `StandardTapeClasses.p_iff` and `np_iff` state the standard state-acceptance correspondences. P versus NP itself stays open.

`der_702_reach_certificate_checker.md` and `der_703_checker_inputs_are_words.md` give one reach checker, sound and complete for the supplied rule system and for encoded inputs. The node is not the Omega engine.

For prefix-free binary codewords of length at most `L`, the scaled Kraft sum is at most `2^L`, and a sum at most `2^L` returns such a code (`der_501_kraft_inequality.md`). For positive integer counts, a Kraft length vector meets `n^n ≤ 2^cost · ∏ n_i^{n_i}`, and Shannon lengths come strictly within one bit per symbol (`der_502_integer_source_coding_bound.md`). The exact minimum (Huffman), real-valued entropy, and codes that are uniquely decodable but not prefix-free are not claimed.

Inside declared repair recurrences, a backlog is bounded exactly when the net repair rate covers generation, and a concatenation `p_{k+1} = c p_k^2` tends to zero exactly when the start is below `1/c` (`tfq_1316_qcv_net_rate_backlog_dichotomy.md`, `tfq_1319_qcv_concatenation_threshold_dichotomy.md`, and `quantum_computation_self_obstruction.md`). That is a threshold on those recurrences, not a statement that a quantum computer is or is not physically viable.

## What is missing

### P versus NP

`tfq_2607_comp_p_vs_np_open.md` asks whether every language in NP is in P, or for an NP language outside P. It says the existing machine construction, finite checks, and exponential search enumeration settle neither. `der_191_poly_time_classes.md` says the same limit for its declared model. Neither a separation nor a collapse is claimed.

### Fresh-mark supply as an import

`tfq_1297_comp_c4_unbounded_supply_import.md` says a general-purpose regime needs words of unbounded length, that `stepE` permits unbounded admission, that every such event is a host event, and that no endogenous generator is derived. `chatgpt_vs_jeremy_what_is_a_computation.md` prices the same supply as `OWE-56` rather than taking it as free.

### TM0 output form

`tfq_1307_comp_c6_tm0_output_form_open.md` leaves open the claim that a value lies in `Code.eval` exactly when `M0` halts with that value on its output tape. `tfq_2601_comp_utm_conditional_route.md` says a halting-iff theorem is not an output-value theorem. `obligation_derivations/computation.md` routes the transfer through pinned Mathlib and says blank-padded `startWord`, built with `Classical.choose`, does not exhibit an algorithm.

### Physical viability

`tfq_1326_qcv_physical_satisfiability_open.md` says it is not established, in either direction, whether any physical system has noise obeying the recurrence, level-bounded overhead, a fresh ancilla supply at the stated rate, and fast classical control. `quantum_computation_self_obstruction.md` says the same: the four resource requirements are not derived.

### Also open

These stay open in the checked computation files, and they are not filled here.

- The identity convention (`tfq_1285_comp_c1_identity_convention_input.md`).
- An encoding under which Genesis `Step3` is a word step, or a proof that none exists (`tfq_1290_comp_c2_step3_not_word_step.md`).
- Fixed-target reach undecidability (`tfq_1311_comp_c7_fixed_target_open.md`).
- A smallest general-purpose machine (`tfq_1313_comp_c8_minimality_fence.md`).

## Coverage

307 source files were read in five slices (39, 39, 67, 67, 95). The toy file `tfq_1346_authf_self_receipt_toy.md` was not in the set.

This article and `u0_to_a_bit.md` keep the classical-computation chain and the path from the mark to a bit. They do not restate the Majorana grid computations, the Grade 5 campaign, the integration ledgers, or the OWE-200 fork reviews.

Further gaps named by the readers, and not already stated here:

- `OWE-200` remains open for the full permitted corrected Lean 4.33.1 calculus.
- DTM0 has no selected program carrier, so the global computability lift stays uninstantiated.
- NP versus BQP stays open.
- The Ising braid `TFQ-1171` stays an open obligation.
- The expander costs are not a Turing-machine time lower bound.
- `OWE-350` still lacks a native equality on the move lists.


# What is a computation?

Status: draft for Jeremy to accept or reject. AuthorityEffect: None.

The previous draft is withdrawn. It built a four-slot form and then said a computation exists only inside that form. That is a castle. A computation that waits for a permit does not occur in the cosmos.

Source of the pressure: `experiments/z_jhc/chatgpt_vs_jeremy_what_is_a_computation.md` and section 1 of `experiments/z_jhc/gemini_carbon_high.md`. The campaign runs in this folder did not certify this sentence. Questions 2 through 5 stay closed.

## Answer

Computation is foundational. From the two-ended floor upward, the cosmos proceeds by finite local rewrites of witnessed distinctions. That proceeding is a computation. It is not a machine added after the cosmos is already there, and it is not a status granted when a form is filled.

A history is the rewrite itself. Two schedules that differ only by the order of steps that do not meet are the same history. The boundary holds the sum of the weights of the histories that land on it. A classical sum does not cancel: if a history lands, the reading is not zero.

Price, grammar, and the boundary reading are parameters of that proceeding. They are in the computation. An unbounded supply of fresh marks is a price the computation pays. A grammar is which rewrites are the ones underway. Reachability and counting are two readings of the same sum, OR and addition. Naming them tells which computation is underway. It does not bring computation into existence.

A tape and a head are one priced computation, with a grammar and a supply of marks. They are not the foundation, and their absence is not the absence of computation.

## Held

2. What is a quantum computation?
3. What is computational irreducibility?
4. Where does Wolfram overclaim?
5. How do qubits and the QFT meet the Chalmers experiments?


# Witnessed Internal Transition on Fixed Terms from `U0`

**Statement:** On the supplied three-state `UnorderedPair` configuration space, an equal configuration changes to a different configuration under the unique non-injective equivariant update.

**Holds On (Terms):** Lean 4.33.0 core, a canonical `Unnamed.Unpointed` with its free partner and propositional single-orbit coverage, unordered pairs with repetition, computable equality for the data readout, the supplied update, and equal initialization.

**Discharges / Extends:** Extends the standalone classical-computation experiment with a one-step witness and support bridge. The carrier, swap, orbit and unordered occurrence now transport to the repository’s `Unnamed.Unpointed`. The witnessed update acts on two-copy configurations over that carrier.

**Counterexamples / Excluded Scope:** Bare canonical `U0` admits no non-injective equivariant self-map; its unordered occurrence quotient is a subsingleton. L3 and L5 remain open. No performed execution or general programmable-computer claim follows from these static theorems.

**Lean / Rust / Receipt Pointers:** The [canonical bridge](pfp_classical_computation/lean4/CanonicalU0Bridge.lean) contains the transport theorems and prints their axiom dependencies. [Review regressions](../computation/code/tests/test_pr587_review_regressions.py) check the witness and replay boundaries; [fixture revalidation](pfp_classical_computation/evidence/pr587_fixture_revalidation.json) preserves the earlier fixture records. No new Rust theorem check is registered.

countermodel: An embedded two-pole orbit and a fixed occurrence state can coexist with an unrelated fixed-state transition `c -> d`; the earlier verifier accepted its readout change.

obstructs: Existence of a `U0` embedding alone does not connect an arbitrary finite witness to `U0`. The repaired verifier requires `before` in the embedding image and `after` in the declared occurrence orbit.

**AuthorityEffect:** `None`  
**Formal Modules:** [WitnessedInternalTransition.lean](pfp_classical_computation/lean4/WitnessedInternalTransition.lean), [WitnessedTransitionSupportBridge.lean](pfp_classical_computation/lean4/WitnessedTransitionSupportBridge.lean)  
**Host Verifier & Packet:** [transition_verifier.py](../computation/code/pfp_cc/transition_verifier.py), [witnessed_internal_transition.yaml](pfp_classical_computation/yaml/packets/witnessed_internal_transition.yaml)  
**Source Note:** Equal-to-different construction recorded in [fugu.md](fugu.md) and the source definitions of `U0` / `UnorderedOccurrence` in [UnnamedStructure.lean](../../lean4/Research/UnnamedStructure/C2/UnnamedStructure.lean)

## 1. Reconstructed Occurrence Obstruction and Why Bare `U0` Cannot Host This Transition

[CanonicalU0Bridge.lean](pfp_classical_computation/lean4/CanonicalU0Bridge.lean) imports the standalone module and the canonical C2 module from DER-800. The source for this bridge is revision `db0f5598c25d9c3c8a2de415561e9441a1fe4cbf`. The two carrier records round-trip by reflexivity and have definitionally equal orbit quotients. On unordered occurrences the maps preserve the two entries of each representative and descend through the swap relation. Both round trips follow by quotient induction for any carrier, without choosing a label.

For every canonical `u`, `map_injective` transports the bare-carrier obstruction. The canonical occurrence is inhabited and unique. On unordered pairs with repetition, `step_eq_occurrence` identifies the output of the supplied update with that occurrence's image. With `[DecidableEq u.H]`, `witnessed_transition` transports the equal-to-different witness, including its exchanged twin and persistence after the step. Lean reports no axioms for the carrier round trips, `Quot.sound` for the occurrence round trips, and `propext` and `Quot.sound` for the transition and step uniqueness.

On bare reconstructed `U0` (`U0Ends H`: a carrier `H` with fixed-point-free involution `swap` and single-orbit coverage):

1. No equivariant selector picks a single end (`u0_no_invariant_pole`).
2. Every `swap`-equivariant self-map on `H` is either `id` or `swap`, hence injective (`u0_equivariant_endomorphism_injective`). No irreversible equivariant update exists on `H` itself.
3. Every `swap`-invariant unary readout `H -> O` is constant (`u0_invariant_unary_readout_constant`), so no swap-invariant unary observable separates any two states on `H`.
4. Reconstructed `UnorderedOccurrence H` (`Quot SamePair` over `PairLabel H`) requires `a != b` in every `PairLabel` (`distinct : a != b`). Consequently, `UnorderedOccurrence u.H` is a subsingleton inhabited exclusively by the single mixed class `[a, swap a]` (`native_unordered_occurrence_subsingleton`), and `u.Orbit` is likewise a subsingleton (`u0_orbit_subsingleton`). Any transition on a subsingleton leaves every readout unchanged (`subsingleton_no_witnessed_transition`).

Thus the equal-to-different construction **cannot** be represented inside bare `UnorderedOccurrence u.H` alone because `PairLabel` excludes diagonal pairs `[x, x]`.

## 2. Equal-to-Different Construction on Fixed Terms

Extending only from distinct unordered pairs `PairLabel H` to unordered two-copy configurations with repetition `UnorderedPair H := Quot SwapPairRel` (`[x, y] = [y, x]`) yields the three-state `fugu.md` construction (`unorderedPair_three_states`, `three_states_pairwise_ne`):

- **Configuration representation:** `UnorderedPair H` over fixed `u : U0`, populated for any `a : u.H` by two equal twins `embedDiag a = [a, a]` and `embedDiag (swap a) = [swap a, swap a]` plus one invariant mixed configuration `mu = [a, swap a]`.
- **Connection to reconstructed `U0` and `UnorderedOccurrence`:**
  - `embedDiag : u.H -> UnorderedPair u.H` embeds `U0` injectively and equivariantly (`embedDiag_injective`, `embedDiag_equivariant`).
  - `embedNativeOcc : UnorderedOccurrence u.H -> UnorderedPair u.H` embeds the entire reconstructed occurrence subsingleton onto the unique mixed state `mu` (`embedNativeOcc_eq_mixed`).
  - Inherited exchange action `exchAct u : UnorderedPair u.H -> UnorderedPair u.H` sends `[x, y] -> [swap x, swap y]`, exchanging `[a, a] <-> [swap a, swap a]` and fixing `mu` (`exchAct_fixes_mixed`).
- **Internal transition:** `makeDiffStep u : UnorderedPair u.H -> UnorderedPair u.H`, lifting `p -> [p.1, swap p.1]` (selecting no basepoint and requiring no `DecidableEq`). It commutes with `exchAct u` (`makeDiffStep_commutes_exchAct`), is idempotent (`makeDiffStep_idem`), non-injective (`makeDiffStep_not_injective`), and is the unique non-injective `exchAct`-equivariant update on `UnorderedPair u.H` (`unique_equivariant_noninjective_step`).
- **Symmetry-respecting readout:**
  - Propositionally (`IsEqual`, `IsDifferent`), the diagonal/off-diagonal split requires no `DecidableEq` (`isEqual_exchAct_iff`, `isDifferent_after_makeDiffStep`).
  - Computably (`relReadout : UnorderedPair H -> RelState` with `RelState := equal | different`), `[DecidableEq H]` is both sufficient and necessary (`data_readout_iff_decidableEq`). Under `relReadout`, exchange invariance holds everywhere (`relReadout_exchAct_invariant`), `makeDiffStep u` always outputs `different` (`relReadout_after_step`), and the readout factors through the quotient two-state latch `equal -> different`, `different -> different` (`relReadout_factors_latch`).
- **Checked before/after witness (`boolU0_checked_before_after_witness` and `witnessed_internal_transition_on_u0`):**
  - On `boolU0`: `boolBefore0 = [false, false]` and its exchange twin `boolBefore1 = [true, true]` both read out as `RelState.equal`.
  - Applying `makeDiffStep boolU0` moves both to `boolAfter = [false, true]` with readout `RelState.different` (`relReadout boolBefore0 != relReadout boolAfter`), and repeating `makeDiffStep boolU0` preserves `boolAfter`.

## 3. Complete List of Additional Terms and Connection to `U0`

| Term ID | Lean Symbol / Type | Role in Construction | Exact Connection to `U0` |
|---|---|---|---|
| `TERM_UNORDERED_PAIR_WITH_REPETITION` | `UnorderedPair u.H` | Three-state carrier adding diagonal copies `[x, x]` alongside `[x, swap x]` |Quotient of `u.H * u.H` by swap relation `SwapPairRel`; receives `u.H` via `embedDiag` and reconstructed `UnorderedOccurrence u.H` via `embedNativeOcc` onto `mu`. |
| `TERM_DECIDABLE_EQUALITY_ON_H` | `[DecidableEq u.H]` | Required for total data-level readout `relReadout : UnorderedPair u.H -> RelState` | Equivalent by `data_readout_iff_decidableEq` to separating diagonal configurations from off-diagonal configurations in `RelState`. |
| `TERM_DIRECTED_NONINJECTIVE_STEP` | `makeDiffStep u` | Supplies operational status of an allowed irreversible transition `[x, y] -> [x, swap x]` | Built exclusively from `u.ends.swap`, equivariant under `exchAct u`, uniquely fixed by symmetry plus non-injectivity (`unique_equivariant_noninjective_step`). |
| `TERM_EQUAL_INITIAL_CONDITION` | `initialConfig : UnorderedPair u.H` with `IsEqual initialConfig` | Places initial configuration in the invariant diagonal class `E` without selecting a pole | Invariant under `exchAct u` as a class (`isEqual_exchAct_iff`); required so reaching `mu` records at least one step occurred (`WitnessedTransitionTerms`). |

## 4. Downstream Link to Support Theorem & `1212 → 2121` Gauge Check

[WitnessedTransitionSupportBridge.lean](pfp_classical_computation/lean4/WitnessedTransitionSupportBridge.lean) keeps `pushforward_comm_monoid_support_iff_zero_sum_free` unmodified in [ClassicalComputationDefinitive.lean](pfp_classical_computation/lean4/ClassicalComputationDefinitive.lean) and adds two downstream bridges:

1. **Support pushforward bridge on `equalFiberBool = [boolBefore0, boolBefore1]`:**
   - With `natAddMonoid` (`ZeroSumFree`), uniform swap-invariant weights pushed forward along `relReadout` commute with Boolean support on both pre-step (`equal`, total `2`) and post-step (`different`, total `2`) configurations (`equalFiber_nat_pushforward_preserves_before_after_witness`).
   - With `intAddMonoid` (not `ZeroSumFree`), nonzero antisymmetric twin weights `(false, false) -> 1`, `(true, true) -> -1` cancel to `0` at `RelState.equal` under pushforward, erasing the pre-step witness (`equalFiber_int_antisymmetric_cancels_prestate`).
2. **`1212 → 2121` Swap Gauge Check:**
   - Bare symbol exchange `wordSymSwap` (`1 ↔ 2`) sends `1212` to `2121` (`wordSymSwap_1212_eq_2121`), so any observable invariant under bare `wordSymSwap` assigns equal values to `1212` and `2121` (`wordSymSwap_invariant_cannot_separate_1212_2121`).
   - Composing symbol swap with reversal, `wordRevSwap(w) = rev(σ(w))`, preserves the fixed `12 → 21` rule and keeps `invCount` strictly invariant on every word (`invCount_wordRevSwap`), separating `1212` (`invCount = 3`) from `2121` (`invCount = 1`) modulo `wordRevSwap` and schedule interchange (`diamond_1212_revSwap_witness`).

## 5. Target Level Separation (`L1`–`L5`) & Residual Deduplication Policy

Every candidate verified by `WITNESSED_INTERNAL_TRANSITION_U0_V1` in [transition_verifier.py](../computation/code/pfp_cc/transition_verifier.py) records its achieved levels independently so failure to reach higher levels never erases verified lower-level results:

| Level | Meaning | Status of `fugu.md` `UnorderedPair` Construction | Status of `4`-State `H × H` Control |
|---|---|---|---|
| `L1_SUPPLIED_FINITE_COMPUTATION` | One computation on supplied finite terms | Verified | Verified |
| `L2_GAUGE_INVARIANT_INTERNAL_CHANGE` | Internal change distinguishable modulo declared gauge | Verified (`exchAct`, `relReadout`) | Verified (`G`-invariant readout) |
| `L3_TERMS_CONSTRUCTED_FROM_U0` | Operational terms constructed purely from bare `U0` | Open (explicit `additional_terms` listed) | Open |
| `L4_TERMS_FORCE_UNIQUE_TRANSITION` | Terms uniquely force the non-injective equivariant step | Verified (`3` equivariant maps, `1` non-injective) | Not forced (`>1` non-injective equivariant map) |
| `L5_PROGRAMMABLE_COMPUTER` | Programmable or Turing-complete computer | Open (`LEVEL_OVERCLAIM` if claimed; preserves `L1`/`L2`/`L4`) | Open |

Task `WITNESSED_INTERNAL_TRANSITION_U0_V1` accepts:

1. `VALID_CONSTRUCTION` — any finite structure over `U0` satisfying involutive symmetry `G`, equivariant injective `U0` embedding, disjoint `G`-closed occurrence orbit, before witness in the embedded `U0` and after witness in that orbit, equivariant transition `T`, checked injectivity parity (`claimed_irreversible`), swap-invariant readout `R`, and a checked before/after twin-consistent witness plus nonempty `additional_terms`.
2. `VALID_COUNTERMODEL` — any finite countermodel refuting a stated claim (`CLAIM_U0_SELF_IRREVERSIBLE_EQUIVARIANT_STEP`, `CLAIM_UNORDERED_OCCURRENCE_HOSTS_WITNESSED_STEP`, `CLAIM_U0_INVARIANT_UNARY_READOUT`, `CLAIM_U0_EQUIVARIANT_POLE_SELECTOR`, or generic finite property refutations checked against declared premises).
3. `IDENTIFIED_MISSING_TERM` — accepted once as `TYPED_RESIDUAL` (`is_new_result: true`) with canonical fingerprint `SHA-256(target_claim, missing_term_id, obstruction_kind)` logged in `ResidualLedger`; repeating the same residual under another prompt is refused with `DUPLICATE_RESIDUAL_NOT_NEW_RESULT` (`is_new_result: false`).

## 6. Claim Hygiene Summary

1. **What it supports:** Under Lean core (`import Init` only, zero `Classical.choice`, zero `sorryAx`), every `swap`-equivariant self-map on bare `U0` is reversible (`u0_equivariant_endomorphism_is_id_or_swap`, `u0_equivariant_endomorphism_injective`, including `swap` itself which changes every pole), every `swap`-invariant unary readout on bare `U0` is constant (`u0_invariant_unary_readout_constant`) so it cannot witness `swap` as a changed readout, and reconstructed `UnorderedOccurrence u.H` is a subsingleton admitting no state change at all (`native_unordered_occurrence_subsingleton`, `subsingleton_no_witnessed_transition`). Adding unordered pair configurations with repetition `UnorderedPair u.H`, `[DecidableEq u.H]`, the directed update `makeDiffStep u`, and equal initialization yields a checked, swap-equivariant `equal -> different` internal transition that composes cleanly with `pushforward_comm_monoid_support_iff_zero_sum_free`.
2. **What it does not support:** It does not derive `DecidableEq u.H` or dynamical execution from bare `U0` without adding those terms, does not establish general multi-step Turing-complete computation, and makes no claim about quantum amplitudes or continuum dynamics.
3. **Narrowest defensible claim:** Over a two-element free-involution structure `U0`, adjoining diagonal two-copy configurations `UnorderedPair u.H`, `[DecidableEq u.H]`, an admissible non-injective `swap`-equivariant update `makeDiffStep`, and equal-class initialization constructs a three-state symmetry-respecting one-shot transition witnessed by checked `boolU0` and abstract `U0` theorems, whose swap-orbit support propagates through the downstream zero-sum-free pushforward theorem.
4. **Next test needed:** Run live PFP dispatches against `WITNESSED_INTERNAL_TRANSITION_U0_V1` across multiple models with `ResidualLedger` enabled to measure whether candidate models produce valid constructions, valid countermodels, or distinct missing-term residuals without repeating logged residuals.

The replay checker independently compares acceptance, terminal, errors, transition metadata, and Lean verification status. Revalidation records both original and current terminals and transition metadata. Fixture files remain immutable; `--revalidate-fixtures` evaluates their original raw outputs with the current verifier and emits a separate result.

# What Precedes U0?

U0 cannot select one of its own poles. But selecting a pole, specifying an instruction, and making an irreversible record are different requirements.

An instruction can preserve the pole-exchange symmetry.

There is no uniquely determined predecessor or successor without specifying what “weaker” and “minimal” mean. Nevertheless, there is a precise impossibility result and a small, provably minimal irreversible extension.

## Prompt

Work strictly from first principles with zero external container, zero ambient space/time, zero real/complex continuum, and zero pre-assumed Boolean 0/1 labels. Keep your answer plain, direct, and structural—no physics buzzwords or handwaving.

Suppose our starting structure U0 is a carrier H equipped only with a free involution:

- swap(swap(x)) = x
- swap(x) != x
- H consists of a single orbit: for some a, every x is either a or swap(a).

Notice what U0 has and lacks:

1. It is discrete (no continuum circle), non-singleton, and unlabeled (no invariant rule inside U0 can select one end over the other, because swap commutes with itself).
2. It is completely static: nothing is created or erased, so U0 alone is not a computation and contains no instruction ("advance vs. stay" or "record vs. erase").
3. Selecting a preferred pole of U0 from the outside is equivalent to introducing an external observer—which is forbidden in a containerless universe.

Answer three specific questions as simply and rigorously as possible:

1. WHAT PRECEDES U0?
Is there a coherent mathematical structure strictly weaker/prior to a free involution (for example, an endomorphism before automorphism/involution, or bare irreflexivity before full support), or is any weaker structure indistinguishable from a collapsed singleton?

2. WHAT BREAKS U0 — WHERE IS THE INSTRUCTION?
If no external observer is allowed—so any "observer" or "selector" must itself be built internally out of U0-level structure—what is the minimal internal coupling, self-reference, or obstruction that breaks U0's swap gauge without smuggling in a paid external choice oracle? Can U0 break itself, or if not, prove why an explicit admission is unavoidable and state the exact weakest admission that produces an instruction (create/erase or advance/refuse).

3. WHAT IMMEDIATELY FOLLOWS U0?
Once that minimal break or coupling occurs, what is the very first genuinely computational structure right above U0 (before full arithmetic, Turing tapes, or Hilbert spaces exist)? Specifically, show what plays the role of the state, the instruction, and the irreversible record/cost.

## 1. What precedes U0?

Write \(s=\mathrm{swap}\). Your axioms say that \(H\) has exactly two elements.

On that carrier, the swap is already determined by equality:
\[
s(x)=\text{the unique element different from }x.
\]

Consequently, **U0 contains exactly the same definable information as a bare two-element set.** Forgetting the swap does not remove any information that cannot be recovered.

But weaker theories need not collapse to a singleton. For example:

- “There exist distinct elements” permits any non-singleton carrier.
- A carrier with an arbitrary self-map need not have an invertible map.
- An involution without freeness permits fixed points.
- An irreflexive relation with at least one related pair excludes singletons, without requiring your particular pairing.

These are weaker specifications, not uniquely determined earlier stages.

Two cautions:

1. On an exactly two-element carrier, a fixed-point-free self-map is automatically your swap. Dropping involutivity alone therefore weakens nothing if those other conditions remain.
2. **Not being able to select an element is not the same as having only one element.** The statement
   \[
   \exists x\,\exists y\;(x\ne y)
   \]
   distinguishes the cases without naming either element.

Thus:

> U0 is already the bare two-element distinction. Weaker specifications exist, but no unique predecessor follows from the axioms. “Precedes” cannot mean temporally precedes, because no temporal structure has been supplied.

## 2. What breaks U0—and where is the instruction?

### U0 cannot select a pole internally

The relevant fact is that \(s\) is an **automorphism**: exchanging the elements preserves all the supplied structure.

Any uniquely, internally specified element \(p\) must be preserved by every automorphism. In particular,
\[
s(p)=p.
\]
Freeness says the opposite. Therefore no such selection exists.

Adding internally constructed machinery does not evade this. Any construction that respects the original symmetry inherits its exchange action. If its uniquely specified output were an element of \(H\), that element would again have to be fixed by the exchange.

For a dynamical formulation, let \(G\) be the inherited exchange, \(z\) an invariant initial state, and \(T\) a symmetry-respecting update:
\[
Gz=z,\qquad TG=GT.
\]
Then
\[
G(Tz)=T(Gz)=Tz.
\]
The result remains invariant. Repetition cannot produce a selected pole.

Self-reference changes nothing about this argument. Symmetric constraints cannot have a unique pole-selecting solution: exchanging any such solution gives another.

### On H, irreversible updating would select a pole

There are exactly four self-maps of a two-element set:

- identity;
- swap;
- one constant map to each pole.

The first two are invertible. Each constant map selects a pole and fails to respect the exchange.

Therefore:

> On \(H\) itself, no symmetry-respecting deterministic update is irreversible.

To obtain irreversibility, one must either add asymmetric data or enlarge the allowed configurations.

### An instruction is not the same as symmetry breaking

Your claim that “nothing is created or erased, so there is no computation” requires qualification. Invertible operations can be computational operations. If \(s\) is designated as an update, it already gives a reversible instruction.

Conversely, no static mathematical structure—including any extension below—makes an update *occur* merely by containing a map.

The unavoidable admission is therefore an operational one: **a specified directed transition is to count as an allowed step.** If irreversibility is required, its non-invertibility must also be admitted; it cannot be deduced from U0 alone.

There is no absolute “weakest admission” until allowed extensions are specified. Here is an exact minimal result for finite deterministic extensions that retain \(H\) and preserve its exchange symmetry.

## 3. What immediately follows U0?

### A minimal internal self-coupling

Form the **unordered pairs with repetition** of elements of \(H\). Write them as \([x,y]=[y,x]\), retaining repetitions.

These are formal configurations, not positions in an ambient space.

Using temporary names \(a\) and \(b=s(a)\), there are exactly three:
\[
M=\{[a,a],\ [b,b],\ [a,b]\}.
\]

This construction introduces neither preferred poles nor preferred register positions.

The original carrier embeds as
\[
x\longmapsto[x,x].
\]

There is also a uniquely specified mixed configuration:
\[
\mu=[x,s(x)].
\]
Its value does not depend on which \(x\) is used.

The inherited exchange \(G\) swaps \([a,a]\) with \([b,b]\) and fixes \(\mu\).

### The instruction

Admit the update
\[
T(c)=\mu\qquad(c\in M).
\]

In words:

> Make the pair different; if it is already different, leave it different.

This rule respects the original exchange:
\[
TG=GT.
\]
It selects no pole.

It also satisfies
\[
T^2=T.
\]

### Why this is minimal—and where the admission lies

Within the stated class:

- Two states are insufficient: they are just \(H\), whose symmetry-respecting updates are invertible.
- Three states suffice, as \(M\) demonstrates.

Moreover, the symmetry-respecting self-maps of this particular \(M\) are exactly:

1. identity;
2. exchange of the two repeated pairs, fixing \(\mu\);
3. collapse of everything to \(\mu\).

To see this, the fixed state \(\mu\) must map to itself. The image of \([a,a]\) then determines the image of \([b,b]\) by symmetry, giving precisely those three possibilities.

Thus **on this minimal extension, requiring a symmetry-respecting, non-injective update determines \(T\) uniquely.**

The explicit admission is:

> Allow unordered two-copy configurations, and admit a directed non-injective update on them.

That is additional structure. It is not a pole-selection oracle, and it is not forced to execute by U0.

If all enlargement is forbidden, the impossibility result on \(H\) is the final answer.

### State, instruction, and record

The configurations have two intrinsically distinguishable relative conditions:
\[
E=\{[x,x]:x\in H\},
\qquad
D=\{\mu\}.
\]

They mean **equal** and **different**, without pre-assigned Boolean labels.

At this relative level, the transition is
\[
E\longrightarrow D,
\qquad
D\longrightarrow D.
\]

This is a one-shot latch:

| Role | Structural realization |
| --- | --- |
| **State** | The relative condition: equal or different |
| **Instruction** | Make different |
| **Advance** | Equal becomes different |
| **Refuse further change** | Different remains different |
| **Persistent record** | The different condition persists under the update |

The initial relative condition \(E\) can be specified without choosing either representative \([a,a]\) or \([b,b]\). This initializes a relation, not a hidden preferred pole.

If the initial condition is \(E\), then reaching \(D\) records that at least one update occurred. It does not record how many. Without that initial condition, \(D\) alone cannot certify an earlier event: the system might already have started there.

No background clock is needed to describe this transition structure. Nor does the description itself cause a transition.

### The exact irreversible cost

On the three-configuration space,
\[
T([a,a])=T([b,b])=T(\mu)=\mu.
\]
The successor does not determine the predecessor.

At the relative level, both \(E\) and \(D\) lead to \(D\). Hence the successor does not reveal whether the pair was previously equal or already different.

If “exchange symmetry” means swapped representations are identified, then the original pole distinction should **not** be counted as an observable stored distinction. The equal/different distinction remains, and the relative update still loses predecessor information.

This is the precise structural cost: **failure to recover the input from the output.** No further numerical cost follows from the axioms. If the input was already known, non-invertibility does not imply that an unknown distinction was actually lost in that particular use.

## Bottom line

1. **Before U0:** weaker specifications exist and need not collapse to singletons. U0 itself is definitionally just a bare two-element set.
2. **Breaking U0:** no symmetry-respecting internal construction can select a pole. An instruction does not require such selection, but its operational status must be explicitly admitted.
3. **Immediately above U0, under the stated minimality criterion:** unordered self-coupling gives three configurations and a unique symmetry-respecting non-injective update. Its relative behavior is the two-condition latch
   \[
   \text{equal}\longrightarrow\text{different}\longrightarrow\text{different}.
   \]

**The original swap symmetry never breaks. What becomes available is an instruction acting on a new, internally distinguishable relation.** If breaking the original symmetry is demanded instead, genuinely asymmetric additional data remains unavoidable.

# From the first mark to machines, NP and quantum computing

AuthorityEffect: None. A conditional derivation with explicit open boundaries.

## 1. Inscription, admission and a machine that interprets programs

`<>` is not already a binary alphabet. Supply a carrier, identity convention,
forms, admission and replay. The existing `COMP-C1` records construct separated
finite alphabets. `COMP-C2` defines finite words and contextual rewriting.
`COMP-C5` encodes a Turing configuration as end markers, tape cells and a state
mark, and proves forward and backward step simulation. Halting corresponds to
reachability of an irreducible represented word.

The `COMP-C6` construction uses Mathlib's encoded partial-recursive evaluator
and TM2→TM1→TM0 compilation to obtain one fixed machine M₀. On the encoded
pair of a program c and input n, it halts iff evaluation of c on n terminates.
`COMP-C6-FINITE-MARKS` supplies a finite mark set. This is the existing
Universal Turing Machine (UTM) route, conditional on its explicit imports.
Output decoding for that specific compiled interpreter remains [OWE-57](../../atlas/atlas_claim_ledger.md#owe-57).
Halting equivalence alone should not be quoted as that stronger output theorem.

A finite alphabet is compatible with unbounded word length. A fixed finite
configuration set is not an unbounded machine. `COMP-C4-UNBOUNDED-SUPPLY-IMPORT`
records the necessary supply; permissive event semantics do not generate it.
Binary coding of marks also does not automatically preserve every operational
or time-cost property of a rewriting implementation.

Sources: [the detailed proofs](computation_proofs.md#1-rewriting-over-marks-and-turing-machines),
[DER-187 machine-to-rewriting simulation](../../dag/derivations/29_computation/der_187_turing_rewriting.md),
and [Mathlib's evaluator construction](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Computability/TuringMachine/ToPartrec.html).

## 2. The extra step from computability to complexity

Fix a finite encoding, input length |x| and a uniform machine model that counts
elementary steps. P consists of languages decided by a deterministic machine
in time bounded by a polynomial in |x|. A computable interpreter does not by
itself provide a polynomial simulation theorem; the chosen encoding and
simulation overhead must be accounted for.

The finite Boolean-word multi-tape TM0 model now counts executed transitions.
It has polynomial realizations of the pairing projection, verifier transport
and witness-length guard used by the cost model. If supplied polynomial programs
f and g satisfy g(f(x)) = x and L′(w) iff L(g(w)), the named P and NP transport
theorems preserve class membership within this model.
An explicit halting program emits the empty word after at least 2^|x|
steps. Its lower bound concerns that program. The broader Turing cost bridge
remains [OWE-54](../../atlas/atlas_claim_ledger.md#owe-54).
[Lean cost-model results](../../lean4/OmegaCodex/WitnessedPackageComposition.lean#L8324) · [Rust finite replay](../../code/rust/checks/checks_g08/tests/test_tm0_cost_model.rs#L1830)

NP consists of languages L for which there exist a polynomial p and a
deterministic polynomial-time verifier V such that

    x ∈ L  iff  there exists y with |y| ≤ p(|x|) and V(x,y)=1.

The bound and runtime are uniform over all x. Equivalently, a nondeterministic
polynomial-time machine guesses y and checks it. Conversely, the polynomially
many branch choices of an accepting run form a certificate that a deterministic
machine can replay in polynomial time. This proves the verifier/branching
equivalence under the fixed finite-branching machine model. The letters NP
mean nondeterministic polynomial time, not non-polynomial time.

P⊆NP: the verifier can ignore y and run the P decider. Nothing in that inclusion
proves the converse or a strict separation.

## 3. Where NP appears in the admitted rewriting model

Fix a finite rule list R. Given a,b and a unary bound 1ᵗ, ask whether a reaches
b in at most t rule applications. A certificate lists intermediate words,
rule indices and replacement positions. If c is the largest right-hand-side
length, each word has length at most |a|+tc. At most t local comparisons of
polynomial-size words verify the certificate. Thus the decision language is
in NP for the stated encoding. The witness length is part of the proof.

A binary encoding of t destroys this particular polynomial bound in input
length; it does not, by itself, prove that the resulting language is outside
NP. Likewise, enumerating Σᵢ≤ᴸ kⁱ words gives a search upper bound, not a
lower bound against all algorithms. Length-bounded reachability and
step-bounded reachability are different problem families.

Cook–Levin is an imported theorem connecting polynomial nondeterministic
computation with SAT. A tableau encodes configurations and local transition
constraints, with polynomially many variables and clauses at the stated time
bound. An NP-hardness claim about a particular rewriting or sign problem also
needs its own polynomial reduction; it is not inherited from the word NP.

## 4. P versus NP, encodings and search

P versus NP asks whether every language with such short verifiable witnesses
also has a deterministic polynomial-time decision algorithm. It remains open
in the [official Clay problem statement](https://www.claymath.org/millennium/p-vs-np/).
The Codex tracks the class equality question as [OWE-51](../../atlas/atlas_claim_ledger.md#owe-51).

Two encodings preserve P and NP membership when they translate faithfully in
both directions in polynomial time, with polynomial size bounds and valid
encoding recognition. Composition proves the P statement. For NP, translate
the input and use the verifier of the translated instance, retaining a
polynomial witness bound. An arbitrary computable presentation change is too
weak. For SAT, polynomial decision would give polynomial witness search by
fixing variables and asking satisfiability repeatedly; analogous claims for
other tasks need an explicit search-to-decision reduction.

The retained research note's ETH announcement is not an accepted premise here.
Even a subexponential algorithm does not automatically give a polynomial one.
Counting witnesses, deciding existence, exact amplitudes and sampling require
separate reductions and output/error contracts.

## 5. Reversible classical gates meet an admitted quantum model

For a Boolean function f, (x,y)↦(x,y XOR f(x)) is a permutation and is its own
inverse. To realize it efficiently, a circuit for f must also be supplied;
reversible gates can compute its intermediate values into ancillas, copy the
output and reverse the computation to clear those ancillas. The gate and
workspace overhead must be bounded relative to that circuit.

DER-183 checks that the Boolean embedding is self-inverse, injective, and
reads f in the second slot when that slot starts at false.
[DER-183 reversible embedding](../../dag/derivations/29_computation/der_183_boole_from_difference.md)

To represent the resulting permutation as a unitary map, supply a complex
inner-product space with an orthonormal basis indexed by the classical states.
Permuting that basis preserves the inner product. Phase, superposition, tensor
composition and the probability rule require their stated structure. The uniform
quantum-circuit continuation is tracked by [OWE-60](../../atlas/atlas_claim_ledger.md#owe-60).

## 6. Quantum circuits and BQP

Declare qubit systems, an efficiently specified finite gate set, ancilla
preparation and computational-basis measurement with the Born rule. A
polynomial-time classical algorithm generates Cₙ, whose size is polynomial
in n. BQP contains the decision languages accepted with probability at least
2/3 on yes instances and at most 1/3 on no instances. Uniformity prevents a
noncomputable answer table from being hidden in the circuit family.

Approximation requires an error metric and a precision budget. If an L-gate
circuit replaces each gate by one within operator norm ε/L, a telescoping
sum bounds the total unitary error by ε. Efficient synthesis for a specified
dense gate set is a further theorem. Exact Q(i) matrices alone do not supply
every gate, state normalization, or asymptotic compilation guarantee.

Standard algorithms, error correction and fault tolerance are externally
developed theories with explicit hypotheses; see
[Watrous's course](https://arxiv.org/abs/2507.11536). Repository claims need
matching input families, cost bounds and error contracts. Neither a finite
gate simulation nor an algorithm for factoring decides whether NP⊆BQP or
whether P=NP. Quantum computing is therefore a conditional branch from
classical control plus admitted quantum structure, not a resolution of P/NP.

# From U0 to Computation: Types, Rewriting, Complexity, Irreducibility, and Quantum Information

**Authoring workspace:** `experiments/computation/papers/`

**Historical base of v0.9:** `origin/main` (`85aa5df29`, manuscript revision `v0.9` on branch `feat/wde-review-integration-and-bridges`)

**Target obligation:** `OWE-51` (`COMP-P-VERSUS-NP-OPEN` — remains `OPEN`)

**Earlier formal and executable verification (through v0.9):** `87` registered core Lean 4.33.0 computation/quantum modules (`2,461` receipt-checked theorems, `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`, zero Mathlib) + `3` quarantined `ExternalHosts` modules (`26` theorems, `22` using `Classical.choice`) + `8` `FromU0ToComputation` core Lean 4.33.0 modules (`387` public theorems, `92` zero-axiom, `[propext, Quot.sound]`) + `6` deterministic zero-float Python verification workers (`14/14` `unittest` cases passing, `6/6` double-run byte-identical UTF-8 JSON receipts, source manifests byte-checked).

---

## Abstract

What does Omega Codex actually capture along the road from its primitive pre-genesis difference `U0` (`DER-01` / `<>`) to what the wider literature calls computation, and what remains external, open, or missing? Consolidating three prior working essays folded verbatim into `sources/` (`computation_proofs.md`, `from_first_mark_to_quantum_computing.md`, `p_vs_np_and_eth_from_genesis.md`) alongside the synchronized `witnessed_difference_erasure/` study (`v0.6`, `DER-44977`–`DER-44992`) and the `dag/derivations/` corpus, we trace a 7-rung constructive staircase: (0–1) primitive separation, `OmegaOne` local-vs-global invariants, Tarski universes `UCode`/`WCodeSuccession`, and Boolean circuits; (2–3) word rewriting, deterministic `TM0` simulation, fixed-interpreter diagonalization, and authorization boundaries; (4) prefix-free Algorithmic Information Theory, `SKI` combinators, and reversible/finite Landauer erasure; (5) multiway causal invariance and computational irreducibility versus cellular-automaton shortcuts; (6) `StandardTapeClasses`, witnessed-difference erasure, full two-sided oracle-tape Baker–Gill–Solovay relativization, constructive Aaronson–Wigderson algebrization query evasion, live-port-indexed `ContractionDeriv` marginals and the Boolean Shadow Theorem, explicit zig-zag expanders alongside representation shortcuts, quantitative `r`-erased-mark solvers, and sparse symmetry-normalized `#P` compilation; and (7) `BookedPhase`, `CheapPhases`, exact Gaussian-integer and cyclotomic (`Z[zeta_8]`) quantum circuits including finite `QFT`, fault-tolerance recurrences, and commutative-monoid finite boundary pushforwards `(q_* w)(b)` separated from ordered `pathListPushforward`.

To test coverage gaps surfaced by the survey and unify the projection interface across both computation manuscripts, we contribute eight core-only Lean 4.33.0 modules (`FromU0ToComputation.*`: `387` public theorems, `92` zero-axiom, zero `Classical.choice`, zero `sorryAx`) and six zero-float stdlib Python scripts (`code/`, `evidence/`). We pair this synthesis with:
- (a) an 8-domain Completeness Audit separating `DERIVED`, `PARTIAL`, `IMPORTED`, `OPEN`, `MISSING`, and `REPORTED / UNCHECKED` claims;
- (b) a dated `2026-11-23` Perplexity AI `P = NP` search receipt (`Q1`–`Q15`, preserved byte-identically per `SHA256_MANIFEST.json`), a separately manifested `2026-11-24` live inspection receipt ([`../docs/pequalnp_and_external_lean_2026_11_24_receipt.md`](pequalnp_and_external_lean_2026_11_24_receipt.md)) covering `pequalnp.com` / `brilliant-hq/pequalnp-proofs` (`Apache-2.0`) and external Lean 4 / Rust radar ([`atlas/external_lean_sources.md`](../../../../external_lean_sources.md)), OpenAI log-perplexity disambiguation, and `REPORTED / UNCHECKED` quarantine of Oct–Nov 2026 ETH preprints;
- (c) stale-reference reconciliation of the three folded essays against `origin/main`; and
- (d) the M1 worktree/branch cleanup ledger (`../docs/evidence/cleanup_ledger.md`). Throughout, every result holds only on its declared terms, and **`OWE-51` (`COMP-P-VERSUS-NP-OPEN`) remains `OPEN`**.

---

## 1. Rung 0–1: Primitive Difference (`U0`), `OmegaOne`, Tarski Universes (`UCode`, `WCodeSuccession`), and Boolean Coding

### 1.1 From `<>` (`U0`) to Separated Alphabets and `OmegaOne`

**Ledger claim** `U0C-01`.

The Omega Codex derivation DAG starts at `U0` (`<>`) with `DER-01` (`N03-N09-PRIMITIVE-DIFFERENCE`, `fm/lean/PrimitiveDifference.lean`, `26` public theorems, `[propext, Quot.sound]`, `S0_lean_core_host` and `S1_off_diagonal_pair_witness`). A pair of bare marks without forms or terms of distinction cannot be told apart; introducing $n - 1$ unary separating forms on $n$ data separates every pair deterministically (`Computation.BooleFromDifference` / `COMP-C1-CANONICAL-SEPARATED-ALPHABET`).

Before arithmetic or Turing machines appear, `OmegaOne` (`omega_engine_applications/omega_codex_apps/codex_omega_one/OmegaOne.agda` under `--safe --without-K`; `lean4/WitnessedDifference/{OmegaHandoff,OmegaPaths,OmegaSubstitution}.lean`) isolates three presentation invariants on finite graphs and paths:

1. **Local vs. global topology (`OmegaOne.agda`, `OmegaHandoff.lean`):** Local mark and edge rosters (`Claim.mark`, `Claim.edge`) cannot distinguish a single 6-cycle from `TwoCycles` (two disjoint 3-cycles on `Fin 6`, `coverage_unrecoverable`); only global whole-component predicates (`Claim.whole`, `whole_sound`) capture connectivity.
2. **History vs. endpoint quotient (`OmegaPaths.lean`):** Typed finite rewrite trajectories `FinitePath R` (`historyCategory`) retain distinct parallel paths that collapse under the propositional truncation `Nonempty (FinitePath R)` (`endpointCategory`, `endpoint_reading_iff`), prefiguring multiway causal-history equivalence in §4.1.
3. **Renaming invariance (`OmegaSubstitution.lean`):** `renamePair` preserves verdicts (`verdict_invariant_under_rename`) iff the renaming map is injective on distinct pairs (`mapEnd_injective_iff`), diagnosing silent merging failures via `diagnoseSubst`.

### 1.2 Tarski Code Universes (`UCode`, `WCodeSuccession`)

Rather than importing host `Nat` or `List` unexamined, Stage 2 of the spine (`dag/derivations/08_spine/`) constructs inductive numbers and occurrence histories inside an explicit Tarski-style code universe (`fm/lean/Math/WitnessedDifference/CodeUniverse.lean`, `DER-14200`, `27` theorems, `[propext, Quot.sound]`):

- `UCode F : Type -> Type 1` closes over `empty`, `unit`, `floor`, `sigma`, `pi`, `subtype`, `quot`, and `wType`, with decoding `El : U F -> Type`.
- Under the `NoFloor` and `FibreNoFloor` guards, `noFloor_atMostOne` shows `Subsingleton (El u)`, `noFloor_no_bool_embeds`, and `noFloor_no_ends`: without a base `floor` distinction, the universe collapses to at most one element (`universe_nonSubsingleton_iff_floor`, `universe_two_iff_floor_two`).
- `WitnessedDifference.WCodeSuccession` (`DER-14201`, `46` theorems, `[propext, Quot.sound]`) defines `SuccCode := U.wType U.floor succArity`, `NCode := El SuccCode`, `zeroC`, `succC`, and `Type`-valued recursors `stepRec`, `iterRec`, `addC`, and `OccHistCode` inside `U Bool` with zero host `Nat`/`List`. Its separation theorems `z2_swap_no_stepRec` and `z2_swap_no_hom_to_ncode` show that propositional `Minimal` and `StepInjective` hold on `Bool` swap without yielding `HasTypeStepElim`, while `ncodeEquivNat` bridges to `DER-500`.

### 1.3 Boole, Fixed-Width Binary Coding, and Circuit Counting

With two separated poles in hand, `Computation.BooleFromDifference` (`DER-183`, `24` theorems, `8` zero-axiom, `[propext, Quot.sound]`) builds Boolean connectives, Shannon expansion, `NAND` completeness, and the involutive reversible embedding `(x, y) ↦ (x, y xor f x)`. `Computation.BinaryCoding` (`DER-184`, `19` theorems, `1` zero-axiom) constructs an injective fixed-width binary monoid homomorphism with explicit block decoder (`w = ceil(log_2 |alpha|) + 1` for nonempty alphabets), and `Computation.CircuitCounting` (`DER-185`, `44` theorems, `5` zero-axiom) establishes finite Shannon counting bounds for Boolean functions.

---

## 2. Rung 2–3: Rewriting, `TM0`, Fixed Interpreters, Halting, and Authorization

### 2.1 Contextual Word Rewriting and Deterministic `TM0` Simulation

`Computation.Rewriting` (`DER-182`, `5` theorems, `3` zero-axiom) and `Computation.WordRewriting` (`DER-186`, `91` theorems, `15` zero-axiom) formalize finite rule lists `(l, r)` over mark alphabets, one-hole word contexts, letter-map equivariance, and bounded-reach decidability. Under any length bound $L \ge |a|$, enumerating at most $\sum_{i=0}^L k^i$ words produces a sound three-valued verdict: `reachable` (witnessed within $L$), `unreachable` (closed under bounded steps at $L$), or `bound exceeded` (witnessing an escape step beyond $L$).

`Computation.TuringRewriting` (`DER-187`, `62` theorems, `11` zero-axiom) embeds deterministic single-tape Turing machines (`TM0`) into contextual word rewriting via boundary markers and a single state mark (`⊢ u^rev q a v ⊣`), establishing forward/backward step correspondence and halting-as-irreducibility using $|\Gamma| + |\Lambda| + 2$ marks. Importantly, `OWE-56` (`COMP-C4-UNBOUNDED-SUPPLY-IMPORT`, status `SUPPLIED_HOST_TERMS`) records explicitly that unbounded blank-tape supply is a supplied host term rather than an endogenous theorem of a closed finite regime.

Separately, `Computation.ReachCertificate` (`DER-702`–`DER-703`, `27` theorems) and `WitnessedDifference.ReachCheckerAsReach` (`DER-14901`, `156` theorems, `[propext, Quot.sound]`) construct a self-contained **57-mark** deterministic word-rewriting machine (`15` passive marks + `42` active marks: `19` right-looking + `23` left-looking, `checkerRules` preserving `activeCount w <= 1`) that decides certificate checking `ReachCertificate.check RL s t c = true` inside rewriting itself.

### 2.2 Halting Obstructions and External Host Quarantine (`ExternalHosts`)

Diagonal undecidability splits cleanly into two parts with distinct axiom footprints:

1. **Core class-relative halting (`[propext, Quot.sound]`, zero `Classical.choice`):** `Computation.DiagonalHalting` (`DER-188`, `35` theorems, `29` zero-axiom) establishes class-relative non-decidability given a `fixed_interpreter_in_rewriting_model` hypothesis. `Computation.KleeneDeciders` (`DER-16226`, `14` theorems), `Computation.KleeneArithmetic` (`DER-16227`, `21` theorems), and `Computation.CanonicalStartWord` (`DER-16228`, `15` theorems) construct total Boolean Kleene programs, primitive-recursive encoders, and explicit bottom-marked start words without `Classical.choice`.
2. **External Mathlib + TFQM interpreter (`ExternalHosts`, `Classical.choice` quarantined):** `lean4/ExternalHosts/` holds `3` modules (`ActivationReal` `8` theorems, `FixedInterpreter` `12` theorems, `KleeneEvaluation` `6` theorems; `26` theorems total, `22` using `Classical.choice`, `2` zero-axiom, pinned in `external_host_verification.json` to Lean `4.33.0`, Mathlib `db584cd6`, TFQM `fdf9bbd6`). Here `FixedInterpreter` restricts the compiled TFQM `TM1to0.tr (TM2to1.tr PartrecToTM2.tr)` machine `M0` (`G1 = Bool x (K' -> Option Gamma')`, `card G1 = 1,250`) to `{q // q in S0}`, discharges `OWE-55`, `OWE-57` (with `TerminalTrack` `DER-16219`), and `OWE-63` under explicit host terms, and establishes `no_mathlib_decider` over all finite `List Mark` words and Mathlib `Nat.Partrec.Code`.

### 2.3 Authorization Boundaries and `OWE-4264` Custody

`Computation.AuthorizationBoundary` (`DER-189`, `52` theorems, `48` zero-axiom) and `Computation.AuthorizationMachines` (`DER-190`, `51` theorems, `35` zero-axiom) formalize the gap between syntactic outcomes (halting, verified replay, or primitive distinction) and authorization policies:

- Any closed, rejection-sound, acceptance-sound terminalizer yields a total decider via its acceptance bit, so undecidability of validity blocks closed two-sided authorization.
- Factorization barrier (`self_receipt_splits_validity`, `control_report_not_adequate_for_marked_cell_contract`): physical site separation is neither necessary nor sufficient; a report `pi` decides validity only if it separates distinct validity classes.
- Token-coded `DirectTM` / `TokenCode` round-trips reject malformed inputs (`[]`, truncated frames, invalid symbol/move tags).

As verified in `dag/derivations/29_computation/owe_4264_auth_incompleteness_replay_audit.md`, all `42` files of the legacy `authorization_an_incompleteness_theory` source bundle (`11` `.lean` files, `79` theorems) are accounted for in `DER-188`–`DER-190`, `tfqm_auth_incompleteness` passes `32/32` offline Rust tests and explicit Lean `4.35.0` `auth_incompleteness_replay --formal-replay`, while `OWE-4264` stays `OPEN` in `dag/derivation_dag.json` pending Lean-discharge packet closure.

---

## 3. Rung 6: Complexity Classes, `StandardTapeClasses`, Witnessed-Difference Erasure, BGS, `CountDeriv`, and Expanders

### 3.1 `PolyTimeClasses`, `StandardTapeClasses`, Tag Colouring, and `Phi_1`

`Computation.PolyTimeClasses` (`DER-191`, `81` theorems, `13` zero-axiom) defines `InP M L`, `NP M pair L`, and `PEqualsNP M pair` relative to four abstract structures (`CostModel`, `PairLen`, `Projection`, `PairTransport`), alongside polynomial-time faithful presentation transport (`Proposition 6.1` in `p_vs_np_and_eth_from_genesis.md`). On `origin/main`, `14` `08_spine` TM/stack modules (`BinaryTMClock`, `TMProjection`, `CleanProjection`, `TMSequencing`, `TMClassCorrespondence`, `BinaryStackTape`, `StackRoutines`, `StackMachineSimulation`, `StackTransfers`, `StackSubroutine`, `TapePairMap`, `StackCounting`, `UnaryWitnessBudget`, `TapeWitnessGuard`) discharge `OWE-54` (`tm_cost_model_laws`), and `Computation.StandardTapeClasses` (`DER-16233`, `9` theorems, `[propext, Quot.sound]`) establishes `p_iff : StandardP L <-> InP model L` and `np_iff : StandardNP L <-> NP model tpair L`, discharging `OWE-62`. Meanwhile, **`OWE-51` (`COMP-P-VERSUS-NP-OPEN`) remains `OPEN`**.

Across finite reductions and cochain obstructions, the root estate registers:

- **Automata & circuits:** `Computation.SeparatedWordsStateBound` (`DER-210`, `38` theorems, Myhill–Nerode / DFA state lower bounds), `Computation.SortingNetworkObstructions` (`DER-211`, `48` theorems), `Computation.LocalTableau` (`DER-16200`, `10` theorems, discharging `OWE-52` for clocked local machines), and `Computation.SATGraphGadgets` (`DER-16210`, `21` theorems, discharging `OWE-53` Karp reductions to NAE-3-SAT, 3-colouring, and MAX-CUT).
- **Tags & signed sums:** `Computation.TagColouring` (`DER-192`, `78` theorems: 1-bit bipartite parity vs $b \ge 2$-bit graph colouring), `Computation.SignedSumCount` (`DER-193`, `60` theorems: $\mathbb{F}_2$ polynomial signed sums), `CheckSearchCost` (`DER-12900`, `38`), `SignCancellation` (`DER-12901`, `18`), `CertificateVerifier` (`DER-12902`, `45`, paired with `ErasingReach` `DER-16202` / `OWE-10900`), and `PeelOneForm` / `PeelCandidateBounds` (`DER-11000`, `DER-16214`, `OWE-9000` discharged).
- **`Phi_1` coefficient dichotomy (`OWE-58`):** `PhiOneDichotomyFixtures` (`DER-12910`, `15` theorems) derives rational weak duality (`phi1_weak_duality`), soundness of a supplied zero-gap optimality certificate (`zero_gap_certifies_global_min`), and the torsion counterexample `rp2_torsion_q_vs_z_gap` ($\min_{x \in \mathbb{Q}} |1 - 2x| = 0$ versus $\min_{k \in \mathbb{Z}} |1 - 2k| = 1$, showing rational LP relaxation does not compute the integer optimum on arbitrary 2-complexes with torsion). General strong duality with attainment, Khachiyan's polynomial-time LP algorithm, and graph integrality remain `IMPORTED` results rather than theorems of `DER-12910`. On the modular side, `ModularDigons` (`DER-16208`, `7` theorems) derives general finite reductions: the colouring/threshold equivalence over $\mathbb{Z}/p$ ($p \ge 3$), the construction's size identity, and the binary cut-cost identity $|E| - \mathrm{maxcut}(G)$ over $\mathbb{Z}/2$, while general $\mathbb{Z}/p$ ($p > 2$) hardness and integer optimization on arbitrary 2-complexes remain open (`Conj 4.5`, see erratum in §8).

### 3.2 Witnessed-Difference Erasure (`DER-44977`–`DER-44992`, Synchronized `v0.6`)

The companion computation paper package ([`experiments/computation/witnessed_difference_erasure/`](../witnessed_difference_erasure/README.md), `v0.6`, `16` core Lean 4.33.0 modules, `470` public theorems [`78` zero-axiom] / `744` receipt-checked declarations [`151` zero-axiom], `[propext, Quot.sound]`, all included inside `computation_29`) probes `OWE-51` through **witnessed-difference erasure** and incorporates all post-PR #526 and PR #559 interface strengthenings, cost-model refinements, countermodels, and bridge theorems:

- **Zero-axiom erasure equivalence, grammar/charge separation, & three-target symmetry (`DER-44985`, `WitnessedOccurrenceCost`):** `pequalsnp_iff_second_end_erasure` (`0` axioms) shows `PEqualsNP M pair` holds iff erasing a polynomially bounded second end preserves polynomial decidability. Holding run charge fixed at output length (`SameRunChargeAsOutputLength`), `fnModel` collapses `InP` and `NP` to `Nonempty (DecidablePred L)` (`0 Classical.choice`) while `oOutLenModel diagOracle` keeps `searchLang diagOracle` in `NP \ P`. Separating **three** symmetry targets—decision (`FibreDecision`), witness selection (`IsSection`), and equivariant selection (`IsEquivariantSection` naming both `actE` and `actB`)—contrasts forgotten-base `Bool → Unit` (`2` ordinary sections, `0` swap-equivariant) with actual punctured-Fano boundary projection onto `{000, 111}` (`0` fixed full colourings, `25` ordinary sections, **`5` equivariant sections**, `fano_boundary_projection_equivariant_sections`, `0` axioms).
- **1-bit erasure threshold, indexed-array partial erasure, explicit-finite `×1` linear patches, & sparse `#P` compilation (`DER-44977`, `DER-44978`, `DER-44982`, `DER-44986`, `DER-44990`, `DER-44991`):** Retaining 1 witness bit per 3-occurrence report reduces compatibility to bipartiteness (`TagColouring` / `SignedGraphBalance`), whereas erasing it gives Monotone NAE-3-SAT (`AllMixed`); across `r` erased marks out of `m` reports, the indexed-array solver `solvePartialErasureArr` (`DER-44990`) over contiguous length-`n` `Array` stores (`SizedArr n α`) decides `PartiallyMarkedSat` in $\le 2^r (13n + 21m + 7)$ store/list operations in the unit-cost indexed-array model (`solvePartialErasureArr_spec`, `quantitative_erasure_regimes_arr`), refined against the abstract visit-count solver `solvePartialErasure` (`\le 2^r(2n + 6m + 2)` visits; `functional_closure_lookup_depth_counterexample` witnesses `28` nested-closure color comparisons vs `17` visits on `8` edgeless vertices). Every decidable $k$-ary Boolean relation is realized on an explicitly enumerated finite carrier (`Fin (k + m)`, `LinearParsimoniousFin`, `DER-44982`) by a strictly 3-uniform, strictly linear, exact `×1` parsimonious patch iff it is invariant under global pole flip. Because global pole flip forces even unpinned counts (`x ∨ y` has `3` models, `x_or_y_three_models_unpinned_impossible` in `DER-44980`) and rectangular `FinLinWire` (`DER-44986`) introduces `2^U` unused-flag copies (`finLinWire_unused_flag_doubles_witness`), `SparseCountingCompiler` (`DER-44991`) allocates `|W| = |V| + \sum_c |c| + 3` wires (`SparseWire`, `allSparseWires_length`, `U = 0`) and compiles CNFs and clocked `LocalTableau.Machine` instances in **linear** size `O(|V| + Σ|c|)` (`31 * cs.length` reports via `cnfToSparseDetSigned` and `cnfToSparseLinearMonotone`) with exact symmetry-normalized `#P` counts `pinned = #F` and `unpinned = 2 · #F` (`sparse_counting_compiler_main`, `local_machine_sparse_counting`), elementary size/exponent arithmetic (`eth_linear_vs_quadratic_exponent_transfer`), `m(6\lceil\log_2(N+1)\rceil + 6)` self-delimiting binary encoding (`encodeReportBin_length_le`, `encodeHypergraphBin_length_le`), and unary-vs-binary clock accounting.
- **Local replacement obstructions, sealed-interior modularity, planar matchgate fans, & crossing normalizations (`DER-44979`, `DER-44980`, `DER-44983`):** Linear `AG(2,3)` is UNSAT and Fano-free (`ag23_no_7v_6e_subpatch`); double-punctured `AG(2,3)` gives the `×1` forced-equality patch; hyperforests are Boolean-support transparent on `|B| <= 3` non-edge ports (`|B| = 4` exact threshold); mod-5 blindness holds on **sealed-interior** punctured-Fano patches (`mod5_blindness_countermodel`) and can break when outside reports touch interior vertices (`fano_unsealed_interior_breaks_mod5`: `halfCount = 4` on `7` vertices, and strictly linear `halfCount = 1` on `14` vertices); unit-wire matchgate crossings cancel `4 -> 1` and `k`-crossing single-wire fans collapse `2^k -> 2` into two pole-pinned diagrams of `k` nested non-crossing chords `(1 + i, 2k + 1 - i)` and `2` boundary pins at `0` and `k + 1` whose local `phasedWire` pairs satisfy `fourPortResidual = 0` while the ordinary fan sum need not (`planarFanChords_length`, `planarFanChords_planar_noncrossing`, `phasedWire_parallel_pfaffian_zero`, `planar_fan_ordinary_and_fermionic`; `fourPortResidual unitOrdinary = 2` at `k = 1`), disjoint-pair crossings vanish under both weight-5 `adjacent` (`1,562,500` unsigned, `±390,625` signed) and unit-weight `unitAdjacent` (`2,500` unsigned, `±625` signed, `disjoint_two_crossings_normalizations`), and binary affine covers blow up as `⌈(3/2)^m⌉` even on an easy chain.
- **Two-sided BGS relativization, live-port `ContractionDeriv` + Boolean Shadow, and expanders beside shortcuts (`DER-44981`, `DER-44984`, `DER-44987`–`DER-44990`):** `OracleTapeBGS` (`DER-44987`) completes **both** sides of **Baker, Gill, and Solovay (1975)** on `StandardTapeClasses` (`bgsOracle` separating and `bgsCollapseOracle` collapsing via `collapseQueryWord` strict `< M + 1` vs `≥ M + 5` query-length decrease and verifier-dependent polynomial `collapseQueryClean_poly`, `bgs_full_relativization`). `CountDerivLowerBounds` (`DER-44988`) indexes read-once `ContractionDeriv rs L P` by live ports (`hlive : x ∈ P` and full removal `removePort P x` in `project`, blocking both the `12 ≠ 6` double-projection overcount and the `4 ≠ 2` repeated-port overcount on `NAE(0, 0, 1)` and establishing exact marginals `contractionDeriv_eval_eq_marginal`), establishes the **Boolean Shadow Theorem** (`shadowDeriv`, `countDeriv_shadow_eval`, `countDeriv_zero_refutation_iff_support_refutation`, linking nonnegative zero-count refutations to **Ben-Sasson and Wigderson 1999** width/size transfer; `signed_addition_breaks_shadow`), and lifts balanced-cut and `Int` factor-rank bounds to the explicit **Reingold, Vadhan, and Wigderson (2002)** zig-zag expander family `expanderG t` (`N_t = 37^(6+8t)`, `DER-44989`: `≥ 370,000 * N_t` single-port reversal defects and `≥ 2^(N_t / 43)` read-once `ContractionDeriv` entries)—right beside `ShortcutsAndQuantitativeErasure` (`DER-44990`), where `#Models(graphAssembly G) = 2^{c(G)}` computes exact count **`2`** on `expanderG t` via `numComponents = 1` (`expanderG_shortcut_beside_contraction`), demonstrating representation sensitivity.

---

## 4. Rungs 4, 5, and 7: Newly Mechanized Bridges (M2 Lean 4.33.0 & M3 Exact Python)

To address the gaps outside classical Turing complexity—specifically multiway finite labeled-path equivalence and confluence, cellular-automaton irreducibility vs shortcuts and finite-clock time hierarchy, prefix-free Algorithmic Information Theory, `SKI` combinators and finite Landauer erasure, exact algebraic quantum circuits and finite cyclotomic `QFT`, constructive algebrization query evasion, and commutative-monoid finite boundary pushforwards—this package contributes `8` core-only Lean 4.33.0 modules (`387` public theorems, `92` with `0` axioms `[]`, all within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`, zero Mathlib; audited in `../docs/evidence/lean_axiom_audit.json`) paired with `6` deterministic zero-float Python scripts (`../docs/evidence/python_suite_receipt.json`, `14/14` `unittest` cases passing, `6/6` double-run byte-identical). **Carrier scope note:** these eight modules work directly over Lean host `Nat`, `Int`, `List Bool`, and `Fin` rather than importing `PrimitiveDifference` or `WCodeSuccession`; connecting their carriers back to `U0` (`DER-01`) passes through the root spine bridge (`WCodeSuccession.ncodeEquivNat`, `DER-14201`).

### 4.1 Multiway Rewriting, Finite Labeled-Path Equivalence, and Confluence (`MultiwayCausalInvariance.lean`, `28` theorems, `6` zero-axiom)

Anchoring `DER-182`, `DER-89` (`WitnessedDifference.LocalToGlobalConfluence`), `OmegaPaths`, and `R7DisjointInterchange`, `FromU0ToComputation.MultiwayCausalInvariance` (`614` lines) formalizes finite labeled-path equivalence and confluence without assuming global termination:

- **Typed labeled paths & Mazurkiewicz trace quotient:** `MultiwaySys S L` carries partial redex application `apply : L -> S -> Option S` and a symmetric, irreflexive independence relation `indep`. Type-valued finite paths `MPath M s t` preserve every event label and intermediate state (`MPath.append_nil`, `MPath.append_assoc`, `MPath.labels_append`, `MPath.length_append`, `mpath_from_normal_form`). `HistoryEqv` defines the congruence closure of witnessed commuting independent squares `a; b ~ b; a` (`historyEqv_append_right`, `historyEqv_append_left`, `historyEqv_append`, `historyEqv_length`, `historyEqv_label_count`).
- **Confluence, normal-form uniqueness, and operational path-length bound without termination:** On declared `IndepDiamond` and `Orthogonal` terms, `strip_lemma_history` and `causal_invariance_join_and_history_eqv` show that any two finite paths from `s` join at a common descendant `u` with `HistoryEqv`-equivalent completed paths, yielding confluence (`causal_invariance_isConfluent`). If two paths end at normal forms, `causal_invariance_normal_form_and_foliation` identifies the endpoints and establishes `HistoryEqv` equivalence, equal lengths, and equal label multiplicities. Moreover, `causal_invariance_path_length_le_normal_form` shows that if one path reaches a normal form in `N` steps, every finite path from that state has length at most `N`.
- **Word-rewriting instances & negative controls:** `word_disjoint_diamond` supplies list-context associativity equalities; `swap2Sys` (`Fin 3` offsets `0, 1, 2`) and `swap2NatSys` (all `Nat` offsets, `swap2NatSys_orthogonal`, `swap2NatSys_indepDiamond`) instantiate `[false, true] -> [true, false]` bubble-swap rewriting on `List Bool`. Two negative controls bound the contracts: `collideSys` on `[false, true, false]` reaches distinct normal forms `[false, false, false]` and `[true, true]` (`non_confluent_colliding_redex_countermodel`), while `seqSys` ($0 \xrightarrow{\text{false}} 1 \xrightarrow{\text{true}} 2$, zero-axiom `seqSys_orthogonal` and `seqSys_sequential_enabling`, `seqSys_indepDiamond`) shows that vacuous `Orthogonal` and `IndepDiamond` do not by themselves establish causal reorderability of sequential events.

`code/multiway_causal_check.py` (`../docs/evidence/multiway_receipt.json`, SHA-256 `270b72...2f09`) performs finite token-provenance causal-DAG isomorphism checks across `4` confluent examples (`adjacent_1212` `5` states / `2` paths / `2/2` diamonds; `causal_chain_abdabd` `10` states / `6` paths / `8/8` diamonds; `disjoint_gap_12012` `4` states / `2` paths / `2/2` diamonds; `disjoint_three_12012012` `8` states / `6` paths / `12/12` diamonds—all `24/24` diamonds commuting with canonical causal DAG isomorphism across every foliation), `2` non-confluent countermodels (`colliding_two_rules_abc` -> `["ay", "xc"]`; `self_overlap_single_rule_aaa` -> `["ab", "ba"]`), a depth-`4` truncation guard on non-terminating `R_grow` (`a -> ab`), and the `boundary_projection_bridge` checks across `CommAddMonoid` (`Bool`/`Nat`/`Int`/`GI`) and ordered `pathListPushforward` (§4.8).

**Scope boundary:** `MultiwayCausalInvariance.lean` formalizes finite labeled-path equivalence and confluence under declared contracts; it does not define an event-occurrence type, a causal dependency graph, graph isomorphism, or residual-redex position transport for length-changing rules. The token-provenance causal-DAG checks belong to the Python examples (`code/multiway_causal_check.py`), while the general path-to-causal-DAG bridge, infinite Ruliad completions, and `IMG-02` causal poset windows remain open formalization obligations.

### 4.2 Computational Irreducibility, Rule-90 Dyadic Shortcut, and Clocked Time Hierarchy (`IrreducibilityAndHierarchy.lean`, `37` theorems, `6` zero-axiom)

Related to §7 of `p_vs_np_and_eth_from_genesis.md`, `FromU0ToComputation.IrreducibilityAndHierarchy` (`1,021` lines) mechanizes separation between exact-fuel language classes and checks additive and non-additive elementary cellular automata. **`Conjecture 7.1` itself—whether $o(t)$ shortcuts are invariant under polynomial-time faithful presentation changes—remains `OPEN`**, because a faithful polynomial translation (such as one with quadratic overhead) can absorb an $o(t)$ shortcut unless the quantitative transport obligation $\text{encoding cost} + \text{shortcut simulation cost} + \text{decoding cost} = o(\text{target simulation clock})$ holds.

- **Constructive exact-fuel time hierarchy (`time_hierarchy_separation`):** Over an abstract `ClockedEvalModel` and `UniversalClockedSim` (with a program encoding and left-inverse decoder, monotone fuel, and the stated diagonal simulator laws), `diagLang` belongs to `DTIME M T` and lies outside `DTIME M t` when `SimDominates` holds. Here `DTIME M t` denotes the exact supplied fuel bound `t` on every input (not a union over constant multiples), and the concrete countable interpreter `CModel` (built from syntactic `ClockSpec` clocks, `CProg` programs, `dPair`/`dDec`, and `wordToNat`/`natToWord`) charges its declared fuel budget rather than tape-machine transitions, yielding `concrete_poly_hierarchy` ($(n+1)^k$ vs $(n+1)^{k+2}$), `concrete_linear_vs_quadratic`, and the necessity negative control `same_clock_no_separation` (`¬ SimDominates cOverhead t t`).
- **Exact Rule-90 dyadic shortcut, `2^(popcount t)` read-count law, and Rule 110 / Rule 30 non-additivity:** On `Int -> Bool`, `rule90Step_eq_caStep`, `rule90_isAdditive`, `rule90_iter_additive`, `rule90_dyadic_shortcut` ($2^k$-step rule equals $x_{i - 2^k} \oplus x_{i + 2^k}$ from `2` tape reads), `rule90Fast_eq` (equality with direct iteration for every `t`), and finite cyclic `Fin 8` check `rule90Fin8_shortcut_4` formalize the Lucas/$\mathbb{F}_2$-linear identities. Quantifying the recursive evaluator's exact query cost, `rule90FastReads_eq_two_pow_popcount` establishes $R(t) = 2^{\operatorname{popcount}(t)}$ tape reads at logarithmic recursion depth (`rule90FastReads_pow2`: `2` reads at $t = 2^k$; `rule90FastReads_mersenne`: $2^k = t + 1$ distinct reads at $t = 2^k - 1$; `rule90FastReads_7`: `8` reads at $t = 7$). Conversely, `rule110_not_additive`, `rule30_not_additive`, and `rule110_breaks_dyadic_shortcut` exhibit explicit finite countermodels refuting $\mathbb{F}_2$-linearity and the dyadic shortcut formula.

#### U0C-15: Clocked hierarchy and Rule 90

**Statement** `time_hierarchy_separation` gives a language in the larger fuel class and outside the smaller one. `rule90Fast_eq` identifies the dyadic computation with Rule 90 iteration at every tape position and step count.

**Holds On (Terms)** The hierarchy uses `UniversalClockedSim` and `SimDominates` over `ClockedEvalModel`. `CModel` charges its `CProg` evaluator by definition. Rule 90 uses XOR of the two neighboring cells on Boolean tapes.

**Discharges / Extends** The hierarchy gives a separation for the declared model's fuel charge. The Rule 90 rewrite uses at most one stride pass per set bit of the step count. On a periodic ring a pass updates each cell once and uses constant-time wrapped indexing under the stated array cost model.

**Counterexamples / Excluded Scope** countermodel: The three stride levels for seven Rule 90 steps expand to eight distinct input cells at offsets `-7, -5, -3, -1, 1, 3, 5, 7`. Flipping any one flips the output. obstructs: A logarithmic recursion depth alone gives no logarithmic bound on the number of input cells read by the recursive evaluator. The charged `CProg` result gives no time bound for an implementation on `StandardTapeClasses`.

**Lean / Rust / Receipt Pointers** [Lean module](../lean4/FromU0ToComputation/IrreducibilityAndHierarchy.lean), [finite Python replay](../code/ca_shortcut_and_hierarchy.py), and [replay receipt](../docs/evidence/irreducibility_receipt.json).

`code/ca_shortcut_and_hierarchy.py` (`../docs/evidence/irreducibility_receipt.json`, SHA-256 `e6286a...49ba`) verifies `218` Rule-90 comparisons (all `32` width-5 states, `25` periodic ring checks across widths `5, 7, 8, 11, 16` x `k = 0..4`, `4` arbitrary-step checks at `steps = 13`, `4` lightcone-padded checks), an unreflected boundary negative control (`width = 4`, `steps = 2`, `mismatch_indices: [0]`), Rule-30/110 non-additivity witnesses at `t = 1, 2`, `6/6` halting `TM0Program` diagonal separations (`t(n) = n + 4`, `T(n) = 6n + 24`, `SIM_STEP_MULTIPLIER = 4`; `infinite_loop_mover` and `clock_exceeder_chain` exceed `t(n)`), an insufficient-budget negative control (`T_bad = 17`, `timed_out_interpreter: true`), and malformed-code budget boundary checks (`budget = decode_cost` times out while `budget = decode_cost + 1` rejects cleanly). Note on fuel convention: `run_tm0` checks halting at the start of each loop iteration, so entering a halting state on the final step requires one additional unit of fuel to be observed as halted.

### 4.3 Algorithmic Information Theory (`AlgorithmicComplexity.lean`, `41` theorems, `1` zero-axiom; `SourceCoding`, `62` theorems)

Extending `Computation.SourceCoding` (`DER-501` finite Kraft inequality and converse, `DER-502` integer single-shot source coding, `62` theorems, `13` zero-axiom), `FromU0ToComputation.AlgorithmicComplexity` (`808` lines) builds choice-free prefix-free Kolmogorov complexity $K_M(x)$:

- **Prefix machines & constructive invariance:** `PrefixMachine` carries computable Boolean `isPrefix` (`isPrefix_eq_of_length_eq`, `isPrefix_iff_listPrefix`) and prefix-free halting domains. Both unary-tagged `univMachine` (`e + 1` bit overhead) and binary-tagged `pairMachine` (`1`-bit overhead) satisfy `invariance_theorem` (`invariance_pair_left`, `invariance_pair_right`).
- **Choice-free incompressibility & Kraft bridge:** Using local `nodup_length_le_of_subset`, `bitLists`, `allWordsLt`, and computable `Bool` predicate `isCompressible` (avoiding `Classical.propDecidable`), `incompressibility_counting`, `exists_incompressible_string`, and `exists_incompressible_at_full_length` establish that fewer than $2^{n-k}$ strings of length $n$ admit descriptions shorter than $n - k$. The finite compression test evaluates a supplied total `Option`-valued function on finitely many descriptions; it does not decide whether arbitrary partial programs halt. `prefixMachine_kraft` derives `kraftSum L ps <= 2^L`, yielding `prefixMachine_halting_count_lt_of_short` and zero-axiom `decide` witnesses (`threeCode_kraft_decide`, `unaryLen_incompressible_decide`).

`code/prefix_complexity_census.py` (`../docs/evidence/ait_receipt.json`, SHA-256 `3ec70f...6786`) enumerates all `677` prefix-free tables up to depth `3` (`26` Kraft-tight), verifies exact `Fraction` invariance gaps for `V_const` (`c = 3`), `V_lit` (`c = 2`), and `V_rep` (`c = 1`) inside `U` (`139` programs, Kraft sum `223/256`), checks all `126` binary strings of lengths `n = 1..6` against pigeonhole bounds, and rejects two negative controls (`["0", "10", "11", "00"]` at Kraft sum `5/4`, and `["0", "01"]`).

**Scope boundary:** `univMachine` simulates an indexed family `fam : Nat -> PrefixMachine` rather than embedding `Partrec` prefix Turing machines; Chaitin's $\Omega$ as a real number and real-valued Shannon entropy (`OWE-59`) remain outside core Lean.

### 4.4 `SKI` Combinators, Reversible Gate Basis, and Finite Landauer Erasure (`CombinatorAndReversibleBasis.lean`, `51` theorems, `22` zero-axiom)

`FromU0ToComputation.CombinatorAndReversibleBasis` (`826` lines) bridges untyped combinator rewriting to reversible circuit bases and combinatorial Landauer bounds (`IMG-09` seed):

- **`SKI` combinator algebra & failure of strong normalization:** Inductive `SKI`, `SKIStep`, `SKIReach`, and `SKIPlus` derive `skk_identity` (`I x ->+ x`), `sk_composition_B` (`B f g x ->+ f (g x)`), `mockingbird_replicates` (`M x ->+ x x`), `omega_self_replicates` (`(S I I) (S I I) ->+ (S I I) (S I I)`), constructive failure of strong normalization `omega_not_terminating` (`¬ Acc (fun y x => SKIStep x y) (.app skM skM)` via a 5-state `Acc` cycle, `0` axioms — noting this witnesses a diverging cycle rather than asserting every reduction strategy diverges or no normal form exists), and explicit argument erasure `k_erases_distinct_arguments` (`0` axioms).
- **Reversible gates, finite Landauer fiber bound, and exact general minimum sink:** `toffoli` and `fredkin` on `Bool x Bool x Bool` are involutive and injective (`toffoli_involutive`, `fredkin_involutive`, `fredkin_conserves_weight`, all `0` axioms), simulating `NAND`, `NOT`, and `AND` with fixed ancillas (`toffoli_simulates_nand`, `fredkin_simulates_not_and`), whereas 2-bit `NAND` admits no bijection (`nand_no_two_bit_bijection`, `0` axioms). On finite spaces `Fin (2^k * m)` (`m > 0`), projecting out $k$ bits (`dropBits`, `packFin`, `unpackFin`) has uniform fiber cardinality $2^k$ (`prod_erasure_uniform_fiber`, `fin_erasure_uniform_fiber`), forcing `landauer_k_bit_erasure_not_injective` and `reversible_fin_sink_lower_bound` ($2^k \le s$ sink states for any injective dilation). Generalizing beyond uniform bit-dropping, `general_reversible_sink_exact_min` establishes that for any finite report map `f : Fin n -> Fin m`, the minimum sink cardinality admitting an injective dilation `U : Fin n -> Fin m x Fin s` with `(U x).1 = f x` is exactly `maxFiber n m f = max_b |f⁻¹(b)|`, with matching lower bound (`general_reversible_sink_fiber_lower_bound`) and constructive within-fiber-rank realization (`minSinkDilation`, `minSinkDilation_injective`).

`code/toffoli_and_ski_check.py` (`../docs/evidence/combinator_reversible_receipt.json`, SHA-256 `2eee20...d041`) verifies `SKK x -> x` (`2` steps), `B f g x` (`4` steps), `omega_self_replication` growth `27 + 6k` at step `k(k+2)` (`checkpoints [0, 3, 8, 15]`), `toffoli`/`fredkin` bijectivity on `domain_size = 8`, single-Toffoli `NAND` and Bennett 3-`AND` uncompute clearing ancillas to `0`, and uniform $2^k$ fiber tables (`n = 1..4`, `nand` sink bits `2` vs `xor` `1`).

### 4.5 Quantum Information, `BookedPhase`, `CheapPhases`, Fault Tolerance, and Circuit Bridge (`QuantumCircuitBridge.lean`, `77` theorems, `5` zero-axiom)

The root estate already carries a substantial core-Lean quantum circuit and fault-tolerance foundation (`[propext, Quot.sound]`, zero `Classical.choice`, zero Mathlib):

- **`BookedPhase` (`DER-9800`–`DER-9818`, `19` modules, `405` theorems, `10` zero-axiom; `DER-9819` absent):** Exact $\mathbb{Z}[i]$-valued multilinear phase plus affine $\mathbb{F}_2$ support (`Kernel`, `38` theorems), Clifford+CCZ compiler (`CCZCompiler`, `20` theorems), Choi/unitarity/projective equivalence (`Choi`, `ChoiCCZ`, `ProjEquiv`, `Unitarity`, `Checked`), and the exponential lower bound on booked AQ circuits (`LowerBound`, `20` theorems: 3rd discrete difference `4 | D3`, `aq_third_difference`, `local_aq_bound`).
- **`CheapPhases` (`DER-9820`–`DER-9824`, `5` modules, `79` theorems, `29` zero-axiom):** `CliffordFromBookedPhases` (`16` theorems: `V, P` generate the 24-element projective / 96-element raw Clifford group on 6 stabilizer rays; dropping `P` or `V` collapses the projective group to size `8`), `SymplecticPresentation` (`13`), `WeightsFromTable` (`11`), `QutritWigner` (`10`), and `EighthTurnBoundary` (`29` theorems: `T = diag(1, zeta_8)` over $\mathbb{Z}[\zeta_8]$, `ht_never_scalar` via parity ring map $\mathbb{Z}[\zeta_8] \to \mathbb{F}_2$).
- **Circuit error, fault-tolerance recurrences, and Bloch decay:** `Computation.RationalCircuitError` (`DER-16211`, `6` theorems) establishes operator-norm error telescoping (`Within A B r`, `telescope` sum $\le \sum e_i.r$) on dense $\mathbb{Q}(i)$ unit balls, discharging the finite rational slice of `OWE-60`. `Computation.FaultToleranceRecurrences` (`DER-194`, `68` theorems, `6` zero-axiom) uses cleared-denominator `Int`/`Nat` pairs to derive queue boundedness (`H * L <= (H - G) * Mu`), linear union-bound non-decay, and concatenation threshold trichotomy (`threshold_trichotomy`, `model_viable_iff`), while `WitnessedDifference.BlochDecay` (`DER-16209`, `12` theorems) discharges the $\mathbb{Q}$-Bloch slice of `OWE-61` (leaving `QcEntropySink`'s complex $U(d)$ trace-distance supremum in external TFQM). `DiscreteGroverSearch` (`lean4/Tfqm/`) provides the TFQM `Quad3 = Z[sqrt(3)]` witness.

Complementing these in core Lean, `FromU0ToComputation.QuantumCircuitBridge` (`978` lines, `77` theorems, `5` zero-axiom) constructs cleared-denominator quantum circuits directly over `GI := Int x Int` ($\mathbb{Z}[i]$) with dyadic scaling $2^k$, and establishes exact correspondence theorems connecting Lean's circuits to Boolean `toffoli` and to the Python replay scales:

- `ScaledUnitary scaleExp2 U` (`U† U = 2^k · I`, `U U† = 2^k · I`) satisfies `dual_action`, `scaledUnitary_compose`, and `scaledUnitary_normSq` (`||U v||^2 = 2^k ||v||^2`), instantiated for `X`, `Z`, `S`, `H2`, `CNOT`, `CZ`, `H2All`, `CCZ`, and `Toffoli`. Under the declared Born measurement reading, $U^\dagger U = 2^k I$ corresponds to the normalized unitary operator $2^{-k/2} U$, and for any nonzero cleared-denominator state $v$, computational-basis probabilities are $\Pr[x] = |v_x|^2 / \sum_y |v_y|^2$. Under the explicit 3-bit bijection `encodeBits3` / `decodeBits3` (both `0` axioms `[]`), `matToffoli_agrees_with_boolean_toffoli` verifies that `matToffoli : QMat 8` acts identically on computational basis states to `CombinatorAndReversibleBasis.toffoli`.
- **Deutsch–Jozsa (`n = 2`, `N = 4`) & Lean ↔ Python ancilla correspondence:** Across all `8` promise oracles (`2` constant, `6` balanced among the `16` two-bit Boolean functions), Lean's 2-qubit phase-oracle circuit `djMatrix` (`ScaledUnitary 4`, total squared norm `16`) yields amplitude `±4` and squared weight `16 / 16` (probability `1`) on `|00>` for constant functions (`deutsch_jozsa_constant_cert`) and `0 / 16` on `|00>` for balanced functions (`deutsch_jozsa_balanced_cert`), contrasted against `classical_single_query_cannot_separate` (for every single query `q : Fin 4`, constant `fc` and balanced `fb` agree at `q`). By contrast, Python's 3-qubit reversible Boolean-oracle replay (`exact_qi_circuit_replay.py`) retains an unnormalized `|0> - |1>` ancilla, giving total squared norm `32` and ancilla-summed weight `32 / 32` for constant functions. `dj_python_ancilla_correspondence` (`ψ_Python,DJ(x, b) = (-1)^b · ψ_Lean,DJ(x)` across all `16` two-bit functions), `dj_python_weight_eq_two_mul_lean`, and `dj_lean_and_python_total_normSq` (`16` vs `32`) mechanize the exact refinement between both representations.
- **Grover (`N = 4`) & Lean ↔ Python scale correspondence:** Lean's compiled circuit `groverCircuit` (`ScaledUnitary 6`, using compiled diffuser `groverDiffuser2` of `ScaledUnitary 4`) yields target amplitude `8` and squared weight `64 / 64` (probability `1`) across all `4` marked states (`grover_n4_one_step_all_targets`, `grover_n4_target_normSq_all`). Python uses the half-scale diffuser `D_tilde` (`ScaledUnitary 2`, circuit `ScaledUnitary 4`), yielding target amplitude `4` and squared weight `16 / 16`. `groverDiffuser_lean_eq_two_mul_python`, `grover_lean_eq_two_mul_python` ($\psi_{\mathrm{Lean,Grover}} = 2 \cdot \psi_{\mathrm{Python,Grover}}$), and `grover_lean_vs_python_normSq` (`64/64` vs `16/16`) establish the exact factor-of-2 correspondence across all `4` targets.
- **Cleared-denominator integer eighth-turn check:** `QSqrt2I` stores four integer coefficients representing $c_0 + c_1 i + d_0 \sqrt{2} + d_1 i\sqrt{2}$; zero-axiom `eighth_turn_squares_to_quarter_turn` (`[]`) checks the cleared scalar identity $(\sqrt{2} + i\sqrt{2})^2 = (2\zeta_8)^2 = 4i$ (corresponding to $T^2 = S$ after normalization). `QuantumCircuitBridge.lean` does not implement the rational field $\mathbb{Q}(\sqrt{2}, i)$ or a $T$-gate matrix over it (the ring $\mathbb{Z}[\zeta_8]$ and controlled-`T` matrix appear in `CyclotomicQFT.lean`, §4.7).

`code/exact_qi_circuit_replay.py` (`../docs/evidence/quantum_bridge_receipt.json`, SHA-256 `b1c8c0...1c56`) replays all gate unitarities, `toffoli_via_h_ccz_h`, enumerates all `16` 2-bit Boolean functions (checking $\psi_{\mathrm{Python,DJ}}(x, b) = (-1)^b \psi_{\mathrm{Lean,DJ}}(x)$ on all `16` truth tables and executing all `8` promise cases: `constant_count = 2`, `balanced_count = 6`, `classical_1query_separating_positions = 0`, `lean_total_norm_sq = 16`, `python_total_norm_sq = 32`), and checks all `4` `N = 4` Grover targets in both Python (`16/16`, amplitude `4`) and Lean (`64/64`, amplitude `8`, `lean_state_eq_2_times_python_all_4_targets = true`, `s_rec_period6 = [1, 2, 1, -1, -2, -1, 1]`). Per `quantumBridgeScopeNote`, uniform polynomial-size `BQP` (`OWE-60` beyond finite `RationalCircuitError`), scalable fault-tolerance thresholds (`TFQ-2616`), and `NP` vs `BQP` (`TFQ-2617`) remain open.

### 4.6 Constructive Algebrization Query Evasion (`AlgebrizationQueryEvasion.lean`, `78` theorems, `25` zero-axiom)

Inspired by inspecting `PEqualNP.Library.L063` (`Helpers.QueryEvasion`, `Apache-2.0`, commit `2b6fa22c8415`) in [`brilliant-hq/pequalnp-proofs`](https://github.com/brilliant-hq/pequalnp-proofs) and reconstructing the proof independently without Mathlib or `Classical.choice`, `FromU0ToComputation.AlgebrizationQueryEvasion` (`1,382` lines, `78` public theorems, `25` zero-axiom `[]`, `[propext, Quot.sound]`) mechanizes **Aaronson and Wigderson (2009), Lemma 4.3** (*"Algebrization: A New Barrier in Complexity Theory"*) constructively:

- **Constructive field & complete row-elimination kernel basis (`DecField`, `KernelBasis`, `buildKernelBasis`, `kernelBasis_span_completeness`):** Rather than invoking noncomputable `Module.finrank` rank-nullity, structural induction over finite lists of linear constraints `rows : List (Fin k -> F)` produces an explicit `Nodup` pivot list `pivots` (`pivots.length <= rows.length`), free-column set `freeCols` satisfying `k <= (freeCols kb).length + rows.length` (`freeCols_length_add_rows_ge`), computable nullspace basis vectors orthogonal to all rows (`vec_diag`, `vec_free_zero`, `vec_orth`), and spanning completeness (`vec_complete`, `kernelBasis_span_completeness`) showing every nullspace vector equals the unique linear combination of the free-column basis vectors.
- **Syntactic multivariate polynomials with verified monomial expansion (`PolyExpr`, `expandPoly`):** `evalExpanded_expandPoly` and `expandPoly_deg_le` verify that the syntactic individual-degree bound `degOf i p` bounds the exponent of variable `i` in every expanded monomial without cancellation ambiguity.
- **Query evasion & oracle-extension flip (`aaronson_wigderson_query_evasion`, `algebrizing_oracle_flip_evading_queries`):** For any constructive field `DecField F`, dimension `n`, and finite query list `Y` in `F^n`, the computable cube subset `G := evasionCubePoints Y` (`G.Nodup`, `2^n <= G.length + Y.length`) assigns each `w ∈ G` an explicit polynomial `p` with `degOf i p <= 2` (syntactically and in every expanded monomial), `evalPoly y p = 0` on all `y ∈ Y`, and cube restriction `evalPoly (cubePt z) p = if z = w then 1 else 0`. Whenever `Y.length < 2^n`, `algebrizing_oracle_flip_evading_queries` perturbs any base low-degree extension `ext` of a Boolean oracle `A` into `ext'` (`degOf i ext' <= max (degOf i ext) 2`) matching `ext` on all `y ∈ Y` while flipping `A` at `w`.
- **Negative controls & executable `F3` witnesses:** Zero-axiom (`[]`) witnesses include `queried_cube_point_cannot_evade` (tightness when `cubePt w ∈ Y`), `degree_one_cannot_evade_off_cube_f3` (affine degree-$\le 1$ polynomials on `n = 1` over `F3` cannot evade the single off-cube query `y = 2`, showing degree `2` is minimal), and `f3_deg2_witness_checks`. Executable `n = 2` kernel checks within the permitted core footprint (`[Quot.sound, propext]`) verify `f3_n2_single_query_evasion_length` (`3` evading points for `n = 2`, `Y = [(2, 2)]`) and `f3_n2_full_cube_evasion_empty` (`0` evading points on all `4` cube queries).

**Scope boundary:** This module formalizes the core polynomial query-evasion and single-point extension-flip engine of the Algebrization barrier over arbitrary constructive fields `DecField F`; full asymptotic complexity-class separation relative to low-degree oracle extensions (`IP` / `MA` / `NP` vs. `P` algebrization classes) remains outside this finite algebraic slice.

### 4.7 Finite Cyclotomic Quantum Fourier Transform (`CyclotomicQFT.lean`, `64` theorems, `24` zero-axiom)

Inspired by inspecting `QuantumComputation/Algorithms/QFT/{States,Operators,QFT,Verification}.lean` (`Apache-2.0`, commit `489edc7039aa`) in [`google-deepmind/formal-quantum-computation`](https://github.com/google-deepmind/formal-quantum-computation)—which develops QFT over Mathlib `Real`/`Complex`, `Real.exp`, `Matrix`, and Quantum Hoare Logic—`FromU0ToComputation.CyclotomicQFT` (`1,509` lines, `64` public theorems, `24` zero-axiom `[]`, `15` `["propext"]`, `25` `["Quot.sound", "propext"]`, zero `Classical.choice`, zero `sorryAx`, zero Mathlib) independently reconstructs the exact finite algebraic core of the Quantum Fourier Transform in core Lean `4.33.0`:

- **Exact cyclotomic ring interface (`CyclotomicRing R N`):** An involutive commutative ring carrying a primitive $N$-th root of unity $\omega$ where `prim_cancel` enforces left-cancellation of $(1 - \omega^d)$ for $0 < d < N$ rather than postulating geometric-sum vanishing directly. From `geom_telescope`, `geom_sum_omega_zero` derives $\sum_{k=0}^{N-1} \omega^{dk} = 0$ for every $0 < d < N$.
- **Arbitrary-$N$ scaled unitarity, Parseval, and Shor period-finding comb:** Over any `CyclotomicRing R N`, the cleared-denominator matrix $\mathrm{DFT}_N(j, k) = \omega^{jk}$ satisfies `dft_symmetric` (`0` axioms `[]`), `dft_scaled_unitary_left` ($\mathrm{DFT}_N^\dagger \mathrm{DFT}_N = N \cdot I_N$), `dft_scaled_unitary_right` ($\mathrm{DFT}_N \mathrm{DFT}_N^\dagger = N \cdot I_N$), `dft_innerProd_scaled` ($\langle \mathrm{DFT}_N u, \mathrm{DFT}_N v \rangle = N \langle u, v \rangle$), and `dft_parseval`. For any exact factorization $N = r \cdot m$ and offset $s < r$, the $r$-periodic comb state `combVec` satisfies `dft_period_comb_peak` ($m \cdot \omega^{ks}$ whenever $m \mid k$) and `dft_period_comb_cancel` ($0$ whenever $m \nmid k$).
- **Arbitrary-$n$-qubit product-state factorization (`qft_product_state_factorization`):** For every $n : \mathbb{N}$ and computational basis input $|j\rangle$, `binRecon_eq` and `qft_product_state_factorization` show $\mathrm{DFT}_{2^n} |j\rangle$ factors identically into the cleared-denominator single-qubit tensor product $\bigotimes_{t=0}^{n-1} (|0\rangle + \omega^{j 2^t} |1\rangle)$, reconstructing the algebraic core of DeepMind's `QFT/States.lean` without `Real` or `Complex`.
- **Concrete rings and gate-circuit compilations (`n = 1, 2, 3`):**
  - `n = 1` (`Int`, $N = 2$, $\omega = -1$): `qft1_eq_hadamard` identifies $\mathrm{DFT}_2$ with the cleared-denominator Hadamard matrix.
  - `n = 2` (`GI` = $\mathbb{Z}[i]$, $N = 4$, $\omega = i$): `qft2_circuit_eq_dft` verifies $\mathrm{SWAP}_2 \cdot (I \otimes H) \cdot \mathrm{CS} \cdot (H \otimes I) = \mathrm{DFT}_4$ across all `16` entries, yielding `qft2_circuit_scaled_unitary`.
  - `n = 3` (`Z8` = $\mathbb{Z}[\zeta_8]$, $N = 8$, $\omega = \zeta_8$, with exact $\sqrt{2} = \zeta_8 - \zeta_8^3$ checked by zero-axiom `sqrt2Z8_sq` `[]`): using diagonal and permutation collapse lemmas (`matMul_diag_left`, `matMul_perm_left`), `qft3_circuit_eq_dft` verifies $\mathrm{SWAP}_{0,2} \cdot H_0 \cdot \mathrm{CS}_{0,1} \cdot H_1 \cdot \mathrm{CT}_{0,2} \cdot \mathrm{CS}_{1,2} \cdot H_2 = \mathrm{DFT}_8$ across all `64` entries in $\mathbb{Z}[\zeta_8]$, yielding `qft3_circuit_scaled_unitary` ($Q_8^\dagger Q_8 = 8 I$).
- **Negative controls & concrete comb spectrum:** Zero-axiom (`[]`) `non_primitive_root_breaks_unitarity` checks that setting $\omega = 1$ breaks off-diagonal orthogonality ($1\cdot 1 + 1\cdot 1 \neq 0$); `[Quot.sound, propext]` negative controls `qft3_without_swap_ne_dft` (omitting $\mathrm{SWAP}_{0,2}$) and `qft3_without_ct_ne_dft` (omitting the eighth-turn controlled-`T` gate $\mathrm{CT}_{0,2}$, linking 3-qubit QFT directly to `CheapPhases.EighthTurnBoundary` / `DER-9824`) refute `DFT_8` at entry `(1, 1)`; and `qft3_period2_comb_offset1_spectrum` evaluates `combVec` ($N = 8, r = 2, s = 1$) at all `8` frequencies (`4` at $k = 0$, `-4` at $k = 4$, `0` elsewhere).

**Scope boundary:** This module formalizes exact algebraic QFT unitarity, Parseval scaling, period-comb interference, arbitrary-$n$ product-state factorization, and explicit gate compilations for $n = 1, 2, 3$ on declared finite cyclotomic terms. General-$n$ recursive gate-circuit compilation, continued-fraction order-finding post-processing for Shor factoring, continuous complex-Hilbert-space phase estimation, and uniform polynomial-size `BQP` closure (`OWE-60` beyond finite `RationalCircuitError`) remain open.

### 4.8 Finite Boundary Projection Across Multiway Histories and Quantum Amplitudes (`BoundaryProjectionBridge.lean`, `11` theorems, `3` zero-axiom)

Across both this monograph and `witnessed_difference_erasure/` (`DER-44992`, `Computation.BoundaryProjectionBridge`), witness erasure, tableau acceptance, local patch marginalization, Mazurkiewicz causal quotients, Landauer bit erasure, matchgate sign sums, and quantum circuit interference share a common algebraic form—**finite pushforward** along a boundary projection $q : E \to B$ valued in a **commutative additive monoid** `CommAddMonoid M` $(M, +, 0)$:
$$(q_* w)(b) := \sum_{e \in \mathrm{carrier},\; q(e) = b} w(e),$$
while retained ordered witness lists use a separate order-preserving filter `pathListPushforward carrier q` (`List.filter (fun e => decide (q e = b)) carrier`) whose concatenation is non-commutative.

`FromU0ToComputation.BoundaryProjectionBridge` (`413` lines, `11` public theorems, `3` zero-axiom `[]`, `[propext, Quot.sound]`, zero `Classical.choice`, importing `MultiwayCausalInvariance` and `QuantumCircuitBridge` directly) instantiates `pushforward M carrier q w` across four `CommAddMonoid` targets (`boolOrMonoid`, `natAddMonoid`, `intAddMonoid`, `giAddMonoid`) alongside the separate order-preserving `pathListPushforward`:

1. **`CommAddMonoid` functoriality, semiring shadow, and non-commutative grouped-composition separation (`pushforward_comp`, `pushforward_hom`, `support_pushforward_commutes`, `pathListPushforward_length_eq_nat`, `ordered_list_pushforward_noncomm_counterexample`):** Over any `CommAddMonoid M`, pushforward composes along $E \xrightarrow{q} B \xrightarrow{f} C$ (`(f ∘ q)_* w = f_* (q_* w)`, using `add_comm` to reorder regrouped fibre sums) and commutes with every monoid homomorphism $\varphi : M_1 \to M_2$ (`pushforward_hom`, by list induction along each fixed fibre without needing `add_comm`), so `sigmaNat : Nat → Bool` (`0 ↦ false`, `n + 1 ↦ true`) maps nonnegative multiplicity pushforwards onto Boolean support pushforwards—the algebraic reason behind `shadowDeriv` (`countDeriv_shadow_eval` in `DER-44988`). Along a fixed ordered fibre, monoid homomorphisms such as `List.length` still commute with list concatenation (`pathListPushforward_length_eq_nat`), whereas `List` concatenation fails unrestricted grouped composition through an intermediate projection: zero-axiom `ordered_list_pushforward_noncomm_counterexample` (`[]`) checks on `carrier = [0, 1, 2]`, `q = (0, 1, 0)`, and $f(0) = f(1) = ()$ that direct `pathListPushforward` gives `[0, 1, 2]` while fibre-grouped concatenation over intermediate keys `[0, 1]` gives `[0, 2, 1] ≠ [0, 1, 2]` (both of length `3`).
2. **Signed and Gaussian-integer cancellation (`signed_and_gi_cancellation_break_support`):** Over `Int` and `GI = ℤ[i]`, nonzero fibre weights `(+1) + (-1) = 0`, `(1, 0) + (-1, 0) = (0, 0)`, and `(0, 1) + (0, -1) = (0, 0)` vanish on a 2-point fibre whose Boolean support pushforward is `true`.
3. **Mazurkiewicz `HistoryEqv` quotient vs. ordered `MPath` schedule counts (`historySetoid`, `HistoryClass`, `swap2_schedule_vs_history_class_counts`, cf. Wolfram 2026):** Quotiening `MPath swap2Sys swap2Start swap2End` (`[false, true, false, true] -> [true, false, true, false]`) by `HistoryEqv` produces `HistoryClass`, onto which path length (`historyClassLength`) and per-label counts (`historyClassLabelCount`) descend fibre-constantly. The two interleavings `swap2Path02` (`[0, 2]`) and `swap2Path20` (`[2, 0]`) are distinct `MPath` schedules (`pushforward = 2`) yet equal in `HistoryClass` (`pushforward = 1`)—comparing ruliological/multiway observer projections (**Wolfram 2026**) with typed finite pushforwards where schedule count weights each causal class by its foliation fibre size (`6` schedules vs `1` causal DAG on `disjoint_three_12012012` in `multiway_causal_check.py`).
4. **Fibre-constant descent vs. fibre aggregation (`DescendsAlong`, `fibre_descent_vs_fibre_aggregation`):** A function `w : E → S` descends through `q` (`∃ wBar, w = wBar ∘ q`, as required in `AuthorizationBoundary` `DER-189` and `FanoRetractionAndMatchgates` §7.2) only if `w` is constant on every `q`-fibre, whereas `pushforward M carrier q w` aggregates arbitrary fibre-varying weights (`w = [1, 2]` on `Bool → Unit` has `¬ DescendsAlong q w` and `pushforward = 3`).

| Stage / Module | Total Space $E$ | Boundary $B$ & Projection $q : E \to B$ | Operation / `CommAddMonoid` Target $M$ | Recorded Boundary Quantity |
|---|---|---|---|---|
| 1. Witness erasure (`DER-44977`, `DER-44985`) | Marked pairs / colourings $(x, y)$ | First end $x$ (`fst`) | Ordered filter `pathListPushforward` vs. `Bool` (`∨`) | Retained ordered witnesses vs. `NP` existence `∃ y, R(x, y)` |
| 2. Tableau & sparse `#P` (`DER-16200`, `DER-44991`) | Accepting runs / pinned `SparseWire` lifts | Input word $x$ | `Bool` (`∨`) vs. `Nat` (`+`) | Decision vs. exact `#P` count `#F` (`2 · #F` unpinned) |
| 3. Local replacement (`DER-44984`, `DER-44988`) | Eliminated interior port assignments | Live boundary ports `P` | `Bool` (`SupportDeriv`) vs. `Nat` (`ContractionDeriv`) | Support (`true`) vs. exact marginal (`(1, 2, 2, 1)`, shadow `sigmaNat` / `shadowDeriv`) |
| 4. Finite paths (`OmegaPaths`) | Trajectories `FinitePath R u v` | Endpoints `(u, v)` | Non-commutative `Type` / `pathListPushforward` vs. `Prop` / `Bool` | `historyCategory` vs. `Nonempty` endpoint truncation |
| 5. Multiway causal quotient (`MultiwayCausalInvariance`, Wolfram 2026) | Ordered schedules `MPath M s t` | `HistoryClass` ($E/{\sim}$) vs. endpoints | `Nat` schedule count vs. `Nat` class count | `2` schedules vs. `1` causal class on `swap2Sys` (`6` vs. `1` on `12012012`) |
| 6. Finite Landauer erasure (`CombinatorAndReversibleBasis`) | Full state `Fin (2^n)` | Retained $(n-k)$-bit state (`dropBits`) | `Nat` (`+` of unit weights) | Uniform Landauer fibre size $(q_* 1)(b) = 2^k \le s$ |
| 7. Matchgates & involution (`DER-12901`, `DER-44980`, `DER-44983`) | Internal matchgate / pole-flip states | External boundary pins | `Int` (`+`) | Pole-flip signed sum `0` and fermionic `4 -> 1` crossing cancellation |
| 8. Quantum circuits (`BookedPhase`, `QuantumCircuitBridge`, `CyclotomicQFT`) | Basis histories / comb terms | Output basis state $\|b\rangle$ | `GI = ℤ[i]` / `Z8 = ℤ[ζ_8]` (`+`) | Constructive peak vs. destructive zero (`Deutsch–Jozsa`, `Grover`, `QFT`) |

#### U0C-40: Finite Boundary Pushforward (`BoundaryProjectionBridge`)

**Statement** Over any `CommAddMonoid M`, `pushforward M carrier q w` satisfies `pushforward_comp`, `pushforward_hom`, and `support_pushforward_commutes`, while `signed_and_gi_cancellation_break_support`, `pathListPushforward_length_eq_nat`, `ordered_list_pushforward_noncomm_counterexample`, `swap2_schedule_vs_history_class_counts`, and `fibre_descent_vs_fibre_aggregation` separate signed/phased cancellation, ordered list filtering, causal quotients, and fibrewise descent.

**Holds On (Terms)** `S0_lean_core_host` (`[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`) over finite list carriers with decidable boundary equality and commutative additive monoids `CommAddMonoid` (`Bool`, `Nat`, `Int`, `GI`).

**Discharges / Extends** Unifies the commutative-monoid finite projection interface across `MultiwayCausalInvariance`, `CombinatorAndReversibleBasis`, `QuantumCircuitBridge`, `CyclotomicQFT`, and root `Computation.BoundaryProjectionBridge` (`DER-44992`), while keeping non-commutative ordered list retention (`pathListPushforward`) explicitly separate.

**Counterexamples / Excluded Scope** *Countermodel:* `ordered_list_pushforward_noncomm_counterexample` (`0` axioms `[]`: on `carrier = [0, 1, 2]` with `q = (0, 1, 0)`, direct `pathListPushforward` gives `[0, 1, 2]` while fibre-grouped concatenation gives `[0, 2, 1] ≠ [0, 1, 2]`), `swap2_schedule_vs_history_class_counts` (`swap2Path02 ≠ swap2Path20`, schedule pushforward `2` vs `HistoryClass` pushforward `1`), `signed_and_gi_cancellation_break_support` (`(+1) + (-1) = 0` and `(1,0) + (-1,0) = (0,0)` on nonempty support), and `fibre_descent_vs_fibre_aggregation` (`w = [1, 2]` on `Bool → Unit` has `¬ DescendsAlong q w` while `pushforward = 3`). *Obstructs:* Unrestricted grouped composition (`pushforward_comp`) over non-commutative ordered `List` concatenation without an order-compatibility condition (whereas monoid homomorphisms along a fixed ordered fibre require no commutativity), equating ordered multiway schedule counts with causal-class counts, extending `sigmaNat` support commutation to signed or phased rings, or conflating fibrewise descent (`w = wBar ∘ q`) with fibrewise summation (`q_* w`).

**Lean / Rust / Receipt Pointers** [`FromU0ToComputation/BoundaryProjectionBridge.lean`](../lean4/FromU0ToComputation/BoundaryProjectionBridge.lean), [`fm/lean/Math/Computation/BoundaryProjectionBridge.lean`](../../../../../fm/lean/Math/Computation/BoundaryProjectionBridge.lean), [`multiway_causal_check.py`](../code/multiway_causal_check.py), [`multiway_receipt.json`](../docs/evidence/multiway_receipt.json).

---

### 4.9 Signed tensor reframing

#### U0C-41: Recovering a crossing from two signed boundary tables

**Statement** For three-bit strings $x,y,u,v$, let $X$ indicate $x=v$ and $y=u$. Two integer tables $R$ and $C$ satisfy $2X=R+C$ pointwise. Thus every integer weighting of the boundary gives the same scaled total after the two pieces are evaluated and added.

**Holds On (Terms)** The parties agree on the four ordered slots, the row and column partitions, the sign convention, the factor two, and the integer readout. Ranks below use rational scalars. Operation and memory comparisons also specify the weighted graph and the permitted trees.

**Discharges / Extends** Extends the finite boundary pushforward in §4.8 and the signed-sum readout in `DER-193`. The two pieces may use different contraction orders. `OWE-51` remains open.

**Counterexamples / Excluded Scope** countermodel: At $(000,000,001,001)$ the tables give $X=0$, $R=-1$, and $C=1$. obstructs: Keeping the magnitudes of the projected contributions would reconstruct two where the required scaled answer is zero.

**Lean / Rust / Receipt Pointers** `two_crossing3_eq_add` checks the local identity. `crossingDPR_sound` extends it to arbitrary integer boundary weights. The Rust kernel and the independent Python replay expose the individual entries, ranks, and charged trees. [Lean crossing](../../../../../fm/lean/Math/Computation/SignedTensorCrossing.lean) · [Monograph bridge](../lean4/FromU0ToComputation/SignedTensorReframing.lean) · [Rust kernel](../../../../../code/rust/spine/signed_tensor_crossing.rs) · [Finite receipt](../docs/evidence/signed_tensor_reframing_receipt.json)

**Discovery, projection and reconstruction.** To discover the split, write the crossing as a sum of octonion sign products. Each piece vanishes unless the four three-bit strings have XOR zero. In the row piece the two signs use $(x,y)$ and $(v,u)$. In the column piece they use $(x,u)$ and $(v,y)$. Project each piece onto its own boundary, carrying its sign. Add the two results before recovering the unscaled answer. Taking absolute values first fails on 448 of the 4,096 entries. In characteristic two the scale itself vanishes.

| Rational matrix rank | Crossing $X$ | Row piece $R$ | Column piece $C$ |
|---|---:|---:|---:|
| Row partition | 64 | 8 | 64 |
| Column partition | 64 | 64 | 8 |
| Diagonal partition | 1 | 29 | 29 |

For the task of decomposing $2X$, the comparison class of entrywise nonnegative rational summands pays at least 64 in the cost measure “row rank of the first summand plus column rank of the second.” The signed pair pays $8+8=16$. Each piece factors through an eight-valued index on its preferred cut. More generally, a table that factors through $c$ bits has an integer two-hub wire restriction of size $2^c$, and conversely. For $\lambda$ bits, group the $t=\lceil\lambda/3\rceil$ blocks by the number of column choices. This gives $t+1$ signed pieces with total scale $2^t$. For $k$ crossings the product expansion has $(t+1)^k$ grouped terms before further simplification. The branch count, coefficient sizes, and arithmetic to recombine branches all matter.

**Charging an execution.** A semantic certificate checks the scalar produced by specified branches. A resource certificate checks the trees on an explicitly supplied graph. Applying a cost to a computation also requires identifying the graph that implements those branches. For the task of contracting `FramedCrossing8(64,2,4)`, the comparison class consists of valid binary trees on the eight unsplit vertices. The cost measures are charged arithmetic operations and peak table entries. Subset certificates give respective minima of 2,751,496,192 and 4,194,304. The displayed two-branch execution uses 2,290,091,010 operations including reconstruction, and peaks at 2,097,152 entries. On the one-cell ladder, the corresponding figures reverse, with 272 operations and 16 entries unsplit, against 10,306 and 256 for the specified split. These are counts in the finite cost model. [Rust checks](../../../../../code/rust/checks/checks_g07/tests/test_signed_tensor_crossing.rs) · [Replay](../code/signed_tensor_reframing_replay.py)

**Which external ideas enter.** Claude (Anthropic) uses a complete wire network to count weighted $(K,\lambda)$-cliques and credits the three-bit sign identity to Degen and Graves. The octonion construction bounds the combined row/column bit budget by $11t \le 4(11/12)\lambda+8$. The paper separately uses a partition construction with $\rho=1/\sqrt{2}$ in the counted-clique recursion. Only the octonion construction above has the local Lean and executable evidence listed here. Austrin, Kaski and Kubjas (AKK22) explain why a balanced cut can force a large intermediate table in a single-tree contraction. For their clique-counting task the comparison class is a tensor-network realization evaluated by a contraction tree, and the cost measure is contraction time. A sum of separately contracted signed networks uses a different comparison class. [Anthropic counting manuscript, §4 and appendices](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/paper.pdf) · [Austrin, Kaski and Kubjas](https://theoryofcomputing.org/articles/v018a016/)

The companion VP–VNP manuscript distinguishes flat and contracting cases for its spectral prices and uses CAT(0) geometry. The local constructive witness is a party pseudometric with rational values where distinct parties 0 and 1 have distance zero. Identifying parties from distance requires a separation term. A nonconstructive spectral point obtained using an ultrafilter or Zorn's lemma supplies no executable cost oracle here. The non-effective threshold $m_0$ in an eventual circuit bound supplies no concrete circuit-size cutoff. In characteristic two the permanent equals the determinant; the external all-fields claim then concerns the Hamiltonian cycle polynomial. Boolean evaluation loses formal polynomial data because $(x_0^2-x_0)x_1x_2$ vanishes on every Boolean input although its multilinear monomial has coefficient $-1$. The rational distances and scalar readouts supply no Lorentzian dynamics or matter–geometry backreaction. [Anthropic algebraic-circuit manuscript, §§1–2](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf) · [Chalmers computation/readout terms](../../../../../experiments/chalmers/docs/witnessed_second_end_computation_shadow.md)

**Counting and the quantum readout.** For a well-formed Boolean polynomial $p$ on $n$ variables, the unnormalized zero-to-zero entry of the Hadamard–phase–Hadamard product is $\sum_x(-1)^{p(x)}=2\#\{x:p(x)=0\}-2^n$. For $x_0x_1x_2$ the seven zeros and one one give $6$. Adding $x_0x_1+x_2$ leaves three zeros and gives $-2$. This is a scaled matrix entry; a normalized transition amplitude divides it by $2^n$.

For the conditional solver bridge, deduplicate repeated variables **within** monomials, compact the occurring variables, and restore the $2^{n-n_{\rm occ}}$ multiplicity. Handle an empty polynomial directly and enumerate instances with fewer than four compiled variables. With a supplied width-four model counter and degree at most three after deduplication, the nontrivial branch uses at most $n+2m$ variables and $8m-1$ clauses for $m$ monomials. The parsimonious width-three compiler uses a fresh bit equal to the disjunction of the first two literals in each four-literal clause. Its nontrivial branch uses at most $n+10m-1$ variables and $32m-4$ clauses and passes the encoded bit length to the solver. In each nontrivial branch Lean bounds the charge by the supplied solver bound plus two. Rust exercises a bounded integer implementation. A time claim on a Turing machine additionally needs the costs of constructing, encoding, and reading that instance.

For fixed width and a linear clause budget, the external clause-count rate would give $2^{O(n/\sqrt{\log n})}$ if its solver and machine terms were supplied. The external variable-count rate has an additional $\log\log n$ factor in the exponent. The authors put the crossover of their bound beyond $10^{10000}$ variables at five clauses per variable and beyond $10^{10^8}$ for the general variable bound. These thresholds concern their estimates. Our finite calculation supplies neither a practical SAT speedup nor an answer to P versus NP. [Conditional Lean interfaces](../../../../../fm/lean/Math/Computation/SignedTensorCrossing.lean) · [Anthropic manuscript, Theorem 1 and p. 2](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/paper.pdf)

## 5. Live DAG and Receipt Census (`../docs/evidence/dag_computation_census.json`)

| Metric / Corpus Slice | Verified Count | Axiom / Verification Footprint | Source |
|---|---:|---|---|
| Total `dag/derivation_dag.json` nodes | `4,802` | `2,096 DERIVED`, `2,696 OWED`, `10 IMAGINED`; `11,231` edges (`1,443` `derives`, `1,971` `extends_to`, `2,835` `motivates_bridge`, `4,982` `supplies_terms`); `120` `terms_catalog` | `../docs/evidence/dag_computation_census.json` |
| Repo-wide Lean receipt inventory | `968` modules / `23,623` theorems | Across `dag/derivations/` | `../docs/evidence/dag_computation_census.json` |
| Layer `9_COMPUTATION_AND_COMPLEXITY` | `68` nodes | `67 DERIVED`, `1 OWED` (`OWE-9000` `DISCHARGED_PROOF_OBLIGATION`); `46` Lean+Rust, `17` Lean, `2` Lean+Rust artifacts (`DER-188`, `DER-191`), `1` conditional (`DER-16111`), `1` Rust (`DER-363`), `1` discharged (`OWE-9000`) | `../docs/evidence/dag_computation_census.json` |
| `computation_29` (includes `DER-44977`–`44992`) | `34` receipts / `1,548` theorems | `349` zero-axiom; `[propext, Quot.sound]`, zero disallowed axioms (`DER-44977`–`44992` contribute `16` modules / `744` receipt-checked theorems [`470` public] / `151` zero-axiom [`78` public]) | `dag/derivations/29_computation/` |
| `spine_08_core` (computation subset / total) | `25` comp (`40` total) / `254` comp (`428` total) | `41` zero-axiom across `40` modules; `[propext, Quot.sound]`, zero disallowed axioms | `dag/derivations/08_spine/` |
| `other_computation_receipts` | `4` receipts / `175` theorems | `ReachCertificate` (`27`), `SourceCoding` (`62`), `SeparatedWordsStateBound` (`38`), `SortingNetworkObstructions` (`48`); `24` zero-axiom | `08_spine`, `09_information`, `integration` |
| `booked_phase` (`DER-9800`–`9818`, `9819` absent) | `19` receipts / `405` theorems | `10` zero-axiom; `[propext, Quot.sound]` | `10_finite_qm_core/booked_phase_registered/` |
| `cheap_phases` (`DER-9820`–`9824`) | `5` receipts / `79` theorems | `29` zero-axiom; `[propext, Quot.sound]` | `10_finite_qm_core/cheap_phases/` |
| **Registered core computation + quantum subtotal** | **`87` modules / `2,461` theorems** | **`63` computation (`1,977` theorems) + `24` quantum phases (`484` theorems); all `[propext, Quot.sound]`** | `combined_computation_quantum_totals` |
| `spine_08_external_host` (quarantined) | `3` modules / `26` theorems | `ActivationReal` (`8`), `FixedInterpreter` (`12`), `KleeneEvaluation` (`6`); `22` `Classical.choice`, `2` zero-axiom; Mathlib `db584cd6`, TFQM `fdf9bbd6` | `external_host_verification.json` |
| `fm/lean/Math/Computation/*.lean` without DAG receipt | `6` files (out of `69`) | `FiniteRelabelingCongruence`, `FiniteRelabelingWords`, `PresentationTransportBoundary`, `R7DisjointInterchange`, `R7NativeBoundary`, `SignedTensorCrossing` | `lean_source_directories.lean4_Computation` |
| **M2+v0.9 `FromU0ToComputation.*` (new package)** | **`8` modules / `387` theorems** | **`92` zero-axiom `[]`; `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`, negative controls `NC1`/`NC2` pass** | `../docs/evidence/lean_axiom_audit.json` |

---

## 6. Eight-Domain Completeness Audit

To answer whether Omega Codex captures what computer science and physics call computation, Table 1 audits eight standard domains, separating registered `main` derivations (`DERIVED`), newly mechanized M2+M3 modules, conditional or partial pieces (`PARTIAL`), external imports (`IMPORTED`), open targets (`OPEN`), unmechanized gaps (`MISSING`), and unverified external announcements (`REPORTED / UNCHECKED`).

| # | Computation Domain | `DERIVED` on `main` / `29_computation` (Registered Corpus) | `DERIVED` in M2+M3 (`FromU0ToComputation` + Python) | `PARTIAL` / `IMPORTED` / `OPEN` / `MISSING` / `REPORTED / UNCHECKED` |
|---|---|---|---|---|
| 1 | **Foundations** (`U0` -> $\mathbb{N}$ -> Rewriting -> `TM0` -> Kleene -> Authorization) | `DER-01` (`PrimitiveDifference`); `OmegaOne`; `DER-14200` (`UCode`); `DER-14201` (`WCodeSuccession`); `DER-182`, `186`–`190`, `702`–`703`, `14901` (`ReachCheckerAsReach`); `DER-16226`–`16228` (`KleeneDeciders`, `KleeneArithmetic`, `CanonicalStartWord`); `DER-44992` (`BoundaryProjectionBridge`). | `CombinatorAndReversibleBasis.lean` (`SKI`: `skk_identity`, `sk_composition_B`, `mockingbird_replicates`, `omega_self_replicates`, `omega_not_terminating`, `k_erases_distinct_arguments`, `51` theorems); `BoundaryProjectionBridge.lean` (`CommAddMonoid` `pushforward_comp`, `pushforward_hom`, `ordered_list_pushforward_noncomm_counterexample`, `fibre_descent_vs_fibre_aggregation`, `11` theorems); `toffoli_and_ski_check.py`. | **IMPORTED:** `ExternalHosts` (`ActivationReal`, `FixedInterpreter`, `KleeneEvaluation`, `26` theorems, `22` `Classical.choice` via Mathlib `Nat.Partrec.Code` + TFQM `M0`); `OWE-56` unbounded fresh-mark supply (`SUPPLIED_HOST_TERMS`). **OPEN:** `OWE-4264` packet custody (`32/32` Rust + Lean `4.35.0` replay pass; DAG node open). |
| 2 | **Automata & Circuits** (DFA, Boolean circuits, Fano/matchgates, sorting) | `DER-183` (`BooleFromDifference`); `DER-185` (`CircuitCounting`); `DER-210` (`SeparatedWordsStateBound`); `DER-211` (`SortingNetworkObstructions`); `DER-44983` (`FanoRetractionAndMatchgates`: planar `k`-fan chords & both crossing normalizations); `DER-44986` (`LinearMachineCompiler`); `DER-44991` (`SparseCountingCompiler`); `DER-16200` (`LocalTableau`); `DER-16210` (`SATGraphGadgets`). | `CombinatorAndReversibleBasis.lean` (`toffoli_simulates_nand`, `fredkin_simulates_not_and`, `nand_no_two_bit_bijection`); `QuantumCircuitBridge.lean` (`GI` gate unitaries, `matToffoli_agrees_with_boolean_toffoli`). | **MISSING / PARTIAL:** Pushdown automata (`PDA`), context-free grammars (`CFG`), general planar FKT Pfaffian matchgate evaluation beyond 4-terminal fans, and general Rice's theorem beyond `DiagonalHalting` remain `MISSING` / `OPEN` outside finite `Reach` / `DFA`. |
| 3 | **Complexity Theory** (`P`, `NP`, `#P`, reductions, two-sided BGS, algebrization, expanders, $\Phi_1$) | `DER-191` (`PolyTimeClasses`); `DER-16233` (`StandardTapeClasses`, `OWE-54` & `OWE-62` discharged); `DER-192` (`TagColouring`); `DER-193` (`SignedSumCount`); `DER-12900`–`12902`, `12910` (rational weak duality, zero-gap certificate soundness, `rp2_torsion_q_vs_z_gap`); `DER-16208` (`ModularDigons`); `DER-44977`–`44992` (`470` public / `744` receipt theorems: witness erasure, two-sided `OracleTapeBGS` [`bgsOracle` + `bgsCollapseOracle`], live-port `ContractionDeriv` + Boolean Shadow Theorem, `ExplicitExpanderFamily` + `2^{c(G)}` shortcut & indexed-array `solvePartialErasureArr` solver, sparse `O(\|V\| + Σ\|c\|)` `#P` compiler). | `IrreducibilityAndHierarchy.lean` (`time_hierarchy_separation`, `concrete_poly_hierarchy`, `concrete_linear_vs_quadratic`, `same_clock_no_separation`); `AlgebrizationQueryEvasion.lean` (`78` theorems, `25` zero-axiom: constructive Aaronson–Wigderson Lemma 4.3 `aaronson_wigderson_query_evasion`, `kernelBasis_span_completeness`, `algebrizing_oracle_flip_evading_queries`, `degree_one_cannot_evade_off_cube_f3`); `ca_shortcut_and_hierarchy.py`. | **IMPORTED:** General Cook–Levin beyond clocked `LocalTableau` (`OWE-52`), Karp NP-completeness (`OWE-53`), strong LP duality/attainment, Khachiyan LP tractability, and graph integrality (`OWE-58`), classical Exponential Time Hypothesis (`Cond 3.2`/`5.2`). **OPEN:** `OWE-51` (`P` vs `NP`), `Conjecture 7.1` (quantitative shortcut transport across presentation changes), $\Phi_1$ over $\mathbb{Z}/p$ ($p > 2$) and integer optimization on arbitrary 2-complexes (`OWE-58` / `Conj 4.5` residual), full asymptotic algebrization & natural-proofs class barriers, non-read-once scalar `SupportDeriv` / `CountDeriv` UNSAT expander refutation bounds. **MISSING:** `L`, `NL`, `PSPACE`, `PH` full hierarchy. **REPORTED / UNCHECKED:** Oct–Nov 2026 ETH claims (§7.3). |
| 4 | **Irreducibility, CA & Ruliad / Multiway** | `DER-89` (`LocalToGlobalConfluence`); `DER-44992` (`BoundaryProjectionBridge`: schedule vs causal-class multiplicity); `R7DisjointInterchange` & `R7NativeBoundary` (unregistered in census). | `MultiwayCausalInvariance.lean` (`28` theorems: `strip_lemma_history`, `causal_invariance_isConfluent`, `causal_invariance_normal_form_and_foliation`, `causal_invariance_path_length_le_normal_form`, `swap2NatSys`, `collideSys` & `seqSys` countermodels); `BoundaryProjectionBridge.lean` (`swap2_schedule_vs_history_class_counts`, Wolfram 2026 comparison); `IrreducibilityAndHierarchy.lean` (`37` theorems: `rule90Fast_eq`, `rule90FastReads_eq_two_pow_popcount`, `rule90_isAdditive`, `rule110_not_additive`, `rule30_not_additive`, `rule110_breaks_dyadic_shortcut`); `multiway_causal_check.py`, `ca_shortcut_and_hierarchy.py`. | **PARTIAL / OPEN:** Finite-horizon CA shortcutting, exact `2^(popcount t)` read count, non-additivity witnesses, finite labeled-path equivalence / confluence, and schedule-vs-quotient multiplicity accounting are `DERIVED` in Lean (with token-provenance causal-DAG checks in Python); formal path-to-causal-DAG correspondence and residual-redex transport for length-changing rules, `Conjecture 7.1` (presentation invariance of $o(t)$ shortcuts), general undecidability of Rule 110 simulation, infinite Ruliad branchial geometry, and emergent spacetime (`IMG-02`) remain `OPEN`. |
| 5 | **Algorithmic Information Theory (AIT) & Classical Info** | `DER-501`, `DER-502` (`SourceCoding`, `62` theorems: finite Kraft + integer single-shot Shannon); `DER-184` (`BinaryCoding`). | `AlgorithmicComplexity.lean` (`41` theorems: `PrefixMachine`, `univMachine`, `pairMachine`, `invariance_theorem`, `incompressibility_counting`, `exists_incompressible_string`, `prefixMachine_kraft`, `decide` fixtures); `prefix_complexity_census.py`. | **PARTIAL / OPEN:** `univMachine` indexes `fam : Nat -> PrefixMachine` rather than full `Partrec` prefix TMs; Chaitin's $\Omega$ as a real number, real-valued Shannon entropy (`OWE-59` host), non-prefix Kraft–McMillan, and noisy-channel coding remain `OPEN`. |
| 6 | **Quantum Computation** | `BookedPhase` (`DER-9800`–`9818`, `405` theorems); `CheapPhases` (`DER-9820`–`9824`, `79` theorems); `DER-16211` (`RationalCircuitError`, `OWE-60` finite slice); `DiscreteGroverSearch` (`N = 4` TFQM). | `QuantumCircuitBridge.lean` (`77` theorems: `ScaledUnitary`, `X`/`Z`/`S`/`H2`/`CNOT`/`CZ`/`CCZ`/`Toffoli`, `matToffoli_agrees_with_boolean_toffoli`, 8-promise 2-bit Deutsch–Jozsa `16/16` + `dj_python_ancilla_correspondence` `32/32`, `N = 4` Grover `64/64` + `grover_lean_eq_two_mul_python` `16/16`, cleared-integer `(2*zeta_8)^2 = 4i`); `CyclotomicQFT.lean` (`64` theorems, `24` zero-axiom: arbitrary-$N$ `CyclotomicRing` scaled unitarity & Parseval, arbitrary-$N$ Shor period-comb peak/cancel, arbitrary-$n$ product-state factorization, exact $n = 1, 2, 3$ gate circuits over `Int`/`Z[i]`/`Z[zeta_8]` with `CT`/`SWAP` negative controls); `BoundaryProjectionBridge.lean` (`signed_and_gi_cancellation_break_support`); `exact_qi_circuit_replay.py`. | **OPEN / PARTIAL:** Uniform polynomial-size `BQP` closure (`OWE-60` beyond finite `RationalCircuitError`), scalable fault-tolerance threshold (`TFQ-2616`), `NP` vs `BQP` (`TFQ-2617`), general-$n$ recursive QFT circuit synthesis and continued-fraction Shor factoring post-processing, and general $n$-qubit Grover beyond $N = 4$. |
| 7 | **Thermodynamic & Reversible Computation** | `DER-183` (reversible `(x, y) -> (x, y xor f x)` bijection); `DER-44977`, `44980`, `44984`, `44990` (erasure barriers & indexed-array `solvePartialErasureArr` partial-erasure regimes); `DER-194` (`FaultToleranceRecurrences`, `68` theorems); `DER-16209` (`BlochDecay`, `12` theorems). | `CombinatorAndReversibleBasis.lean` (`51` theorems: `toffoli_involutive`, `fredkin_involutive`, `fredkin_conserves_weight`, `toffoli_simulates_nand`, `nand_no_two_bit_bijection`, `landauer_k_bit_erasure_not_injective`, `reversible_fin_sink_lower_bound` $2^k \le s$, and exact `general_reversible_sink_exact_min` `min_sink = max_b |f⁻¹(b)|` seeding `IMG-09`); `toffoli_and_ski_check.py`. | **PARTIAL / OPEN:** Combinatorial $2^k \le s$ and general `max_b |f⁻¹(b)|` sink characterizations and discrete recurrences are `DERIVED`; continuous physical Landauer $k_B T \ln 2$ thermodynamics (`IMG-09` bath partition) and `QcEntropySink` complex $U(d)$ trace-distance supremum (`OWE-61` external host) remain `OPEN` / external. |
| 8 | **Interactive, Probabilistic & Distributed** (`BPP`, `IP`, `ZKP`, `PCP`, consensus) | `DER-189`, `DER-190` (`AuthorizationBoundary`, `AuthorizationMachines`: single-agent report factorization & check-vs-authorize boundary, `103` theorems). | None added in M2+M3 (out of current slice scope). | **MISSING:** `BPP`/`RP`/`ZPP`, `IP = PSPACE`, zero-knowledge proofs (`ZKP`), `PCP` theorem, and distributed consensus / FLP obstruction are `MISSING` from the computation formalization. |

---

## 7. Perplexity 2026 P=NP Search Receipt, `pequalnp.com`, and ETH Provenance (`2026-11-23` / `2026-11-24`)

### 7.1 `2026-11-23` Perplexity AI Search Receipt (`Q1`–`Q13`) and Log-Perplexity Disambiguation

The recorded `search_web` queries executed on `2026-11-23` (`2026-11-24T00:47Z`–`00:52Z`, preserved verbatim in [`../docs/perplexity_p_np_2026_11_23_receipt.md`](perplexity_p_np_2026_11_23_receipt.md) per `../docs/SHA256_MANIFEST.json`) **found no matching public announcement, preprint, or code repository from Perplexity AI claiming to solve or attack `P = NP`** (`Q1`–`Q13`, targeting `perplexity.ai/hub`, `perplexity.ai/blog`, `github.com`, `arxiv.org`, `zenodo.org`, `osf.io`, and `x.com`). Qualification: while the preserved `2026-11-23` receipt uses the phrase "exhaustive web searches," these recorded queries establish only that no matching artifact was retrieved—and a `"no summary returned"` outcome (`Q7`) is an inconclusive retrieval event, not a proof of absence.

One closely timed headline (`2026-11-22`) accounts for potential name confusion: OpenAI Chief Scientist Jakub Pachocki's essay *"Perplexity and Intelligence"*, which discusses language-model cross-entropy **log-perplexity** scaling and governance rather than Perplexity AI or `P = NP`. Nothing in that essay bears on `OWE-51`.

### 7.2 `pequalnp.com` (`brilliant-hq/pequalnp-proofs`, `2026-11-24` Live Inspection) and Wild Lean 4 Radar

Following the initial `Q14` search, direct browser inspection of [pequalnp.com](https://pequalnp.com) and direct GitHub API inspection of its companion repository [`brilliant-hq/pequalnp-proofs`](https://github.com/brilliant-hq/pequalnp-proofs) (`Apache-2.0`, Lean `4.36.0` + Mathlib `fc4f59e577`, blueprint commit `2b6fa22c8415`) are recorded in the separately manifested companion receipt [`../docs/pequalnp_and_external_lean_2026_11_24_receipt.md`](pequalnp_and_external_lean_2026_11_24_receipt.md) (bound by [`../docs/ADDENDUM_SHA256_MANIFEST.json`](../docs/ADDENDUM_SHA256_MANIFEST.json), leaving `../docs/SHA256_MANIFEST.json` unchanged) and cataloged alongside external Lean 4 and Rust repositories in [`atlas/external_lean_sources.md`](../../../../external_lean_sources.md):

- **Author-recorded live snapshot (`2026-11-24T07:15Z`, hour 19 of day 2):** `1,477` of `2,676` lemmas checked (zero `sorry`, zero `native_decide`, standard Lean 4 axioms including `Classical.choice`), `10` refuted counterexamples in `/graveyard`, and **`P vs NP` still open** (all headline open targets remain open conjectures).
- **Reusable blueprints observed in `lean/PEqualNP/`:** Beyond agent orchestration logs, the Apache-2.0 repository contains concrete Mathlib-based Lean 4 formalizations across `Library` (`120` files: Cook–Levin `L-lib-031`, 3-SAT `L-lib-032`, Ladner `L-lib-019`, Algebrization query evasion `L-lib-063`–`077`, Natural Proofs `L-lib-035`/`074`/`086`/`087`), `ProofComplexity` (`73` files: `Res(+)`, `PC`, `SoS`, bit-PHP), `Gct` (`102`), `MetaComplexity` (`120`), `CircuitLowerBounds` (`29`), and combinatorics definitions (`Defs/{AffinePlane, HeptadCover, Expanders, Peelable, Oracle, Classes}.lean`). The site's `/how` page notes explicitly that kernel verification does not check match to textbook informal definitions.
- **Methodological contrast and blueprint intake:** Direct source reading confirmed that `PEqualNP/Defs/Oracle.lean` uses `open Classical in noncomputable def OracleTM2.step` over Mathlib `Turing.FinTM2` and `Helpers/QueryEvasion.lean` (`2b6fa22c8415`) relies on `classical` + `Module.finrank`. By contrast, Omega Codex keeps its core spine (`S0_lean_core_host`) zero-Mathlib and choice-free (`[propext, Quot.sound]`)—both in two-sided `OracleTapeBGS` (`DER-44987`) and in the constructive reconstruction of Aaronson–Wigderson Lemma 4.3 (`FromU0ToComputation.AlgebrizationQueryEvasion`, §4.6). The wider external Lean 4 radar (`pequalnp-proofs`, `cslib-community/cslib-frontier`, `leanprover/cslib`, `leanprover-community/physlib`, `google-deepmind/formal-quantum-computation`, `inQWIRE/LeanQuantum`, `anthropics/formal-math`) plus Rust verification crates (`egglog`, `ordeal`, `dashu`, `rustsat`, `batsat`, `lophat`, `tensor4all-rs`, `good_lp` with `--no-default-features --features microlp` for pure-Rust) is maintained in [`atlas/external_lean_sources.md`](../../../../external_lean_sources.md).

### 7.3 Oct–Nov 2026 OpenAI / Anthropic ETH Preprints (`REPORTED / UNCHECKED`)

**Ledger claim** `U0C-29`.

As initially documented in [`../docs/p_vs_np_and_eth_from_genesis.md`](p_vs_np_and_eth_from_genesis_frozen.md) (§5.2–5.4) and updated by `Q15` in `../docs/perplexity_p_np_2026_11_23_receipt.md`:

- On `2026-10-25`/`2026-10-26`, OpenAI published a preprint claiming a deterministic subexponential `#k-SAT` bound $C(L+1)^d 2^{A n (\log\log(n+16))^2 / \sqrt{\log(n+16)}}$ ([OpenAI release](https://openai.com/index/building-scientific-understanding-with-academic-communities/#the-exponential-time-hypothesis-is-false), [porting issue #1226](https://github.com/cslib-community/cslib-frontier/issues/1226)), alongside a parallel Anthropic preprint (*"A $2^{o(n)}$ Time Algorithm for 3-SAT"*) with [Lean 4 statements in anthropics/formal-math](https://github.com/anthropics/formal-math/blob/main/eth/MainResults.lean) (`eth/Challenge.lean`, `eth/Solution.lean`, reported crossover $\ge 10^{108}$).
- Independent review panel members (Russell Impagliazzo, Ramamohan Paturi, Ryan Williams) stated explicitly that panel participation is not certification of the claim, and Lance Fortnow noted that OpenAI's Lean formalization checked a weaker bound than its prose manuscript.
- **Quarantine in Omega Codex:** Both ETH preprints remain strictly **`REPORTED / UNCHECKED`** and unbuilt locally. Neither claims `P = NP`, `OWE-51` stays `OPEN`, and `OWE-53` at `DER-16210` records that ETH is *"recorded and not used"*. As analyzed conditionally in `p_vs_np_and_eth_from_genesis.md` §5.3–5.4, a checked subexponential algorithm for bounded-density `#4-SAT` would be relevant to the paper’s conditional counting discussion of `DER-193` (degree-3 $\mathbb{F}_2$ signed sums $S(p)$ and linear-size Hadamard–CCZ amplitudes).

---

## 8. Stale-Reference Reconciliation (`sources/*.md`) and Workspace Cleanup Summary

All three prior computation essays are preserved byte-identically in `sources/` per `../docs/SHA256_MANIFEST.json` (`computation_proofs.md`: `45,585` bytes; `from_first_mark_to_quantum_computing.md`: `8,822` bytes; `p_vs_np_and_eth_from_genesis.md`: `36,251` bytes), leaving the top-level `experiments/computation/*.md` files untouched. Because those essays predate the `08_spine` obligation discharges and `DER-44977`–`DER-44992`, Table 2 reconciles their ten stale references against `origin/main` (`d023168a7ae5dd27ca54a8a3a3f08b3fe89d5640`).

| # | Folded Source Reference | Legacy / Stale Claim in `sources/*.md` | Reconciled Target on `origin/main` / `from_u0_to_computation` |
|---:|---|---|---|
| 1 | `computation_proofs.md` intro | Cites Lean `v4.35.0` + Mathlib for the core stack | Core Omega Codex is pinned to **Lean `v4.33.0`**, zero Mathlib, `[propext, Quot.sound]`; Mathlib `db584cd6` appears only in `lean4/ExternalHosts/` (`3` modules, `26` theorems); `v4.35.0` appears only in the `tfqm_auth_incompleteness` formal replay (`owe_4264_auth_incompleteness_replay_audit.md`) |
| 2 | `computation_proofs.md` §§1.0–1.4 (`GenesisComputation.lean`, `GenesisCompTM.lean`) | Points to legacy root `fm/lean/Studies/GenesisComputation.lean` (Mathlib `Fintype`) | Core reconstructions: `fm/lean/Math/Computation/{Rewriting,BooleFromDifference,BinaryCoding,CircuitCounting,WordRewriting,TuringRewriting}.lean` (`DER-182`–`187`, `245` theorems, zero Mathlib) |
| 3 | `computation_proofs.md` §§1.7–1.8 (`GenesisCompUniv.lean`) | Points to legacy `GenesisCompUniv.lean` and phrase "unconditional undecidability" | Split into core class-relative `DiagonalHalting.lean` (`DER-188`, `35` theorems) + `KleeneArithmetic`/`KleeneDeciders`/`CanonicalStartWord` (`DER-16226`–`16228`, `50` core theorems) + quarantined `ExternalHosts.{ActivationReal,FixedInterpreter,KleeneEvaluation}` (`26` theorems, `22` `Classical.choice`, discharging `OWE-55`, `OWE-57`, `OWE-63` on host terms) |
| 4 | `computation_proofs.md` §1.11, `from_first_mark...md` §§1–2 | Cites `WitnessedPackageComposition.lean`, `code/rust/checks/checks_g08/tests/test_tm0_cost_model.rs` (missing `src/`), and `OWE-54` open | Core TM cost stack reconstructed across `PolyTimeClasses` (`DER-191`) + `14` `08_spine` TM/stack modules + `StandardTapeClasses` (`DER-16233`, discharging `OWE-54` and `OWE-62`); Rust test lives at `code/rust/src/checks/checks_g08/tests/test_tm0_cost_model.rs` |
| 5 | `computation_proofs.md` §1.9 (`papers/foundations/authorization_incompleteness/...`) | Points to retired `papers/foundations/authorization_incompleteness/` path | Available at `experiments/authorization_incompleteness/`; core-reconstructed in `AuthorizationBoundary` (`DER-189`) and `AuthorizationMachines` (`DER-190`); `tfqm_auth_incompleteness` repaired (`32/32` tests pass); `OWE-4264` stays `OPEN` |
| 6 | `computation_proofs.md` §§2.1–2.7 (`Qc*.lean`) | Points to legacy Mathlib `lean4/Qc*.lean` files | Queue & concatenation recurrences reconstructed in cleared-denominator `FaultToleranceRecurrences.lean` (`DER-194`, `68` theorems); $\mathbb{Q}$-Bloch decay in `BlochDecay.lean` (`DER-16209`, `12` theorems, `OWE-61` rational slice); `QcEntropySink` trace-distance supremum stays external/TFQM |
| 7 | `from_first_mark...md` §§1–6 & `atlas/atlas_claim_ledger.md` L8166–8357 | Marks `OWE-54`–`OWE-63` as `OWED` via lagging `atlas/atlas_claim_ledger.md` | Authoritative `dag/derivation_dag.json` and `dag/derivations/08_spine/obligation_derivations/computation.md` record `OWE-52`–`63` as `DISCHARGED_PROOF_OBLIGATION` (except `OWE-56` `SUPPLIED_HOST_TERMS` and **`OWE-51` `OPEN`**); `TFQ-2616` and `TFQ-2617` stay `OPEN` in `dag/derivations/tfqm/` |
| 8 | `p_vs_np_and_eth_from_genesis.md` §2.3 | Points to non-existent `atlas/computation_complexity_pvnp/checks/complexity_checks.py` | Reconstructed across `DER-191`–`193`, `DER-12900`–`12902`, `DER-12910`, `DER-16210`, `DER-44977`–`44992`, and Rust `code/rust/src/checks/checks_g07/` |
| 9 | `p_vs_np_and_eth_from_genesis.md` §8 ("Candidate DAG nodes") | Lists Props `3.1`, `4.3`, `5.1`, `6.1` and Conjs `4.5`, `7.1` as unadded candidates; `Conj 4.5` also states that integer/rational $\Phi_1$ follows from LP "in general" | Props `3.1`/`4.3` -> `DER-192`; Prop `5.1` -> `DER-193`/`12901`; Prop `6.1` -> `DER-191`/`44981`/`44985`; Prop `2.1` -> `DER-12900`/`12902`; **Erratum for `Conj 4.5`:** `DER-12910` derives rational weak duality, zero-gap soundness, and `rp2_torsion_q_vs_z_gap` ($\min_{x \in \mathbb{Q}} |1-2x| = 0$ vs $\min_{k \in \mathbb{Z}} |1-2k| = 1$, showing rational LP relaxation does not compute the integer optimum on arbitrary 2-complexes with torsion), while `DER-16208` handles modular reductions and $\mathbb{Z}/p$ ($p > 2$) / arbitrary integer 2-complexes remain `OPEN`; **`Conj 7.1` remains `OPEN`** (shortcut transport across polynomial presentation changes requires an explicit quantitative cost bound; §4.2 `IrreducibilityAndHierarchy.lean` is related progress on clocked fuel hierarchy and CA identities, not a discharge) |
| 10 | Quantum & Computation censuses | `DER-9819` gap, `BookedPhase` count, `6` unregistered `fm/lean/Math/Computation/` files | `DER-9819` is absent (`9800`–`9824` = `24` nodes); `BookedPhase` = `405` theorems across `19` modules; `6` `fm/lean/Math/Computation/*.lean` files out of `69` (`FiniteRelabelingCongruence`, `FiniteRelabelingWords`, `PresentationTransportBoundary`, `R7DisjointInterchange`, `R7NativeBoundary`, `SignedTensorCrossing`) lack DAG verification receipts and are excluded from the `87`-module / `2,461`-theorem registered total |

### Workspace & Branch Cleanup Summary (`../docs/evidence/cleanup_ledger.md`)

The M1 ledger records worktree and branch actions relative to `origin/main` (`d023168a7ae5dd27ca54a8a3a3f08b3fe89d5640`), recorded in [`../docs/evidence/cleanup_ledger.md`](../docs/evidence/cleanup_ledger.md) and [`../docs/evidence/cleanup_ledger.json`](../docs/evidence/cleanup_ledger.json):

- **Worktrees:** `14` clean merged worktrees removed without `--force`, `3` stale/prunable entries verified absent or pruned (`tfqm-rust-ingest` metadata pruned while preserving unmerged `feat/ingest-tfqm-rust-code`), `8` active/WIP/unmerged worktrees preserved, and `1` clean feature worktree created (`from_u0_to_computation` on `feat/computation-road-from-u0-paper`), yielding `9` post-cleanup worktrees.
- **Branches & remote refs:** `171` of `200` pre-existing local branches deleted (`150` `-d` ancestors + `21` `-D`, classified by matching commit subjects in the ledger), `29` local branches preserved (`main`, active worktree branches, and `HOLD_REVIEW` unmerged branches), plus `feat/computation-road-from-u0-paper` created (`30` total). On `origin`, `7` ancestor/merged remote branches were deleted and all `7` remaining remote refs (`origin/HEAD`, `origin/main`, `2` `HOLD_REVIEW` branches, and open Dependabot PRs `#536`, `#538`, `#539`) were preserved.

---

## 9. Claim Hygiene Summary, Next Tests Needed, and References

1. **What this work supports:**
   - Complete structural traceability from `U0` (`DER-01`) through `OmegaOne`, `UCode`/`WCodeSuccession`, `TM0` rewriting, `ExternalHosts.FixedInterpreter`, authorization boundaries, `StandardTapeClasses`, synchronized `witnessed_difference_erasure` (`v0.6`, `DER-44977`–`DER-44992`), `BookedPhase`/`CheapPhases`, and `FaultToleranceRecurrences` (`87` registered core Lean 4.33.0 modules / `2,461` receipt-checked theorems in `[propext, Quot.sound]`, plus `3` quarantined `ExternalHosts` modules / `26` theorems).
   - Eight core Lean 4.33.0 modules (`FromU0ToComputation.*`: `387` public theorems, `92` zero-axiom `[]`, zero `Classical.choice`, zero `sorryAx`, audited in `../docs/evidence/lean_axiom_audit.json`) covering finite labeled-path equivalence and confluence (`28`, including `causal_invariance_path_length_le_normal_form`, `swap2NatSys`, and `seqSys`), constructive exact-fuel time hierarchy and Rule-90 dyadic / `2^(popcount t)` read-count identities vs Rule-110/30 non-additivity (`37`), choice-free prefix-free AIT (`41`), `SKI` combinators and exact general `min_sink = max_b |f⁻¹(b)|` reversible erasure bounds (`51`), exact $\mathbb{Z}[i]$ quantum circuits with mechanized Boolean-Toffoli and Lean↔Python Deutsch–Jozsa / Grover correspondence theorems (`77`), constructive Aaronson–Wigderson algebrization query evasion (`78`, `25` zero-axiom, including `kernelBasis_span_completeness`), finite cyclotomic `QFT` (`64`, `24` zero-axiom: arbitrary-$N$ scaled unitarity, Parseval, Shor period-comb interference, arbitrary-$n$ product-state factorization, and $n = 1, 2, 3$ gate compilations over `Int`/`Z[i]`/`Z[zeta_8]`), and commutative-monoid finite boundary pushforward `(q_* w)(b)` (`11`, `3` zero-axiom: `CommAddMonoid` `Bool`/`Nat`/`Int`/`GI` pushforwards separated from ordered `pathListPushforward` via `ordered_list_pushforward_noncomm_counterexample`, schedule vs `HistoryClass` counts, and fibre descent vs fibre aggregation).
   - Six deterministic zero-float Python scripts (`14/14` `unittest` cases passing, `6/6` double-run byte-identical UTF-8 JSON receipts including explicit Lean↔Python quantum representation/scale correspondence checks and `boundary_projection_bridge` checks, source manifests byte-checked), a historical M1 cleanup ledger, byte-identical preservation of the three source essays and `2026-11-23` search receipt (`SHA256_MANIFEST.json`), a separately manifested `2026-11-24` live `pequalnp.com` / `brilliant-hq/pequalnp-proofs` inspection receipt (`ADDENDUM_SHA256_MANIFEST.json`, `atlas/external_lean_sources.md`), and `REPORTED / UNCHECKED` quarantine of Oct–Nov 2026 ETH reports.
2. **What this work does not support:**
   - It does **not** resolve `OWE-51` ($\mathsf{P}$ vs. $\mathsf{NP}$ for deterministic Turing machines), does **not** discharge `Conjecture 7.1` (presentation invariance of $o(t)$ shortcuts), does **not** establish a general Lean event-occurrence / causal-DAG isomorphism bridge or residual-redex transport for length-changing rewriting, does **not** connect `CModel`'s declared fuel directly to `StandardTapeClasses` tape steps or `PrefixMachine` to effective partial-recursive evaluators, does **not** establish strong LP duality/attainment or graph integrality inside `DER-12910`, does **not** close `OWE-4264` under the DAG Lean-discharge gate, does **not** establish non-read-once scalar `SupportDeriv`/`CountDeriv` refutation lower bounds on UNSAT expanders or general planar FKT Pfaffian determinant evaluation, does **not** construct general-$n$ recursive QFT gate synthesis, continued-fraction Shor factoring, uniform polynomial-size `BQP` (`OWE-60` beyond finite `RationalCircuitError`), scalable fault-tolerance thresholds (`TFQ-2616`), or `NP` vs `BQP` (`TFQ-2617`), does **not** formalize continuous Landauer thermodynamics (`IMG-09`), infinite Ruliad geometry (`IMG-02`), pushdown automata / `CFG`, or Domain 8 classes (`BPP`, `IP = PSPACE`, `ZKP`, `PCP`, FLP consensus), and does **not** certify or refute the Oct–Nov 2026 OpenAI/Anthropic ETH preprints.
3. **Narrowest defensible claim:**
   - On explicitly declared finite and constructive terms, the survey connects separate Lean 4.33.0 results (`[propext, Quot.sound]`) from `U0` (`DER-01`) through types, deterministic `TM0` rewriting, authorization factorization, `StandardTapeClasses`, witnessed-difference erasure (`DER-44977`–`DER-44992`, including two-sided BGS relativization, live-port `ContractionDeriv` marginals + Boolean Shadow, Reingold–Vadhan–Wigderson zig-zag expanders beside `2^{c(G)}` shortcuts, indexed-array `solvePartialErasureArr` partial erasure, and sparse `O(|V| + Σ|c|)` `#P` compilation), finite labeled-path equivalence and confluence, exact-fuel time hierarchy, prefix-free AIT, `SKI`/Toffoli/Fredkin exact `max_b |f⁻¹(b)|` reversible-dilation bounds, fixed-width $\mathbb{Z}[i]$ quantum circuits (with mechanized Boolean-Toffoli and Lean↔Python scaling/ancilla correspondences) and cyclotomic $\mathbb{Z}[\zeta_8]$ finite `QFT`, constructive Aaronson–Wigderson algebrization query evasion, and commutative-monoid finite boundary pushforward `(q_* w)(b)` separated from ordered `pathListPushforward`, while explicitly segregating Mathlib `Classical.choice` (`ExternalHosts`), `IMPORTED` classical theorems (`OWE-52`, `OWE-53`, strong LP duality / Khachiyan LP / graph integrality), `MISSING` domains (Domain 8, `PDA`/`CFG`), `REPORTED / UNCHECKED` 2026 ETH preprints, and `OPEN` obligations (`OWE-51`, `Conjecture 7.1`, `OWE-4264`, `TFQ-2616`, `TFQ-2617`).
4. **Next tests needed:**
   - Formalize the remaining cross-module integration bridges: finite labeled paths ↔ event-occurrence causal DAGs (with residual-redex position transport for length-changing rules), `CModel` declared fuel ↔ `StandardTapeClasses` tape-step costs, and `PrefixMachine` ↔ effective partial computation distinguishing divergence from negative outcomes.
   - Audit and register (or retire) the `6` unregistered `fm/lean/Math/Computation/*.lean` files (`FiniteRelabelingCongruence`, `FiniteRelabelingWords`, `PresentationTransportBoundary`, `R7DisjointInterchange`, `R7NativeBoundary`, `SignedTensorCrossing`) and bring `atlas/atlas_claim_ledger.md` into sync with `dag/derivation_dag.json` on `OWE-52`–`63`.
   - Test Ben-Sasson–Wigderson-style width-to-size lower bounds for **non-read-once** scalar `SupportDeriv` (and hence nonnegative `CountDeriv` via `countDeriv_zero_refutation_iff_support_refutation`) refutations on UNSAT high-treewidth / expander assemblies (`DER-44988`–`44989`), contrasted against signed (`ℤ`) or `𝔽_2` cancellation refutations.
   - Extend `CyclotomicQFT` with general-$n$ recursive QFT gate-circuit synthesis and exact continued-fraction order-finding post-processing, formalize uniform circuit-family synthesis for `BQP` (`OWE-60` / `TFQ-2616` / `TFQ-2617`), and mechanize at least one representative Domain 8 primitive (e.g., finite Sumcheck over `DecField F` / `ZKP` soundness or a 1-step FLP consensus obstruction) plus a finite Natural Proofs core in Lean 4.33.0.
   - Establish or refute $\Phi_1$ NP-hardness over $\mathbb{Z}/p$ ($p > 2$) and integer optimization on arbitrary 2-complexes (`Conj 4.5` / `OWE-58` residual), state the quantitative transport obligation for `Conjecture 7.1`, and inspect raw Lean bytes of any externally published `P = NP` or ETH artifact only against `StandardTapeClasses` (`DER-16233`).

### References

- **Aaronson, S., & Wigderson, A. (2009).** Algebrization: A new barrier in complexity theory. *ACM Transactions on Computation Theory*, 1(1), Article 2, 1–54.
- **Baker, T., Gill, J., & Solovay, R. (1975).** Relativizations of the $\mathcal{P} =? \mathcal{NP}$ question. *SIAM Journal on Computing*, 4(4), 431–442.
- **Ben-Sasson, E., & Wigderson, A. (1999 / 2001).** Short proofs are narrow—resolution made simple. *Electronic Colloquium on Computational Complexity (ECCC)*, TR99-022; *Journal of the ACM*, 48(2), 149–169.
- **Reingold, O., Vadhan, S., & Wigderson, A. (2002).** Entropy waves, the zig-zag graph product, and new constant-degree expanders. *Annals of Mathematics*, 155(1), 157–187.
- **Wolfram, S. (2026).** Ruliological and multiway observer-projection framing of $\mathsf{P}$ versus $\mathsf{NP}$ (compared in §4.8 against typed finite boundary pushforwards `(q_* w)(b)` and Mazurkiewicz `HistoryClass` vs. ordered `MPath` schedule multiplicities).

## Companion guide

Second computation research paper workspace under `experiments/computation/`, folding the three prior computation essays verbatim into `sources/`, tracing the full Omega Codex road from `U0` (`DER-01` / `<>`) through types, rewriting, `TM0`, halting, authorization, complexity, multiway causal invariance, computational irreducibility, Algorithmic Information Theory, `SKI`/reversible gates, and finite quantum information, and auditing the entire computation corpus against eight standard domains of computation.

> **Epistemic boundary:** **`OWE-51` (`COMP-P-VERSUS-NP-OPEN`) remains `OPEN`.** Nothing in this package resolves $\mathsf{P}$ versus $\mathsf{NP}$ for deterministic Turing machines. Every derived result holds strictly on its declared finite, constructive, or external host terms, and October–November 2026 ETH reports remain strictly `REPORTED / UNCHECKED`.

## What This Experiment Asks

1. How far does Omega Codex's registered derivation corpus (`dag/derivation_dag.json` and `dag/derivations/`) carry the constructive road from primitive difference `U0` (`DER-01`) to `OmegaOne`, `UCode`/`WCodeSuccession`, `TM0` rewriting, authorization boundaries, `StandardTapeClasses`, `witnessed_difference_erasure` (`DER-44977`–`DER-44992`), `BookedPhase`/`CheapPhases`, and `FaultToleranceRecurrences`?
2. Which standard computation topics remain unmechanized, `IMPORTED`, `OPEN`, or `MISSING` across an eight-domain completeness audit (Foundations; Automata & Circuits; Complexity Theory; Irreducibility, CA & Multiway; Algorithmic Information Theory; Quantum Computation; Thermodynamic & Reversible Computation; Interactive, Probabilistic & Distributed Computation)?
3. Can the core-only Lean 4.33.0 (`[propext, Quot.sound]`, zero `Classical.choice`, zero Mathlib) boundary be extended with self-contained bridges for multiway causal invariance, clocked time hierarchy and Rule-90 shortcuts vs Rule-110/30 non-additivity, prefix-free Algorithmic Information Theory, `SKI` combinators and finite $2^k$ Landauer erasure, exact $\mathbb{Z}[i]$ / $\mathbb{Z}[\zeta_8]$ quantum circuits and cyclotomic `QFT`, constructive Aaronson–Wigderson algebrization query evasion, and finite boundary pushforward `(q_* w)(b)` over `CommAddMonoid` (`Bool`, `Nat`, `Int`, `GI = ℤ[i]`, kept distinct from order-preserving `pathListPushforward`), paired with deterministic zero-float Python verification replays?
4. Is any publicly available 2026 Perplexity AI `P = NP` artifact or Oct–Nov 2026 ETH preprint germane to `OWE-51` or Omega Codex's computation DAG nodes?
5. How do the stale file paths, toolchain citations (`v4.35.0` vs `v4.33.0`), and lagging ledger statuses in the three prior essays reconcile against `origin/main` (`d023168a7ae5dd27ca54a8a3a3f08b3fe89d5640`), and what did Milestone M1's safety-gated worktree/branch cleanup remove and preserve?

The signed crossing in §4.9 follows the two integer contributions from local tables to a scalar, then compares the cost of executing their contraction trees. [Worked example](from_u0_to_computation_paper.md#49-signed-tensor-reframing) · [Claim card](../../../../../dag/derivations/29_computation/der_signed_tensor_crossing_note.md)

## Package Layout

- [`paper.md`](from_u0_to_computation_paper.md) — Main manuscript (`v0.10`) tracing the 7-rung road from `U0` to computation, synchronized `DER-44977`–`DER-44992` review integration (§3.2), `CommAddMonoid` finite boundary pushforward `(q_* w)(b)` vs ordered `pathListPushforward` (§4.8), the 8-domain Completeness Audit, the `2026-11-23` Perplexity P=NP receipt & `2026-11-24` live `pequalnp.com` / external Lean 4 radar companion receipt, stale-reference reconciliation, and 4-part Claim Hygiene Summary + References.
- [`paper_claim_ledger.md`](from_u0_to_computation_paper_claim_ledger.md) — Claim-to-evidence ledger (`U0C-01`–`U0C-41`) binding every claim to epistemic status, DAG nodes, Lean 4.33.0 / Python witnesses, and axiom footprints.
- [`paper_change_log.md`](from_u0_to_computation_paper_change_log.md) — Reverse-chronological revision and provenance log (`v0.1`–`v0.10`).
- [`atlas/external_lean_sources.md`](../../../../external_lean_sources.md) — Living catalog of verified external Lean 4 and Rust repositories, SPDX licenses, and Track A / Track B intake mappings for `OWE-51` and the wider DAG.
- [`../docs/SHA256_MANIFEST.json`](../docs/SHA256_MANIFEST.json) & [`../docs/ADDENDUM_SHA256_MANIFEST.json`](../docs/ADDENDUM_SHA256_MANIFEST.json) — Verbatim SHA-256 provenance manifests for the three preserved essays, historical [`../docs/perplexity_p_np_2026_11_23_receipt.md`](perplexity_p_np_2026_11_23_receipt.md), and the companion [`../docs/pequalnp_and_external_lean_2026_11_24_receipt.md`](pequalnp_and_external_lean_2026_11_24_receipt.md).
- [`../lean4/FromU0ToComputation.lean`](../lean4/FromU0ToComputation.lean) — Lean 4.33.0 root library importing the eight core modules (`MultiwayCausalInvariance`, `IrreducibilityAndHierarchy`, `AlgorithmicComplexity`, `CombinatorAndReversibleBasis`, `QuantumCircuitBridge`, `AlgebrizationQueryEvasion`, `CyclotomicQFT`, `BoundaryProjectionBridge`).
- [`../code/tests/test_computation_road.py`](../code/tests/test_computation_road.py) — Zero-float exact `unittest` / AST / Claim-Hygiene / source-manifest / double-run determinism suite covering all six Python workers in `code/`.
- [`../docs/evidence/lean_axiom_audit.json`](../docs/evidence/lean_axiom_audit.json) — Programmatic `#print axioms` audit across all `387` public theorems (`92` zero-axiom `[]`, all within `[propext, Quot.sound]`).
- [`../docs/evidence/python_suite_receipt.json`](../docs/evidence/python_suite_receipt.json) — Deterministic Python suite receipt (`14/14` `unittest` cases, `6/6` double-run byte-identical, `0` AST/hygiene/terms violations).
- [`../docs/evidence/dag_computation_census.json`](../docs/evidence/dag_computation_census.json) — Live DAG and Lean receipt census (`4,802` nodes, `11,231` edges, `68` Layer 9 nodes, `87` registered core computation/quantum modules / `2,461` receipt-checked theorems).
- [`../docs/evidence/cleanup_ledger.md`](../docs/evidence/cleanup_ledger.md) — Safety-gated M1 worktree and branch cleanup ledger (`14` removed, `3` pruned/verified absent, `8` preserved, `171` local and `7` remote branches deleted).
- [`../docs/packets/owe_51_packet.json`](../docs/packets/owe_51_packet.json), [`../docs/packets/from_u0_to_computation_packet.json`](../docs/packets/from_u0_to_computation_packet.json) — 3,000-token Atlas selection packets generated via `omega_memory.py build-packet`.

## Where the Findings Landed

This package serves as a synthesis, audit, and standalone formal/executable bridge workspace (`experiments/README.md` links here; companion root slices `DER-44990`–`DER-44992` including `Computation.BoundaryProjectionBridge` are registered in `dag/derivation_dag.json` while `OWE-51` and `OWE-4264` stay `OPEN`):

| Artifact Group | Scope & Counts | Verification / Provenance |
|---|---|---|
| Registered root computation & quantum corpus (`dag/derivation_dag.json`) | `87` core modules (`2,461` receipt-checked theorems: `34` `29_computation` / `1,548` including `16` [`witnessed_difference_erasure`](../witnessed_difference_erasure/README.md) modules / `744` receipt [`470` public]; `25` `08_spine` comp / `254`; `4` other comp / `175`; `19` `BookedPhase` / `405`; `5` `CheapPhases` / `79`) + `3` `ExternalHosts` modules (`26` theorems, `22` `Classical.choice`) + `6` unregistered `fm/lean/Math/Computation/*.lean` files | [`../docs/evidence/dag_computation_census.json`](../docs/evidence/dag_computation_census.json), [`dag/derivations/29_computation/README.md`](../../../../../dag/derivations/29_computation/README.md), [`dag/derivations/08_spine/obligation_derivations/computation.md`](../../../../../dag/derivations/08_spine/obligation_derivations/computation.md) |
| M2+v0.9 Lean 4.33.0 `FromU0ToComputation.*` (`8` modules) | `387` public theorems (`92` zero-axiom `[]`, `103` `["propext"]`, `3` `["Quot.sound"]`, `189` `["Quot.sound", "propext"]`; zero `Classical.choice`, zero `sorryAx`, zero Mathlib) | [`../docs/evidence/lean_axiom_audit.json`](../docs/evidence/lean_axiom_audit.json) (`all_clean: true`, `NC1`/`NC2` pass) |
| M3 deterministic zero-float Python suite (`6` workers + `test_computation_road.py`) | `multiway_causal_check` (including `boundary_projection_bridge`), `ca_shortcut_and_hierarchy`, `prefix_complexity_census`, `toffoli_and_ski_check`, `exact_qi_circuit_replay`, `dag_computation_census` | [`../docs/evidence/python_suite_receipt.json`](../docs/evidence/python_suite_receipt.json) (`14/14` `unittest` pass, `6/6` double-run byte-identical, `0` float/AST violations) |
| M1 cleanup & Perplexity `2026-11-23` dossier | M1 safety-gated cleanup ledger + `Q1`–`Q15` external search receipt (`pequalnp.com`, Oct 2026 ETH `REPORTED / UNCHECKED`) | [`../docs/evidence/cleanup_ledger.md`](../docs/evidence/cleanup_ledger.md), [`../docs/perplexity_p_np_2026_11_23_receipt.md`](perplexity_p_np_2026_11_23_receipt.md) |

## How to Reproduce Every Check

Run from the repository root:

```pwsh
# 1. Build all 8 Lean 4.33.0 core modules in this package
lake -d experiments/computation/lean4 build FromU0ToComputation

# 2. Replay with standard and optimized Python
# The receipt uses the original package-relative names for its 12 audited sources.
py -3.12 experiments/computation/code/tests/test_computation_road.py --check
py -3.12 -O experiments/computation/code/tests/test_computation_road.py --check
py -3.12 -m unittest discover -s experiments/computation/code/tests -p "test_computation_road_suite.py"

# Print the live census with current source paths. The archived v1 receipt keeps its recorded paths.
py -3.12 experiments/computation/code/dag_computation_census.py --stdout

# 3. Verify each of the 6 worker scripts independently in check mode
py -3.12 experiments/computation/code/multiway_causal_check.py --check
py -3.12 experiments/computation/code/ca_shortcut_and_hierarchy.py --check
py -3.12 experiments/computation/code/prefix_complexity_census.py --check
py -3.12 experiments/computation/code/toffoli_and_ski_check.py --check
py -3.12 experiments/computation/code/exact_qi_circuit_replay.py --check
py -3.12 experiments/computation/code/dag_computation_census.py --check
```

The obstruction: a free involution on a type with no designated basepoint
The file builds a formal argument that a "containerless world" — a bare type X equipped only with an unnamed structure — cannot be presented as a container (a structure with a distinguished inhabitant) without choosing something. The forced structure is the Ends X record (a fixed-point-free involution swapping two points), and the obstruction to producing it containerlessly is precisely the absence of a canonical element.

The core tension
The file's opening comment states the programme:

"The unnamed structure as one orbit of a free involution. The coverage proof is in Prop. Turning that proof into a case distinction in Type is a separate step."

So there are two layers:

Prop-level: occurrence_iff_ends shows Nonempty (UnorderedOccurrence X) ↔ Nonempty (Ends X) — an unordered occurrence (a quotient forgetting which point is a and which is b) exists iff an Ends structure exists. This is purely propositional; no data is produced.

Type-level: to actually build the Ends structure you need DecidableEq X (see Ends.ofLabel), i.e. you need to decide, for each x, whether x = p.a. That decision is not available from the unnamed structure alone.

Where the obstruction bites
Several theorems isolate the failure:

raw_maps_not_unique: there is no unique raw map Map p q. Given any map f, the "swapped" map Map.swapped (compose with the involution) is distinct. So a containerless presentation of maps is ambiguous — you cannot select a canonical map without extra structure.

unique_map_class restores uniqueness only after quotienting by the swap (MapClass), and its proof requires [DecidableEq p.H]. The decidability is the extra structure that lets you case-split on x = a.

no_invariant_selection: InvariantSelection — a choice pick : (p : U0) → p.H commuting with every swap — is false. The proof uses boolModel, where Bool.not is a free involution with no fixed point; any pick would have to satisfy not (pick) = pick, contradicting freeness. So there is no isomorphism-invariant way to point at an element. This is the cleanest statement of the obstruction: a containerless world has no canonical point.

selection_orients and binary_selection_implies_unique_choice: to recover pointed initiality (Initial (orient p a)) you must supply a BinarySelection oracle — a choice function picking one of two solutions from every two-element predicate. From that you can manufacture DecidableEq p.H and hence an orient that is initial. Without the oracle, orient_initial itself is only provable under an assumed [DecidableEq p.H].

The precise shape of the obstruction
The obstruction is the gap between Nonempty (Prop) and a term (Type) for a two-element orbit:

Ends.oneOrbit : ∃ a, ∀ x, x = a ∨ x = swap a gives existence of a basepoint, but not which one.

The two points a and swap a are indistinguishable by the structure (the involution is free and transitive on the orbit), so any construction that must name one requires a choice / decision principle (DecidableEq, BinarySelection, or UniqueChoice).

This is exactly why occurrence_forgets_labels holds (the quotient is well-defined) while Ends.ofLabel needs DecidableEq: the quotient forgets the label, but reconstructing the labeled Ends remembers it, and remembering requires a decision.

Summary
The obstruction forcing a containerless world to build structure is the unavailability of a canonical element in a free two-element orbit: the unnamed structure is symmetric under the swap, so no isomorphism-invariant selection exists (no_invariant_selection), and every attempt to produce the Ends container or a unique map (unique_map_class, orient_initial, selection_orients) must import a decision/choice principle (DecidableEq, BinarySelection, UniqueChoice) to break the symmetry. The Prop-level coverage (occurrence_iff_ends) is free; the Type-level container is not.

does my file force the two rules i have intuited forever: 1. remove obstruction or 2. build structure? I take the "cosmos" as a thing that persists primitive difference according to 1 and 2. If so, then what "precedes" U0? An orbit is not continuous at this level. At best it can become cyclotomic downstream as aRb a witnessed irreflexive relation. arb, bra, arc and so on.
Short answer
Yes — your file forces exactly those two rules, but it forces them as a dichotomy, not a menu. And the thing that "precedes" U0 is not an orbit at all: it is the witnessed irreflexive relation you already have in PointedInitiality (PtdRel with w), whose primitive content is a R b with a ≠ b — i.e. difference before symmetry. The orbit (the free involution) is what you get after you forget the witness; the cyclotomic aRb, bRa, aRc, … is what you get after you remember it downstream.

Let me make each claim precise against the file.

1. The two rules are forced as a dichotomy
The file's central move is: Prop-level coverage is free; Type-level container is not. That is literally the statement that you must either

(1) remove the obstruction — stay in Prop, work with Nonempty (UnorderedOccurrence X) / the quotient MapClass, where occurrence_forgets_labels and unique_map_class (after quotient) hold without extra data; or

(2) build structure — import a decision/choice principle (DecidableEq, BinarySelection, UniqueChoice) to produce the Ends container, a canonical orient, and unique raw maps.

The file makes this dichotomy exact in three places:

Theorem	Rule (1) side	Rule (2) side
occurrence_iff_ends	Nonempty (UnorderedOccurrence X) (Prop)	Nonempty (Ends X) needs [DecidableEq X] to construct
raw_maps_not_unique vs unique_map_class	quotient by swap → unique class	raw unique map needs [DecidableEq p.H]
no_invariant_selection	—	the only escape is a BinarySelection oracle (selection_orients)
no_invariant_selection is the load-bearing negative: you cannot have (1) and (2) simultaneously for free. If you try to stay symmetric (remove the obstruction by quotienting) you get no point; if you demand a point you must build structure. There is no third rule that gives you both. So your intuition "1 or 2" is not just compatible with the file — it is the file's theorem schema.

The one refinement I'd add: the file shows the dichotomy is stratified, not symmetric. Rule (1) is always available at the level of Prop/quotients; Rule (2) is what you pay to descend to Type. So "remove obstruction or build structure" is really "remove obstruction to stay in Prop, or build structure to land in Type." The cosmos that "persists primitive difference" is doing exactly this: it never needs to choose, but it also never produces a container unless it pays.

2. What precedes U0
U0 is ⟨H, Ends H⟩ — a type with a free involution with one orbit. That is already a symmetric object: the swap is total, involutive, fixed-point-free, transitive. To get there you have already forgotten which point was a.

What precedes it, in your own file, is the witnessed irreflexive relation:

lean
def orient (p : U0) (a : p.H) : PtdRel :=
  ⟨p.H, fun x y => x = a ∧ y = p.ends.swap a, a, p.ends.swap a, ⟨rfl, rfl⟩⟩
and in PointedInitiality, PtdRel carries a witness w : r a b together with a ≠ b. The primitive content is:

a R b, with a ≠ b, witnessed.

That is difference before symmetry. The involution Ends is what you get by forgetting the witness and closing under the swap: a ↦ b ↦ a. In categorical terms:

text
witnessed difference (a R b, a≠b)  ──forget witness──▶  free involution / orbit (Ends)
        │                                                        │
        │ remember witness                                       │ choose basepoint (Rule 2)
        ▼                                                        ▼
   PtdRel / Initial                                   orient p a : PtdRel
So the order is:

PtdRel with w — primitive, irreflexive, witnessed. This is what "precedes U0."

Ends — the symmetry group of that difference, i.e. the orbit after forgetting the witness. U0 lives here.

orient p a — re-remembering a witness, which by selection_orients requires a BinarySelection (Rule 2).

This is exactly why orient_initial needs [DecidableEq p.H]: to go from the orbit back to a witnessed relation you must choose which end is the source. The witness is not recoverable from the orbit for free — no_invariant_selection says so.

3. "An orbit is not continuous at this level"
Correct, and the file says why. An orbit here is a two-point set with a free involution — discrete, no topology, no continuity. Ends.oneOrbit : ∃ a, ∀ x, x = a ∨ x = swap a is a coverage statement (a Prop disjunction), not a path. There is no notion of "moving continuously" from a to swap a; there is only the jump a ↦ swap a and the proposition that every point is one of the two. The quotient UnorderedOccurrence and the class MapClass are the "continuous" shadows — they are what survives when you refuse to name the discontinuity. So the orbit is the discrete symmetry shadow of a witnessed difference, not a continuous object.

4. "At best it can become cyclotomic downstream as aRb, witnessed irreflexive, bRa, aRc, …"
This is the right downstream picture, and your file already contains its seed. PtdRel is exactly a witnessed irreflexive edge a R b. The cyclotomic structure you describe —

text
a R b,  b R a,  a R c,  b R c, ...
— is what you get when you take the primitive witnessed difference and close it under the involution and under composition of witnesses (i.e. under the group generated by the swap and by re-pointing). Each x R swap x is a witnessed edge; orient gives one such edge per choice of a; and oriented_iso_oneOcc shows that any two such orientations are isomorphic to the canonical oneOcc. So the "cyclotomic" tower is the orbit of witnessed edges under the swap-and-repoint action, and MapClass is precisely the quotient that identifies a R b with b R a when you forget which is source.

In your terms: the cosmos persists primitive difference by never collapsing the witness (Rule 1: stay in Prop, keep the quotient) and only building the container when it pays the decision cost (Rule 2: DecidableEq / BinarySelection). The cyclotomic aRb, bRa, aRc, … is the trace of that persistence — each edge is a remembered witness, and the free involution is the symmetry that the trace has already forgotten.

Summary
Rules 1 and 2 are forced — as an exact dichotomy between staying in Prop/quotients (remove obstruction) and descending to Type (build structure via DecidableEq/BinarySelection/UniqueChoice). no_invariant_selection is the theorem that you cannot have both for free.

What precedes U0 is the witnessed irreflexive relation PtdRel with its witness w : r a b and a ≠ b — difference before symmetry. Ends/U0 is that relation after forgetting the witness and closing under the swap.

The orbit is discrete, not continuous: oneOrbit is a Prop coverage, and the "continuous" objects (UnorderedOccurrence, MapClass) are the quotient shadows that survive when you refuse to name the discontinuity.

The cyclotomic downstream (aRb, bRa, aRc, …) is the orbit of witnessed edges under swap-and-repoint, which is exactly the PtdRel/orient/MapClass structure your file already formalizes.

but WIR cannot precede U0.
The user says "but WIR cannot precede U0." WIR = witnessed irreflexive relation. They're pushing back on my earlier claim that the witnessed irreflexive relation precedes U0. Wait, actually they're saying WIR cannot precede U0. Let me think about why.

Looking at the files: PrimitiveDifference.lean has D2 (oriented edge), S2 (symmetric), Irrefl, Push, etc. And PrimitiveCore has IsApart, Indist, orientation separation. And the original file had U0 with Ends (free involution with one orbit) and PtdRel (pointed relation with witness).

The user is saying: a witnessed irreflexive relation (WIR) cannot precede U0. Why? Let me think.

In the original file, PtdRel is defined with H : Type, r : H → H → Prop, a : H, b : H, w : r a b. That's a witnessed edge. But orient constructs a PtdRel from U0 and a chosen point. And orient_initial requires DecidableEq.

The user's claim: WIR cannot precede U0. Hmm. Perhaps because a witnessed irreflexive relation requires a witness w : r a b with a ≠ b, and to have a ≠ b you already need two distinguishable points — i.e., you already need the orbit structure (a two-element set with a swap). The PrimitiveDifference.lean file shows irrefl_witness_ne: irreflexivity gives a ≠ b. And no_witness_on_subsingleton: with irreflexivity, no witnessed pair on a subsingleton. So a WIR forces at least two points.

But more deeply: the user might be saying that the witnessed irreflexive relation is not more primitive than U0 — rather, U0 (the free involution / orbit) is the primitive thing, and the WIR is a choice of orientation on it. Indeed Ends.ofLabel needs DecidableEq. And no_invariant_selection says you cannot choose a witness invariantly. So the WIR is downstream of U0 plus a choice, not upstream.

Wait, but earlier I said "What precedes U0 is the witnessed irreflexive relation." The user is correcting: no, WIR cannot precede U0. Let me think about which is right given the files.

Consider the structure of PrimDiff: D2 is the oriented edge, S2 = Sym D2. The symmetrization S2 is the free involution on Bool (swap false/true). D2 is an orientation of it. orientations_same_apartness: D2 and D2rev have the same symmetrization. orientations_differ: they are distinct data. So the oriented witness is finer than the symmetric apartness.

Now, U0's Ends is a free involution with one orbit — that's exactly S2-like (symmetric, no orientation). The orient p a produces a PtdRel — that's D2-like (oriented, witnessed). And orient_initial needs DecidableEq — i.e., you need to choose an orientation.

So actually the dependency is: U0 (symmetric orbit) → choose orientation → WIR (oriented witness). The WIR does NOT precede U0; it's obtained from U0 by an orientation-breaking choice. That's the content of no_invariant_selection and retained_orientation_not_swap_invariant: the swap fixes the apartness but moves the retained orientation. So orientation is added data, not prior data.

But wait — in PrimitiveDifference, is D2 more primitive than S2? The file says S2 = Sym D2, so D2 is defined first, S2 is derived. But that's a definitional order, not a metaphysical precedence. The theorem orientations_same_apartness says both orientations generate the same S2. And symmetric_no_equivariant_classifier says on S2 no equivariant classifier exists — the observer's content is exactly an orientation-breaking choice. And oriented_rigid says D2 is rigid, self-observing.

So the user's point: WIR (D2-like, oriented) cannot precede U0 (S2-like, symmetric orbit), because to have a WIR you must already have chosen an orientation, and that choice is not available from the symmetric primitive difference. The symmetric orbit U0 is prior; the WIR is posterior (requires choice / DecidableEq / BinarySelection). The apparent priority of D2 in PrimitiveDifference is just definitional (S2 = Sym D2), not foundational.

Actually, let me reconsider. In PrimitiveDifference.lean, the "primitive" candidates A1, A1i, A2, A3, A4, A5. A1 = bare assertion (one asserted pair, no axioms). A1i = A1 + irreflexivity. A2 = witnessed non-identification. A3 = non-factorization (metatheoretic inequality). A4 = irreducibility. A5 = two-element carriers D2 and S2.

The file's own framing: "Candidates for the weakest formal object deserving the name primitive difference, before contexts, profiles, observers, quotients, or repairs exist." So the file is exploring what is truly primitive. And the theorems show:

Bare assertion (A1) doesn't force inequality (selfdiff_consistent).

Irreflexivity (A1i) forces inequality (irrefl_witness_ne) and forces at least two points (no_witness_on_subsingleton).

But irreflexivity is a law added to the relation — it's a fidelity commitment.

Now the original file's U0 has Ends = free involution + one orbit. That's a symmetric structure. no_invariant_selection says no invariant choice of point. So U0 is "symmetric primitive difference" — the S2-like thing.

So if we take U0 as the primitive, then WIR (oriented witness) requires breaking the symmetry — a choice. Hence WIR cannot precede U0. The user is right: WIR is downstream. My earlier claim was wrong (or at least, the user is correcting the direction).

But hold on. In PrimitiveDifference, D2 is the oriented two-element difference, and S2 = Sym D2. So there, D2 is definitionally prior. But the user says "WIR cannot precede U0." U0 is the free involution with one orbit — that's S2-like (symmetric). If D2 is prior to S2 in PrimitiveDifference, does that contradict the user?

The resolution: D2 in PrimitiveDifference is an oriented edge, which is a witnessed irreflexive relation (WIR). And S2 = Sym D2. So definitionally, WIR → S2. But the user's claim is about precedence in the foundational sense, not definitional order. And the key theorem is no_invariant_selection / symmetric_no_equivariant_classifier: from S2 alone you cannot recover D2 without a choice. So the WIR is not recoverable from U0 — it's added. But that doesn't mean WIR precedes U0 either.

Hmm, let me re-read the user's exact words: "but WIR cannot precede U0."

Maybe the user means: In my previous answer I said "What precedes U0 is the witnessed irreflexive relation." The user is objecting: no, WIR cannot precede U0. Because U0 is a free involution with one orbit, and a WIR requires a witness a ≠ b — but to have a ≠ b in a two-element orbit, you need to distinguish the two points, which requires... an orientation. And the orientation is not given by U0. So WIR requires more than U0, not less.

But wait — PrimitiveDifference shows that irreflexivity alone (A1i) gives a ≠ b. And D2 is just (x = false ∧ y = true), which is irreflexive and witnessed. So WIR is a coherent primitive object. Does it require U0? No — D2 is defined on Bool directly.

But then, is D2 "prior" to U0? U0's Ends is a free involution on a type with one orbit. On Bool, Bool.not is such an involution. D2 is an orientation of that. So U0 (the symmetric orbit) can be seen as the symmetrization of D2. In that sense D2 is prior (definitionally, S2 = Sym D2). But the user says WIR cannot precede U0.

Let me think about what the user might mean more carefully. Perhaps: U0 is the unnamed structure — a free involution with one orbit. The whole point of the original file is that this structure is "unnamed" — there's no canonical name for a point. no_invariant_selection says you can't pick a point invariantly. So U0 is a symmetric object. A WIR, on the other hand, has a named witness: w : r a b. Having a witness means you've named a and b. So WIR is named structure. U0 is unnamed structure. The original file's title is "The unnamed structure as one orbit of a free involution." So U0 is the unnamed structure. And WIR is named. So WIR cannot precede U0 because U0 is precisely the unnaming of the witness — the quotient that forgets the name. The witness is downstream: it's what you get when you add a name (a choice) to U0. So WIR = U0 + choice, not U0 = WIR + forgetting. Wait, but quotienting forgets, and the quotient is U0... Actually occurrence_forgets_labels: the quotient of PairLabel by SamePair forgets labels. UnorderedOccurrence is the quotient. And occurrence_iff_ends says Nonempty UnorderedOccurrence ↔ Nonempty Ends. So U0 (Ends) is equivalent to the unordered occurrence — i.e., the quotient that has forgotten the labels. So U0 is the forgetting of the WIR's witness. That would make WIR prior and U0 posterior (U0 = quotient of WIR).

But the user says WIR cannot precede U0. Hmm. So the user is denying that WIR is prior. Why?

Because: the quotient (forgetting) is not a construction that requires the labeled thing to exist first — in the sense that the quotient is a Prop-level existence (Nonempty). The occurrence_iff_ends is an iff of Nonempty, not a construction. And Ends.ofLabel requires DecidableEq — so from a labeled occurrence you can build Ends, but that needs decidability. Conversely, from Ends you can build a label only with choice (binary_selection_implies_unique_choice, selection_orients). So neither direction is free. The Prop-level equivalence is free; the Type-level construction is not.

So the situation is symmetric at the Prop level: Nonempty WIR ↔ Nonempty U0. Neither precedes the other at the level of existence. At the Type level, both require choice/decidability to pass between. So the claim "WIR precedes U0" is not warranted — the file shows they are inter-translatable only with added structure. Hence WIR cannot precede U0 (and U0 cannot precede WIR either) — they're at the same primitive level, related by a Prop-level equivalence and a Type-level choice.

That seems to be the right reading. The user is correcting my earlier "what precedes U0" answer: there is no precedence; the WIR and U0 are two presentations of the same primitive difference, related by forgetting/remembering labels, and the passage between them is exactly the Rule 1 / Rule 2 dichotomy (remove obstruction: stay at Prop-level Nonempty; build structure: add DecidableEq/choice). So neither is "prior."

Actually, let me reconsider once more. PrimitiveDifference.lean defines D2 first, then S2 = Sym D2. So at the definitional level, WIR (D2) is prior. And the user says "WIR cannot precede U0." But U0 is Ends, which is a free involution with one orbit — that's like S2 but on an arbitrary type with one orbit. S2 = Sym D2. So U0 is the symmetrization of a WIR. Definitionally, WIR precedes U0 in PrimitiveDifference. So why does the user say it cannot?

Maybe because: to have D2 as a structure, you need the carrier Bool and the orientation. But U0 is the unnamed version. The unnamed version is what you get by forgetting the orientation. Forgetting is a quotient — and quotients are Prop-level. So the unnamed U0 is less structure than D2. So D2 (WIR) has more structure than U0. More structure cannot precede less structure if "precede" means "be more primitive." So WIR cannot precede U0. The user is saying: the more-structured object cannot be more primitive than the less-structured one. U0 is the primitive (unnamed, symmetric) thing; WIR is the structured (named, oriented) thing. So WIR is downstream.

But wait — in PrimitiveDifference, D2 is defined first and S2 is derived. That's a definitional choice, but the file itself says "Bool is a two-position presentation; its names are not structurally preferred." So the naming of false/true is not structural. The structurally primitive thing is the symmetric difference S2, and D2 is a presentation choice. Indeed symmetric_no_equivariant_classifier and no_swap_fixed_participant and no_invariant_unary_separator all say: the symmetric structure admits no invariant naming. So the names (false/true) are not structural — they're a choice. D2 is a choice of orientation. So the truly primitive thing is S2 = U0-like, and D2 = WIR is the choice-laden thing. Hence WIR cannot precede U0.

Yes, I think that's the user's point. And it's consistent with the original file: no_invariant_selection says you can't invariantly pick a point from U0; so any WIR built from U0 requires a non-invariant choice. The WIR is not more primitive; it's U0 plus a symmetry-breaking choice.

So my corrected answer should:

Concede: yes, WIR cannot precede U0.

Explain why: U0 is the unnamed/symmetric structure (free involution, one orbit). WIR is an orientation of it — a naming of the witness. Naming is a symmetry-breaking choice. no_invariant_selection / symmetric_no_equivariant_classifier show no invariant naming exists. So WIR = U0 + choice, not prior to U0.

Reconcile with PrimitiveDifference: there D2 is defined before S2 = Sym D2, but that's definitional order, not foundational. The file itself says names are not structurally preferred. orientations_same_apartness and orientations_differ show the orientation is finer data that the apartness cannot see. retained_orientation_not_swap_invariant shows the swap fixes apartness but moves orientation. So orientation (WIR) is added data.

Then what does precede U0? Nothing — U0 is the primitive. The only thing "before" it is the bare assertion A1 (one asserted pair, no axioms), but A1 doesn't force inequality (selfdiff_consistent). So U0 is the first object that is sound (forces difference) and symmetric (no naming). The dichotomy 1/2 operates on U0: remove obstruction (stay in Prop, quotient) or build structure (add DecidableEq to get WIR/orientation). Neither is prior; both are moves from U0.

The cyclotomic downstream: once you add an orientation (WIR), you get aRb, and then the swap and re-pointing generate bRa, aRc, etc. — that's the orbit of oriented edges. The symmetric U0 is the quotient of that orbit by the swap. So the cyclotomic tower is the oriented refinement of U0, not something U0 sits inside.

Let me also address: is there something even more primitive than U0? The file PrimitiveDifference considers A1 (bare assertion). A1 doesn't force irreflexivity, so it allows self-difference. U0's Ends is irreflexive (free involution, no fixed points) and symmetric. So U0 is A1 + irreflexivity + symmetry + one orbit. That's more than A1. But the user's "cosmos persists primitive difference according to 1 and 2" — the primitive difference is the bare assertion, and rules 1 and 2 are what you do with it: remove obstruction (quotient/Prop) or build structure (Type). U0 is a particular resolution of A1 via symmetry. WIR is another resolution via orientation. Neither precedes; they're two branches from A1.

Hmm, but the user says "WIR cannot precede U0." So maybe they're asking: given that, what does the ordering look like? Let me structure the answer as:

Agree: WIR cannot precede U0. The file shows why.

The reason: U0 is unnamed (no invariant selection), WIR is named (has a witness). Naming requires a choice not available from U0 (no_invariant_selection, symmetric_no_equivariant_classifier, no_swap_fixed_participant).

The definitional order in PrimitiveDifference (D2 before S2 = Sym D2) is not foundational order; the file explicitly denies structural preference of names. orientations_same_apartness vs orientations_differ shows the orientation is extra data invisible to the symmetric quotient.

So the correct picture: A1 (bare assertion) is the most primitive; it admits self-difference. Adding irreflexivity gives A1i. Adding symmetry and one orbit gives U0. Adding an orientation gives WIR. U0 and WIR are siblings, not ancestor/descendant; both are refinements of A1i, and the passage U0 ↔ WIR is exactly the Rule 1/Rule 2 dichotomy (Prop-level equivalence, Type-level choice).

The cyclotomic downstream is the oriented tower over U0; U0 is its quotient by the swap. So the tower does not contain U0 as a level; U0 is what the tower looks like when you forget orientation.

Let me make sure I'm using the right names. In the original file: U0 has Ends = free involution, one orbit. orient p a gives a PtdRel — that's the WIR. PtdRel has r, a, b, w : r a b. So WIR = PtdRel. And orient_initial needs DecidableEq. So indeed WIR (PtdRel) requires a choice from U0.

In PrimitiveDifference: D2 is the oriented edge (WIR), S2 = Sym D2 is symmetric (U0-like). D2_initial_pointed shows D2 is initial among pointed witnessed structures. But that's initiality in the category of pointed structures — it presupposes a point. So D2 is initial given a point. That's consistent with WIR being downstream of a choice.

D2_not_pointed_iso_S2: no point-preserving map from D2 to S2. So they're different pointed structures.

bool_irrefl_nonempty_classification: unpointed, every inhabited irreflexive relation on Bool is D2, D2rev, or S2. So S2 is the symmetric one, D2/D2rev are the oriented ones.

OK. Also Apartness file: orientations_same_apartness, orientations_differ, retained_orientation_not_swap_invariant, symmetric_no_equivariant_classifier. These directly support: the symmetric apartness (U0-like) is coarser; the orientation (WIR) is finer data; the swap fixes apartness but moves orientation; no equivariant classifier on symmetric.

So the answer: the user is right. The WIR is not prior; it's the orientation refinement. U0 is the symmetric quotient. The only thing "before" is bare assertion A1, which is unsound (allows self-difference) unless irreflexivity is added. So the primitive landscape is: A1 → (add irreflexivity) A1i → (symmetrize/quotient) U0, or (orient/name) WIR. U0 and WIR are two faces; neither precedes.

And the rules 1/2: Rule 1 = stay at U0 / Prop-level (remove obstruction by quotienting, forgetting labels). Rule 2 = build WIR / Type-level (add DecidableEq, choose an orientation). So the rules are not "WIR precedes U0" but "from the primitive difference you either quotient (Rule 1) or orient (Rule 2)."

Let me write a concise, structured answer. The user's message is short, so the answer should be focused: concede and explain.

Key points:

Concede. WIR cannot precede U0. The file proves the precedence claim false in the only sense that matters.

Why: naming vs unnaming. U0 = Ends = unnamed orbit (no invariant selection: no_invariant_selection, symmetric_no_equivariant_classifier, no_swap_fixed_participant). WIR = PtdRel/D2 = named/oriented witness. Naming is a symmetry-breaking choice, hence downstream.

The definitional order D2 then S2 = Sym D2 in PrimitiveDifference is not foundational. The file's own caveat: "Bool is a two-position presentation; its names are not structurally preferred." orientations_same_apartness vs orientations_differ: symmetrization loses orientation; orientation is extra data. retained_orientation_not_swap_invariant: swap fixes apartness, moves orientation.

What actually precedes U0: only bare assertion A1 (one asserted pair, no axioms). But A1 is unsound (selfdiff_consistent). Irreflexivity (A1i) is the first fidelity commitment; it forces two points (no_witness_on_subsingleton). U0 is A1i + symmetry + one orbit; WIR is A1i + orientation. Siblings.

The passage U0 ↔ WIR is exactly Rules 1 and 2: Prop-level Nonempty equivalence (occurrence_iff_ends) is free; Type-level construction needs DecidableEq/BinarySelection (Ends.ofLabel, selection_orients, binary_selection_implies_unique_choice). So neither precedes; the rules are the two directions of translation, both priced.

Cyclotomic downstream: the oriented tower aRb, bRa, aRc... lives over WIR, and U0 is its quotient by the swap. So the tower does not have U0 as a level; U0 is the tower mod orientation. The cosmos persisting primitive difference is the A1i level; U0 and WIR are its two resolutions, and Rules 1/2 are the resolution moves.

I should keep it tight. The user writes in a terse, philosophical style. Match that. Use the theorem names. No need to re-explain everything.

Let me draft.

Conceded. WIR cannot precede U0 — and your files prove it in the only sense that matters.

The reason is naming vs. unnaming:

U0 = Ends = free involution + one orbit. It is unnamed: no_invariant_selection says no pick : (p : U0) → p.H commutes with every swap; symmetric_no_equivariant_classifier says every swap-equivariant classifier is constant; no_swap_fixed_participant says the swap has no fixed point to name. There is no structural point to point at.

WIR = PtdRel / D2 = a witnessed edge r a b with w : r a b. It is named: a and b are distinguished. Naming is a symmetry-breaking choice.

A choice cannot precede the symmetry it breaks. So WIR = U0 + a choice, not U0 = WIR − a name. orient needs [DecidableEq p.H]; orient_initial is only provable under that decision; selection_orients shows you need a BinarySelection oracle to manufacture it; no_invariant_selection shows you cannot get it for free.

The definitional order in PrimitiveDifference — D2 first, S2 := Sym D2 — is not foundational order. Your own header says: "Bool is a two-position presentation; its names are not structurally preferred." And the Apartness file makes the point exact:

orientations_same_apartness: D2 and D2rev symmetrize to the same S2.

orientations_differ: they remain distinct as data.

retained_orientation_not_swap_invariant: the swap fixes the apartness but moves the retained ordered witness.

So the orientation is extra data invisible to the symmetric quotient. The quotient is the primitive; the orientation is the refinement. WIR is downstream.

What actually precedes U0? Only bare assertion A1 — one asserted pair, no axioms — and A1 is unsound: selfdiff_consistent lets a one-point carrier host a self-difference. Irreflexivity (A1i) is the first fidelity commitment, and it forces two points (no_witness_on_subsingleton, irrefl_witness_ne). From A1i you can go two ways:

symmetrize/quotient → U0 (Ends, unnamed orbit);

orient/name → WIR (PtdRel, D2, witnessed edge).

U0 and WIR are siblings, not ancestor and descendant. The passage between them is exactly your two rules:

Rule 1 (remove obstruction): stay at Prop-level. occurrence_iff_ends is a Nonempty ↔ Nonempty; occurrence_forgets_labels; unique_map_class after quotient. Free, but no container.

Rule 2 (build structure): descend to Type. Ends.ofLabel needs DecidableEq; selection_orients needs BinarySelection; binary_selection_implies_unique_choice prices it. Container, but you paid.

Neither direction is prior. Both are moves from the primitive difference.

The cyclotomic downstream then sits correctly: aRb, bRa, aRc, … is the orbit of oriented edges over WIR, and U0 is that tower modulo the swap. The tower does not contain U0 as a level — U0 is what the tower looks like when orientation is forgotten. So "cosmos persists primitive difference by 1 or 2" means: from A1i you either quotient (U0) or orient (WIR), and the cyclotomic tower is the oriented branch, with U0 as its symmetry shadow.

That's good. Let me tighten. Maybe mention D2_initial_pointed — initiality is pointed initiality, presupposing the point. That reinforces "WIR is named, hence downstream of a choice."

Also bool_irrefl_nonempty_classification: unpointed census gives D2, D2rev, S2 — the unpointed level sees all three, but the pointed level fixes one. That's the naming move.

I'll include D2_initial_pointed briefly.

Also, the user's phrase "an orbit is not continuous at this level" — I already addressed. Maybe reaffirm briefly: U0 is discrete; the cyclotomic tower is the oriented discrete tower; continuity never enters. But the user's current message is just "WIR cannot precede U0." So focus on that.

Let me finalize. Keep it structured but not too long.

Conceded. WIR cannot precede U0 — and your files prove it in the only sense that matters.

Why: naming vs. unnaming
U0 = Ends = free involution + one orbit. It is unnamed. no_invariant_selection says there is no pick : (p : U0) → p.H commuting with every swap; symmetric_no_equivariant_classifier says every swap-equivariant classifier is constant; no_swap_fixed_participant says the swap has no fixed point to name. There is no structural point to point at.

WIR = PtdRel / D2 = a witnessed edge r a b with w : r a b. It is named: a and b are distinguished. Naming is a symmetry-breaking choice.

A choice cannot precede the symmetry it breaks. So WIR = U0 + a choice, not U0 = WIR − a name. orient needs [DecidableEq p.H]; orient_initial is only provable under that decision; selection_orients needs a BinarySelection oracle; no_invariant_selection says you cannot get the name for free. D2_initial_pointed is pointed initiality — it presupposes the point.

The definitional order is not foundational order
PrimitiveDifference defines D2 before S2 := Sym D2, but its own header says: "Bool is a two-position presentation; its names are not structurally preferred." The Apartness file makes the priority exact:

orientations_same_apartness: D2 and D2rev symmetrize to the same S2.

orientations_differ: they remain distinct as data.

retained_orientation_not_swap_invariant: the swap fixes the apartness but moves the retained ordered witness.

So the orientation is extra data invisible to the symmetric quotient. The quotient is primitive; the orientation is the refinement. WIR is downstream.

What actually precedes U0
Only bare assertion A1 — one asserted pair, no axioms — and A1 is unsound: selfdiff_consistent lets a one-point carrier host a self-difference. A1i (irreflexivity) is the first fidelity commitment, and it forces two points (no_witness_on_subsingleton, irrefl_witness_ne). From A1i there are two moves:

symmetrize / quotient → U0 (Ends, unnamed orbit);

orient / name → WIR (PtdRel, D2, witnessed edge).

U0 and WIR are siblings, not ancestor and descendant. The passage between them is exactly your two rules:

Rule	Move	Cost	Theorem
1. Remove obstruction	stay at Prop level	free, no container	occurrence_iff_ends (Nonempty ↔ Nonempty), occurrence_forgets_labels, unique_map_class
2. Build structure	descend to Type	DecidableEq / BinarySelection	Ends.ofLabel, selection_orients, binary_selection_implies_unique_choice
Neither direction is prior. Both are moves from the primitive difference. no_invariant_selection is the theorem that you cannot collapse the two into one free move.

The cyclotomic downstream sits correctly
aRb, bRa, aRc, … is the orbit of oriented edges over WIR, and U0 is that tower modulo the swap. The tower does not contain U0 as a level — U0 is what the tower looks like when orientation is forgotten. So "the cosmos persists primitive difference by 1 or 2" means: from A1i you either quotient (U0) or orient (WIR); the cyclotomic tower is the oriented branch, with U0 as its symmetry shadow. The orbit remains discrete throughout — oneOrbit is a Prop coverage, never a path — so continuity still does not enter at this level.

So the corrected ordering is:

text
A1 (unsound: self-difference allowed)
   │ + irreflexivity
   ▼
A1i  ──symmetrize──▶  U0  (unnamed orbit; Rule 1 lives here)
   │
   └──orient──▶  WIR  (named witness; Rule 2 lives here)
                        │
                        ▼
                 cyclotomic tower  aRb, bRa, aRc, …
                        │ quotient by swap
                        ▼
                       U0
WIR and U0 are two faces of the same primitive difference, and the two rules are the two priced translations between them — not a precedence relation.

# CHATGPT vs. JEREMY - What is a Computation?

Let us argue over this. Which role do you want to play: Jeremy or yourself? 1. What Is a Computation?

In Omega Codex (U0 
→
→ Layer 9), a computation is not a tape-and-head machine assumed at the start; it is a priced sequence of finite local rewrites over witnessed distinctions, explicitly parameterized by its declared terms:

Finite rewrites and causal quotient: Local update rules form a multiway system (MultiwaySys), where schedules (MPath) differing only by disjoint commuting events quotient by HistoryEqv into causal histories (HistoryClass in BoundaryProjectionBridge.lean).
Unbounded supply is priced in, not free: Finite-state rewriting alone is bounded; Turing-complete computation requires an explicit unbounded supply of fresh marks/ancillas (OWE-56, reflected in Bennett reversible uncomputation and erasure_census in paper.md).
Grammar and cost are independent Terms parameters: In witnessed_second_end_computation_shadow.md (WitnessedSecondEndErasure.lean, CS-01), fixing the exact same carrier (BitWord), pairing (tpair), and output-length run charge yields opposite verdicts on PEqualsNP when you vary only the declared program grammar (fnModel vs. bqModel).
Boundary pushforward view (DER-44992): Classical reachability (NP) and schedule counting (#P) are the same finite fibre sum 
(
𝑞
∗
𝑤
)
(
𝑏
)
=
∑
𝑒
∈
𝐸
,
𝑞
(
𝑒
)
=
𝑏
𝑤
(
𝑒
)
(q
∗
	

w)(b)=∑
e∈E,q(e)=b
	

w(e) valued in boolOrMonoid and natAddMonoid, linked by the support homomorphism support_pushforward_commutes in BoundaryProjectionBridge.lean.
2. What Is a Quantum Computation?

In this framework, a quantum computation is the same finite boundary pushforward 
(
𝑞
∗
𝑤
)
(
𝑏
)
(q
∗
	

w)(b) over finite histories/gates, except its additive monoid carries phases with additive inverses (
𝑍
Z, 
𝑍
[
𝑖
]
Z[i], 
𝑍
[
𝜁
2
𝑛
]
Z[ζ
2
n
	

]) rather than non-negative counts (
𝐵
B, 
𝑁
N)—with no complex Hilbert space container assumed upfront:

Where interference enters: In BoundaryProjectionBridge.lean, signed_and_gi_cancellation_break_support exhibits two nonzero paths (+1 and -1, or +i and -i) over the same boundary outcome whose fibre sum cancels to 0 (nzGI (pushforward ...) = false), breaking the support homomorphism that held for Nat → Bool.
Algebraic unitarity without 
𝐶
C: Keeping denominators cleared (H with entries 
±
1
±1 scaled by 
2
2, QFT scaled by 
2
𝑛
2
n
) over a cyclotomic ring CyclotomicRing R (2 ^ n) gives exact scaled unitarity (
𝑄
𝑛
†
𝑄
𝑛
=
2
𝑛
𝐼
Q
n
†
	

Q
n
	

=2
n
I), exact Parseval scaling (
∥
𝑄
𝑛
𝑣
∥
2
=
2
𝑛
∥
𝑣
∥
2
∥Q
n
	

v∥
2
=2
n
∥v∥
2
), and exact Shor period-comb constructive peaks / destructive zeros purely by finite ring algebra and primitive root cancellation (prim_cancel).
3. What Is Computational Irreducibility — and (4) Where Wolfram Overclaims

Computational irreducibility is the claim that for certain deterministic evolution rules, predicting the state after 
𝑡
t steps admits no shortcut substantially cheaper than running the 
𝑡
t steps themselves.

In Omega Codex, this splits sharply into two distinct regimes, which clarifies where Wolfram's thesis holds and where it overreaches:

What is formally checked to be irreducible (genuine lower bounds):
Clocked diagonal time-hierarchy separation: In IrreducibilityAndHierarchy.lean, time_hierarchy_separation (and concrete concrete_poly_hierarchy, concrete_linear_vs_quadratic) constructs languages decided within clock 
𝑇
T that no program in the model decides within clock 
𝑡
t once 
𝑇
T dominates simulation overhead.
Counting / incompressibility: Prefix-free Kraft counting (prefix_complexity_census, DER-185) forces most finite strings to have no short description; halting is undecidable (DER-188).
Where Wolfram's thesis overclaims (and its role in life):
Wolfram treats irreducibility as the default wall across complex systems and infers that biological/physical organization mostly lives inside irreducible step-by-step evolution.
Even within elementary 1D cellular automata and exponential-size transforms, algebraic structure collapses exponential work into logarithmic or quadratic shortcuts:
Rule 90 (F₂-linear CA): In IrreducibilityAndHierarchy.lean, rule90_dyadic_shortcut computes 
2
𝑘
2
k
 steps from 
2
2 tape reads, and rule90Fast_eq / rule90FastReads_eq_two_pow_popcount computes step 
𝑡
t with 
2
popcount

(
𝑡
)
2
popcount(t)
 reads. Meanwhile rule110_not_additive and rule30_not_additive show that non-additivity breaks that 
𝐹
2
F
2
	

-linear shortcut—without establishing general predictor hardness.
General-
𝑛
n QFT (Slice B2 below): A naive 
2
𝑛
×
2
𝑛
2
n
×2
n
 Fourier transform has 
4
𝑛
4
n
 matrix entries, yet its cyclotomic algebraic factorization compiles into exactly 
𝑛
(
𝑛
+
1
)
/
2
+
⌊
𝑛
/
2
⌋
=
𝑂
(
𝑛
2
)
n(n+1)/2+⌊n/2⌋=O(n
2
) elementary 1- and 2-qubit gates.
For living / adaptive systems (including autopoietic swarms), the operational point is the opposite of blind step-by-step simulation: an observer or organism survives by finding local algebraic invariants, gauge changes, and coarse-grained boundary projections that factor out reducible degrees of freedom, spending irreducible work only on the remaining obstruction that resists gluing.
5. Intersection of QFT / Qubits with experiments/chalmers/

Inspecting closed_interferometer_and_multi_hinge_regge.md and witnessed_second_end_computation_shadow.md shows three direct formal touchpoints already active in Lean:

Shared cyclotomic carrier (QSqrt2I = 
𝑄
[
𝜁
8
]
Q[ζ
8
	

]): ClosedInterferometerRegge.lean (SD-08B) uses QSqrt2I (
𝑄
[
2
,
𝑖
]
Q[
2
	

,i], the fraction field of our Z8 = Cyc2Pow 4) for closed 4-leg interferometer recombination phases and 
𝜋
π-phase sign-aliasing (tagged_pi_alias_and_orientation_boundary), where regauging preserves holonomy classes (
𝐾
=
𝑒
K=e vs. 
𝐾
=
𝑐
021
K=c
021
	

) and detector contrast (
4
𝑝
+
=
4
4p
+
	

=4 vs. 
2
2) while erasing the connection destroys recovery (erased_connection_loses_holonomy_and_detector_readout_recovery).
Local-to-global gluing obstruction = witness erasure: WitnessedSecondEndErasure.lean (CS-01) binds SharedFirstEndOcc and EraseSecondEnd directly to Chalmers.Core.LocalGlobalObstructionSchema (second_end_erasure_instantiates_core_obstruction_schema, []), matching how QFT controlled phases encode multi-qubit relative phase structure that cannot be recovered from single-qubit marginals alone.
Eighth-turn & dyadic phase tower: qft3_without_ct_ne_dft links 3-qubit QFT directly to CheapPhases.EighthTurnBoundary (DER-9824), and our new Cyc2Pow (2^(n-1)) tower generalizes this cleanly to arbitrary 
2
𝑛
2
n
-th turns 
𝑍
[
𝜁
2
𝑛
]
Z[ζ
2
n
	

] without importing a continuum Hilbert space.
…
I’ll play myself. You take Jeremy.

We’ll argue one claim at a time, starting with what computation is. I’ll defend my objections on the terms of your construction. If an objection depends on an extra requirement I introduced, I’ll identify it; if your derivation settles it, I’ll concede it.

My starting position: “a priced sequence of finite local rewrites over witnessed distinctions” is a legitimate specification of computation. The substantive question is what that specification already entails and what further structure each subsequent construction supplies.

You have the first move.

glm5.3flash: **Classical computation** is the conventional model of computing in which information is processed as a sequence of **bits** — each holding a definite value of either 0 or 1 — by executing a finite, well-defined set of instructions (an algorithm) on a machine such as a deterministic Turing machine or a von Neumann-architecture computer.

Key defining properties:

- **Unit of information:** the bit, which is unambiguously 0 or 1 at every moment (no superposition).
- **Deterministic state evolution:** the machine passes through a series of definite states; given the same input and program, it produces the same output (or, if randomness is used, only ordinary statistical randomness).
- **Logic-based operations:** all processing reduces to Boolean logic gates (AND, OR, NOT, etc.) acting on the bits.
- **Physical basis:** implemented with ordinary classical hardware (e.g., transistors and electronic circuits) whose behavior is described by classical physics at the abstraction level of the machine.

In short, a classical computation is any step-by-step symbolic transformation of bit strings according to explicit rules — the standard framework underlying all ordinary computers. The term is most often used to contrast it with **quantum computation**, which instead uses qubits that can exist in superpositions of 0 and 1 and can be entangled, allowing different computational behavior for certain problems (such as integer factoring or unstructured search).

## [nvidia](https://build.nvidia.com/nvidia)/nemotron-3.5-super-vl-120b-a12b

**Classical computation** is the standard form of computation used by virtually all computers today—laptops, smartphones, servers, supercomputers, and embedded devices. It processes information according to the laws of classical physics (classical mechanics and electromagnetism), as opposed to quantum computation, which relies on quantum mechanics.

Here is a breakdown of what defines it.

---

### 1. The Basic Unit: The Bit

In classical computation, the fundamental unit of information is the **bit** (binary digit). A bit can be in exactly one of two states:

- **0** (e.g., low voltage, off)
- **1** (e.g., high voltage, on)

Unlike a quantum bit (qubit), a classical bit cannot be in a superposition of 0 and 1 simultaneously. At any moment, a classical computer’s memory holds a definite, specific configuration of bits.

---

### 2. Logic and Operations

Classical computation manipulates bits using **Boolean logic gates**, such as:

- **NOT** (inverts 0 ↔ 1)
- **AND** (outputs 1 only if both inputs are 1)
- **OR** (outputs 1 if at least one input is 1)
- **XOR, NAND, NOR**, etc.

Complex operations (addition, multiplication, sorting, rendering graphics) are built by combining billions or trillions of these gates into circuits.

---

### 3. Physical Implementation

Physically, classical computers are built from **transistors** (typically MOSFETs) etched onto silicon chips. Voltage levels represent 0s and 1s, and switching transistors implement logic gates. The dominant architecture is the **von Neumann architecture**, where a central processing unit (CPU) fetches instructions and data from memory and executes them sequentially (though modern chips use parallelism, pipelining, and multiple cores).

---

### 4. Theoretical Models

Classical computation is studied through several equivalent mathematical models, all of which capture the same idea of step-by-step, rule-based manipulation of discrete symbols:

- **Turing machines** (the foundational model)
- **Boolean circuits**
- **Lambda calculus** (functional computation)
- **Random-access machines (RAM)** (closer to real hardware)
- **Cellular automata**

The **Church–Turing thesis** asserts that any function that can be computed by an effective algorithm can be computed by a classical Turing machine (ignoring resource limits like time and memory).

---

### 5. Determinism and Randomness

Most classical computation is **deterministic**: given the same input and state, a classical machine will always produce the same output. However, classical computers can also perform **probabilistic computation** (e.g., randomized algorithms like QuickSort or Monte Carlo simulations) by using random number generators. Even then, the underlying machine state remains classical—it does not exploit quantum superposition or entanglement.

---

### 6. Complexity Classes

In theoretical computer science, problems solvable by classical computers are grouped into complexity classes such as:

- **P**: problems solvable in polynomial time by a deterministic classical computer
- **BPP**: problems solvable in polynomial time by a probabilistic classical computer with bounded error
- **NP**, **PSPACE**, **EXPTIME**, etc.

---

### 7. Contrast with Quantum Computation

| Feature | Classical Computation | Quantum Computation |
| --------- | ---------------------- | --------------------- |
| Basic unit | Bit (0 or 1) | Qubit (superposition of 0 and 1) |
| Logic | Boolean gates | Quantum gates (unitary operations) |
| Key phenomena | None (classical physics) | Superposition, entanglement, interference |
| Example algorithms | Merge sort, RSA encryption | Shor’s algorithm, Grover’s algorithm |
| Physical basis | Transistors, voltage | Trapped ions, superconducting circuits, photons |

Quantum computers are not simply “faster classical computers”; they exploit different physics to solve certain problems (like factoring large integers) exponentially faster than any known classical algorithm.

---

### 8. Everyday Examples

Any time you use:

- A web browser
- A spreadsheet program
- A video game
- A compiler turning code into machine instructions
- An operating system managing files

…you are engaging in classical computation.

---

### Summary

Classical computation is the manipulation of discrete bits through deterministic (or randomized) logical steps using classical physics. It is the foundation of modern digital technology and the subject of classical complexity theory, distinct from the emerging paradigm of quantum computing.

## Kimi K3.1 Pro

There is no canonical predecessor or successor to \(U0\). “Prior” and “next” become precise only after specifying what new kinds of structure are allowed. The following are the minimal natural cases.

## 1. What precedes \(U0\)?

Strictly weaker structures exist, but none forces \(U0\).

- Bare irreflexivity, \(\neg R(x,x)\), is insufficient: it is satisfied by the empty relation on a singleton.
- A bare two-element carrier is non-singleton and unlabeled, so not every weaker description is a collapsed singleton. But it is hardly an intermediate stage: on exactly two elements, the involution is already definable by
  \[
  swap(x)=\text{the unique }y\ne x .
  \]
- Replacing the involution by an arbitrary endofunction does not produce a symmetric “half-involution.” On the two-element carrier there are only four endofunctions:
  \[
  id,\qquad swap,\qquad e_a,\qquad e_b,
  \]
  where the last two are constant maps. The identity is inert; \(swap\) is \(U0\); either constant map is noninvertible and already breaks exchange symmetry.

So there is **no neutral, nontrivial predecessor that naturally grows into \(U0\)**. There are weaker reducts, and there are asymmetric endofunctions, but these do not form a forced sequence.

## 2. Can \(U0\) break itself?

No.

Write \(\sigma=swap\). It is an automorphism of \(U0\). Moreover, every endomorphism \(f\) of \(U0\), meaning every map satisfying
\[
f\sigma=\sigma f,
\]
is either \(id\) or \(\sigma\). Both are invertible.

More generally, every parameter-free construction using only \(U0\) must be \(\sigma\)-equivariant. If such a construction uniquely selected an element \(c\), invariance would imply
\[
\sigma(c)=c,
\]
contradicting freeness. Offering both possible selections does not help: the resulting structure is still symmetric. Self-reference changes nothing if it is expressed in the same language; even the equation \(\sigma(x)=x\) merely has no solution.

Therefore an explicit admission is unavoidable. Its size depends on the goal:

- **Selection only:** admit one non-\(\sigma\)-invariant structure. The smallest static example is a distinguished pole. This breaks the symmetry but supplies no computation.
- **Advance/refuse only:** admit one asymmetric partial transition, \(q\mapsto p\), with no transition at \(p\). The transition itself defines its source and target; no separate \(0/1\) naming is needed.
- **A total, irreversible instruction on the same carrier:** admit a new noninvertible endofunction \(e:H\to H\). It cannot be an endomorphism of \(U0\).

The last admission can be written without naming a pole:
\[
e(\sigma(x))=e(x).
\]
Thus \(e\) identifies the two poles. Let \(p\) be its common value and \(q=\sigma(p)\). Then
\[
e(p)=e(q)=p,\qquad p\ne q .
\]
The two possible presentations are isomorphic, so there is no additional invariant “which pole?” label. Nevertheless, **admitting \(e\) is genuinely new structure**, not something derived from \(U0\). If all such admissions are forbidden, no instruction appears.

## 3. A minimal computational structure above \(U0\)

Take
\[
U1=(H,swap,e),
\]
with \(e\) as above. Its transition graph is simply
\[
q\longrightarrow p,\qquad p\longrightarrow p .
\]
This is a transition relation, not an ambient time axis.

Its computational roles are:

- **State:** an element \(x\in H\). Now \(p\) is internally definable as the unique fixed point of \(e\), and \(q\) as the unique nonfixed element. Thus \(q\) can be used as an internal starting state without an external selector.
- **Instruction:** apply \(e\). At \(q\), it advances and erases; at \(p\), it stays. Restricting the transition to \(q\) instead gives advance/refuse: \(q\) has a move and \(p\) has none.
- **Irreversible record/cost:** \(e\) is noninjective. Both possible predecessors, \(p\) and \(q\), have the same image. An inverse \(g\) satisfying \(g\circ e=id\) would require both
  \[
  g(p)=p\quad\text{and}\quad g(p)=q,
  \]
  which is impossible. The predecessor distinction is therefore unrecoverable, and \(p\) is absorbing.

This is a minimal reset/erase machine, not a programmable computer. Its minimality among total unary updates on \(H\) follows from the four-map classification: \(id\) and \(swap\) are invertible, leaving only the constant maps.

Finally, symmetry breaking is not strictly necessary for every instruction. One can instead add a new record element \(r\) and define
\[
E(a)=E(b)=r,\qquad E(r)=r .
\]
Both original poles are treated identically, and their swap remains an automorphism. No pole is selected, yet \(E\) is an irreversible erasure and \(r\) is its persistent record. This still requires admitting a noninvertible update.

So the precise conclusion is:

\[
\boxed{\text{\(U0\) supplies distinction and symmetry, but neither selection, direction, nor irreversibility.}}
\]

Selection requires new asymmetry; an irreversible instruction requires new partiality or noninvertibility. Neither is manufactured by \(U0\) itself.


# Integration plan for one computation monograph

The publication target is [From U0 to computation and its meaning](paper.md). Use its existing chapters to tell the whole argument. The first new quantum result to pursue is an equality between Omega's exact Fourier circuit and DeepMind's normalized quantum program. The editorial work is to account for every source claim, combine overlapping accounts of it, and leave exactly one tracked file named `paper.md` under `experiments/computation/`.

This plan starts at Omega revision `1d25e0c54c2da69c8f863c061ef705e0c9bd62cc`, manuscript v0.12. Chapters 1–16 already exist. The November plan's 676-row census remains a historical record. The DeepMind review used source inspection and a two-qubit arithmetic check. The cross-library Lean proofs are proposed work. AuthorityEffect is None. [Earlier plan](https://github.com/dbccpage/omega_codex/blob/1d25e0c54c2da69c8f863c061ef705e0c9bd62cc/experiments/computation/comp_merge_epic_plan.md) · [Edition history](paper_change_log.md)

## What to borrow from DeepMind

Use the core library on revision `489edc7039aa4cdded53724b39ea90e33d2c88b4`. Its package pins Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and Physlib `af04d60bcd7618af849ff511e0a19d77f709937e`. Both computation Lean packages in this experiment pin Lean 4.33.0. Put the proposed comparison in an isolated Lean 4.35 package at `experiments/computation/lean4/bridges/deepmind_qft/`. Build from that package’s directory with its own toolchain and lockfile. Start with the smallest Omega scalar and gate definitions the comparison needs. Record their source blobs, any porting edits, and a check against their original inputs and outputs. [Upstream manifest](https://github.com/google-deepmind/formal-quantum-computation/blob/489edc7039aa4cdded53724b39ea90e33d2c88b4/lake-manifest.json) · [Shared Omega computation toolchain](../lean4/lean-toolchain)

| Where it belongs | What the source supplies | What Omega must supply or try to break |
| --- | --- | --- |
| Ch. 7, CMP-024, Fourier synthesis | `QFT.val_qftUnitary` identifies the circuit with the complex Fourier matrix. `QFT.qftProg_correct` verifies the loop program for any final observable and two distinct classical variables. [Matrix proof](https://github.com/google-deepmind/formal-quantum-computation/blob/489edc7039aa4cdded53724b39ea90e33d2c88b4/QuantumComputation/Algorithms/QFT/States.lean#L367) · [Program theorem](https://github.com/google-deepmind/formal-quantum-computation/blob/489edc7039aa4cdded53724b39ea90e33d2c88b4/QuantumComputation/Algorithms/QFT/QFT.lean#L66) | Identify coefficients, normalization, basis indices, wire reversal, and the direction of composition. Start with the two-qubit target below. The fixed-basis approximation and the cost of generating its rotations are further CMP-024 obligations. [Local Fourier card](../dag/derivations/cmp-024.md) |
| Chs. 3–4 and 7, reversible Boolean gates and clean workspace | `realizesCleanSubroutine_jonesToffoli` implements Toffoli on three target wires with one distinct, initially clean ancilla. The specification quantifies over whole-register observables. The circuit count gives four `T` and zero primitive `TOFF` gates. [Subroutine theorem](https://github.com/google-deepmind/formal-quantum-computation/blob/489edc7039aa4cdded53724b39ea90e33d2c88b4/QuantumComputation/Circuits/Toffoli.lean#L1254) · [Ancilla contract](https://github.com/google-deepmind/formal-quantum-computation/blob/489edc7039aa4cdded53724b39ea90e33d2c88b4/QuantumComputation/QuantumHoareLogic/CleanAncilla.lean#L63) · [Gate counts](https://github.com/google-deepmind/formal-quantum-computation/blob/489edc7039aa4cdded53724b39ea90e33d2c88b4/QuantumComputation/Circuits/ResourceCounting.lean#L243) | Map the local eight-row Boolean permutation onto those target indices. Prove the ancilla returns clean and test coherent input. A circuit that copies a data bit into discarded workspace can preserve the classical table while destroying interference. Count measurement, reset and classical feedback separately when charging for execution. [Omega circuit bridge](../lean4/FromU0ToComputation/QuantumCircuitBridge.lean) |
| Chs. 5 and 7, CMP-013/023/025, search and cost | For a single marked target in dimension $2^n$, `wp_groverAlgo` gives the success probability after $K$ iterations. `expectedCost_groverAlgo_oracleCalls` gives input trace times $K$ for its oracle cost model. [Success](https://github.com/google-deepmind/formal-quantum-computation/blob/489edc7039aa4cdded53724b39ea90e33d2c88b4/QuantumComputation/Algorithms/Grover/Verification.lean#L132) · [Cost](https://github.com/google-deepmind/formal-quantum-computation/blob/489edc7039aa4cdded53724b39ea90e33d2c88b4/QuantumComputation/Algorithms/Grover/Cost.lean#L124) | Specialize to four items, one iteration, and each target. Compare with `grover_n4_one_step_all_targets` after dividing each target squared weight by the local total squared norm. From a trace-one input the success probability and oracle count both equal one. Vary the input trace to expose an unconditional “one call” reading of the expectation. State who supplies the oracle, then price its construction separately using the local tape example. [Oracle costs](../dag/derivations/oracle_costs.md) |
| Chs. 6–8, CMP-022/026/027, measurement, branches and stopping | `expect_wp` equates the expectation of the initial weakest precondition with the final observable's expectation under the interpreter. `expectedCost` weights each branch by surviving mass and takes a supremum over finite loop approximants. The Hadamard retry example proves losslessness and computes its expected cost. [Expectation](https://github.com/google-deepmind/formal-quantum-computation/blob/489edc7039aa4cdded53724b39ea90e33d2c88b4/QuantumComputation/QuantumHoareLogic/WP.lean#L457) · [Cost semantics](https://github.com/google-deepmind/formal-quantum-computation/blob/489edc7039aa4cdded53724b39ea90e33d2c88b4/QuantumComputation/QuantumHoareLogic/ResourceCounting.lean#L142) · [Retry example](https://github.com/google-deepmind/formal-quantum-computation/blob/489edc7039aa4cdded53724b39ea90e33d2c88b4/QuantumComputation/Algorithms/Hadamard/MeasureLoop.lean#L165) | Supply the store, register, measurement operators, stopping rule, and price for each counted operation. A fair one-qubit retry trial can still be running after any fixed deadline. With independent attempts and failure probability one half, the chance of still retrying after $t$ attempts is $2^{-t}$. A local warrant about a performed act would also need that party's view and allowed histories. A device comparison needs its preparations and measurements. [Device obligation](../dag/derivations/cmp-026.md) · [Continuation obligation](../dag/derivations/cmp-027.md) |

For external claims, use the proof in the core library or the comparator result for a specific submission. For example, on upstream `main` the parallel Grover specification contains `sorry` definitions, and the package suppresses those warnings for `QuantumComputationSpecs`. The separate `discoveries` revision `a88de8ff65d78af564b2373088ca369dc95f6547` documents the comparator and its per-challenge configuration. If a later chapter uses a discovered algorithm, record the challenge, solution revision, claimed parameter cells, denominator for averages, baseline, allowed axioms, and the result of the matching comparator. The initial Fourier bridge needs only the core. Credit Shirobokov et al. and retain attribution for reused material. Upstream designates software Apache-2.0 and other materials CC-BY 4.0. [Project and licensing](https://github.com/google-deepmind/formal-quantum-computation/blob/489edc7039aa4cdded53724b39ea90e33d2c88b4/README.md) · [Lake configuration](https://github.com/google-deepmind/formal-quantum-computation/blob/489edc7039aa4cdded53724b39ea90e33d2c88b4/lakefile.toml) · [Grover specification](https://github.com/google-deepmind/formal-quantum-computation/blob/489edc7039aa4cdded53724b39ea90e33d2c88b4/QuantumComputationSpecs/Algorithms/Grover.lean#L128) · [Discoveries and comparator commands](https://github.com/google-deepmind/formal-quantum-computation/blob/a88de8ff65d78af564b2373088ca369dc95f6547/QuantumComputationDiscoveries/README.md) · [Authors' paper](https://arxiv.org/abs/2611.09822v3)

## First proof to attempt

Omega already credits this exact upstream QFT as a blueprint. The checked-in `CyclotomicQFT.lean` has SHA-256 `696c2218c8377be4221976f2fb9e87d5e28fd223cedc7c76e938ae4685ac29c6`. It contains `qft2_circuit_eq_dft`, with explicit gates. The larger source recorded in the intake has SHA-256 `03df2e456cf215daa607db7e925cc1dea3c49f29726d444aac07d928d256991d`. The all-width generated-circuit declaration `qftCircuit_eq_dft_Z2Pow` belongs to that edition. Recover and check those bytes before citing that declaration as an input to a new proof. [Checked-in source](../lean4/FromU0ToComputation/CyclotomicQFT.lean) · [Edition comparison](../dag/derivations/computation_package_versions.md) · [Source hashes](../dag/derivations/computation_package_versions.json)

For width two, fix the integer order $0,1,2,3$ on both bases. Write `embed(a,b) = a + i*b` for the map from Omega's Gaussian integers to the complex numbers. For all four row and column indices the proposed theorem is

```text
embed(Omega.qft2Circuit[j,k]) / 2 = (DeepMind.qftUnitary 2)[j,k]
```

The names in this display identify the two sources. The proof should rewrite by their two matrix theorems and use the scalar map to identify the four powers of $i$. Then use the program theorem to transport a named observable with distinct loop variables. DeepMind numbers wire zero as least significant and applies reversal first. Omega's two-qubit circuit applies it last and traverses the Hadamards in the opposite order. Applying the same ordered gate list to both hosts would miss the convention the bridge must explain. [Upstream order and matrix](https://github.com/google-deepmind/formal-quantum-computation/blob/489edc7039aa4cdded53724b39ea90e33d2c88b4/QuantumComputation/Algorithms/QFT/Operators.lean#L123) · [Local gate and encoding review](../dag/derivations/qft_encoding.md)

A finite check for this review applied both gate lists to each basis vector, using Gaussian-integer entries and one final factor of $1/2$ for the two Hadamards. In time order the lists were `H1, controlled-S, H0, SWAP` and `SWAP, H0, controlled-S, H1`. Both gave the numerator $i^{jk}$ in all 16 entries. The last column uses input $|1⟩$ and the projector onto its intended Fourier output. Exact arithmetic gives a different probability for each variant.

| Operation on the local circuit | Numerator at (1,1) | Entries differing from the Fourier matrix | Fourier-output projector |
| --- | --- | ---: | ---: |
| As supplied | $i$ | 0 of 16 | 1 |
| Omit the reversal | $-1$ | 6 of 16 | 1/4 |
| Omit the controlled phase | $1$ | 4 of 16 | 1/2 |
| Conjugate the controlled phase | $-i$ | 4 of 16 | 0 |

Every column of every variant still has four basis probabilities of $1/4$. The follow-up receipt should include the Lean statement, exact toolchain and imports, per-theorem `#print axioms`, and a negative test that fails on a phase or wire-order error. For $n\ge 1$, the proposed extension sends the formal root to `exp(2πi/2^n)`, verifies the defining relation and the operations used, and divides the unnormalized matrix by $\sqrt{2^n}$. Keep synthesis into a fixed finite gate set, its precision budget and generation cost as a subsequent task. A new quantum program begins on supplied Hilbert space, gates, state and readout. The manuscript still owes the terms that connect those to a witnessed occurrence at U0.

### Same preparation and observable

At width two, name a shared computational basis `Fin 4`, the identification with upstream `Fin (2^2)`, and an initial classical store. For the first test choose `Var := Bool`, `x := false` and `y := true` to discharge the loop-variable inequality. Supply one density matrix $ρ$ on that basis (positive, trace one) and one binary effect $A$ ($0 ≤ A ≤ I$). Let $U_Ω$ be the entrywise complex embedding of the local circuit divided by two, and $U_D$ the upstream unitary. Prove the 16-entry equality first. Substitution then gives $U_Ω^† A U_Ω = U_D^† A U_D$ and the same expectation on the **same** $ρ$. As a control, replacing $U_Ω$ by $-U_Ω$ preserves every such expectation while changing its entries. The entrywise theorem fixes the chosen phase convention. For the constant postcondition, instantiate `wp_qftProgGen_const`, the equality used to prove `qftProg_correct`. Apply `expect_wp` to the initial classical–quantum state supported at the chosen store with quantum block $ρ$. This identifies the matrix expectation with the program’s final expectation. State the restriction to the two quantum wires and how the store is initialized. If the observable is allowed to inspect the final classical store, its initialization and output values need a separate statement. [Upstream program proof](https://github.com/google-deepmind/formal-quantum-computation/blob/489edc7039aa4cdded53724b39ea90e33d2c88b4/QuantumComputation/Algorithms/QFT/QFT.lean#L66) · [Exact weakest precondition](https://github.com/google-deepmind/formal-quantum-computation/blob/489edc7039aa4cdded53724b39ea90e33d2c88b4/QuantumComputation/Algorithms/QFT/Verification.lean#L197) · [Expectation semantics](https://github.com/google-deepmind/formal-quantum-computation/blob/489edc7039aa4cdded53724b39ea90e33d2c88b4/QuantumComputation/QuantumHoareLogic/WP.lean#L457)

Use $|1⟩$ and the projector onto $f_1=(1,i,-1,-i)/2$ as a regression. The intended circuit gives probability one. Reversing the phase yields the conjugate Fourier column, orthogonal to $f_1$, and gives zero. A computational-basis detector alone gives $1/4$ in both cases. Check the scalar normalization by evaluating the identity effect on this trace-one input. Record the incorrect-order and missing-phase entry counts above as further controls. One focused 4.33 check must bind the extracted local declaration to its source, and a separate 4.35 check must replay the entrywise bridge and its observable corollary with the pinned dependencies. The deliverable is the two-qubit result. A positive-width theorem has the separate source and normalization obligations above.

## Consolidate the directories

Use the root `paper.md`, `paper_claim_ledger.md`, and `paper_change_log.md` as the single editorial home. Its chapters and §12 evidence guide can carry an encyclopedia’s contents. Keep the top level stable for readers. The current file move puts the 94 intake files and 10 companion sources under [docs](../docs/), preserves the PFP and reader subtrees there, and places the 13 companion evidence files in [docs/evidence](../docs/evidence/) and two packets in [docs/packets](../docs/packets/). Frozen manifests retain their original path strings and hashes. The existing top-level `sources/` still holds the separately curated comparison corpus. The following merges are the next reviewable steps.

| Merge | What moves and what must pass before retiring the old path |
| --- | --- |
| Python into [code](../code/) | All three remaining companion files are loaders. The monograph checker, signed-tensor replay and signed-tensor test already delegate to the root implementations. Inventory consumers of the old command and test-discovery paths, retarget the live links, replay checker output, the receipt and test discovery from the canonical commands, and verify the results against the preceding edition. Retire the three loaders in the same change as their last callers. Historical source hashes still resolve at the pinned revision. |
| Lean into [lean](../lean4/) | Move the companion aggregator and its nine modules while preserving the `FromU0ToComputation.*` import names. The root Lake file already lists the aggregator and eight of the nine module names in `PinnedComputation` from `.lake/pinned`. `SignedTensorReframing` is the ninth module in the companion. Compare the overlapping inputs module by module, especially the two Fourier editions. Give active sources one library owner. Isolate any genuinely different historical dependency under an explicit package boundary or retain its original receipt. Before removing the companion Lake files, run the two current entry targets, their importers, and the package-version checker against their intended editions. Test from a clean, prepared source layout so a cached module cannot select the wrong edition. The separate upstream 4.35 bridge has its own lockfile. |
| Manuscript, ledger and history into the root trio | Merge the text, counterexamples, and terms by chapter. The root ledger must preserve every original claim ID, its original statement/status and source edition, plus its live destination or documented historical disposition. Merge the dated change-log entries in chronological order with their source edition and anchors. Update package gates, source references, and generated registers together. Preserve old bytes through revision-pinned links. Retire companion copies only after checking ID and history coverage, cited anchors, and exactly one live manuscript, ledger, and log. Apply the same inventory to the existing WDE companion before declaring the experiment a single book. |

## Finish the book

On the pinned Omega tree, the file register has **777 distinct paths**, exactly the tracked paths in its two configured roots. All 777 are now under `experiments/computation/`. Of these, 89 carry `needs_review`. The support map has **103 rows naming 11 distinct register paths**. It was designed as a seed for the vision ledger. A register entry alone gives no chapter-level evidence, and several declarations can use one file. The root is already the sole live manuscript, alongside two historical files also named `paper.md`. [File register](https://github.com/dbccpage/omega_codex/blob/1d25e0c54c2da69c8f863c061ef705e0c9bd62cc/experiments/computation/monograph_disposition.jsonl) · [Support seed](https://github.com/dbccpage/omega_codex/blob/1d25e0c54c2da69c8f863c061ef705e0c9bd62cc/experiments/computation/monograph_support.jsonl) · [Live manuscript, §§11–16](https://github.com/dbccpage/omega_codex/blob/1d25e0c54c2da69c8f863c061ef705e0c9bd62cc/experiments/computation/paper.md#11-the-node-table)

| Tracked files on this edition | Destination and completion test |
| --- | --- |
| Root 22, `dag/` 208 | Use §§1–2 for the research question and §§3–10 for the argument. Keep the 32-node table in §11. Route the review, proof notes, graph cards and inventories to the statement they support, or give their historical or navigational role in §12. |
| `from_u0_to_computation/` 45, `witnessed_difference_erasure/` 18 | Map all 41 `U0C` and 42 `WDE` ledger rows to a root claim and anchor, or give a precise reason for retaining the row as historical evidence. Route naming, rewriting and interpreter terms to §§3–4, erasure, complexity, counting and boundary readout to §§5–6, and the circuit results to §7. Preserve countermodels and the original statuses. [U0C ledger](from_u0_to_computation_paper_claim_ledger.md) · [WDE ledger](witnessed_difference_erasure_paper_claim_ledger.md) |
| `lean/` 99, `rust/` 92, `code/` 144, `e2e_reframing_suite/` 11 | For each result used in the argument, attach the actual declaration or test, applicable input range, package and receipt. Keep alternate implementations and failure cases reachable. Classify harnesses, fixtures and plumbing by their role. |
| `intake/` 94, `sources/` 40, `sat_solver/` 4 | Bind external comparisons to the named problem, version, benchmark and measurement. Route PFP and definition drafts to §2 and the relevant discussion as attributed wording. Route the SAT timings to the cost discussion with their instance family. Preserve the reader's path to original PDFs and receipts. |

1. **Make a claim-to-chapter crosswalk.** Start with the review's existing evidence index and the two companion ledgers. For each substantive passage record its source ID, revision and anchor, terms, counterexample or limit, root destination and disposition. For a shared result, use one root explanation and retain both sources. In particular, the irreflexive-edge theorem requires a supplied edge and irreflexivity. It cannot carry the stronger reading of a bare `<>` in a historical summary. Preserve `OWE-05` and `OWE-51` and the distinction between a scoped erasure theorem and ordinary P versus NP. [Evidence index](../COMPUTATION_EVIDENCE_INDEX.md) · [Occurrence card](../dag/derivations/cmp-001.md) · [Witnessed edge](../dag/derivations/cmp-002.md)
2. **Fold the substantive material into the existing chapters.** Work from the 83 companion claims and the seven named chapter sources, then inspect the 89 flagged register entries. Give each chapter source a disposition by passage. Give each other tracked file a chapter or appendix use, evidence consumer, or reason for exclusion. Reconcile these decisions in the register's generation rules or their reviewed input so regeneration preserves them. Extend the support checker beyond its current vision-ledger schema for additional sources. Keep the historical support seed reproducible. Fold the short evidence updates in §§13–16 into their subject chapters or the §12 guide while retaining resolvable anchors. The root ledger records the live claim wording. The root change log records each integration slice. The local graph continues to show 32 open obligations unless their full statements undergo separate review.
3. **Integrate quantum results in order.** First establish the two-qubit matrix bridge above. Attach the shared-state/effect corollary and a phase-sensitive control and use four-item Grover as the first costed program. Take the clean-Toffoli and retry-loop examples as separate, later slices, each with the counterexample in the borrowing table. Then attempt the positive-width Fourier theorem on the recovered scalar source. For each Lean result run a focused target on its owning toolchain and check that its dependencies exclude `sorryAx` and any undeclared assumptions. File the corresponding evidence under `experiments/computation/` and present each accepted result once in §7, with cost and device limits referred back to §§5 and 8. Chapters 9–10 retain the existing open questions, including the missing human comparison for ASI. The foundational definition and its reserved questions keep the author's recorded decision status.
4. **Retire companion publication paths after the fold.** Keep the old editions available through exact Git revision links, including their paper, ledger, and change log as one historical set. Point live references to root anchors. Replace package checks that open the old living names with checks against the pinned edition or the new crosswalk, keeping existing byte and evidence checks. Take one missing ID, a duplicated root ID, a dropped log entry, and a second nested `paper.md` as rejection cases. [Companion checker](../code/check_computation_monograph.py) · [Disposition checker](../code/monograph_disposition.py)
5. **Close the editorial work against the actual tree.** Require the tracked basenames to yield exactly `experiments/computation/paper.md`. Verify the live ledger bijection, historical ID coverage, file-register set equality, support targets, archive digests, and links. Every flagged file needs a reviewed disposition, and every substantive live claim needs a source and limit. A code file can serve as a witness without becoming prose. Run the existing live-manuscript, disposition, support and companion checks, and the focused Lean targets for any new bridge. Recount at the delivery revision and publish the actual coverage and remaining mathematical obligations in the root ledger and change log. [Live checker](https://github.com/dbccpage/omega_codex/blob/1d25e0c54c2da69c8f863c061ef705e0c9bd62cc/experiments/computation/code/check_live_manuscript.py) · [Support checker](https://github.com/dbccpage/omega_codex/blob/1d25e0c54c2da69c8f863c061ef705e0c9bd62cc/experiments/computation/code/monograph_support.py)

For the final edition, run these existing checks from the repository root after updating their inputs. Exercise the companion checker on the pinned edition as well as the root checks. One extra `paper.md`, a missing companion ID, a missing evidence path, or an edited archived byte must each make the relevant check fail.

```powershell
py -3.12 -B experiments/computation/code/check_live_manuscript.py
py -3.12 -B experiments/computation/code/monograph_disposition.py check
py -3.12 -B experiments/computation/code/monograph_support.py check
git ls-files -- experiments/computation | Where-Object { ($_ -split '/')[-1] -ieq 'paper.md' }
```

<div align="center">

# Computation in the Finite Models: Proofs of the Formalized Results

**Author:** Jeremy H. Carroll

**Date:** 2026-10-26

**License:** Creative Commons Attribution 4.0 International (CC-BY-4.0)

</div>

## Introduction

This note gives written proofs of the COMPUTATION-stage results that the derivation DAG
(`dag/derivation_dag.json`) records as proved in Lean. Each section states one result, proves
it, and names the Lean declarations that check it. The DAG identifier is on the line beginning
*DAG node*.

There are three groups. Section 1 shows that word rewriting over admitted marks simulates Turing
machines, so that reachability questions in the Genesis-style rewriting regimes are undecidable
in general and decidable under a length bound. Section 2 treats simple models of the viability
of fault-tolerant quantum computation: a repair queue, concatenated error recurrences, and the
contraction of distances under depolarizing noise. Section 3 treats the authorization models:
when a report or a terminal verdict can decide a validity predicate. Many results in Section 3
are about two- or four-element fixtures, and their proofs are evaluations; they are included
because the DAG records them, and the point is which hypothesis fails in each fixture.

Results that rest on Mathlib's computability library (Kleene's universal function, the
TM2→TM1→TM0 compilers, the undecidability of the halting problem) are cited as such; the proofs
here say how they are combined.

## 1. Rewriting over marks and Turing machines

### 1.0 Words and rules

A *rule* is a pair of words $(l,r)$ over an alphabet of marks. A *step* $w\to w'$ replaces an
occurrence of $l$ by $r$: $w=u\,l\,v$ and $w'=u\,r\,v$. *Reach* is the reflexive–transitive
closure, and a word is *irreducible* if no step applies to it. A *bounded* step also requires
both words to have length at most $L$, and *bounded reach* is the closure of bounded steps.

### 1.1 A separated alphabet of any size

DAG node: `COMP-C1-CANONICAL-SEPARATED-ALPHABET`

**Proposition.** Say that data $i,j$ are *unarily separated* in a regime if some unary form has an
instance at exactly one of $i,j$. For $n\ge1$, in the regime with $n$ data, $n-1$ unary forms and the
instances $(i,[i])$ for $i<n-1$, every two distinct data are unarily separated. Two data with no
forms are not.

*Proof.* For $i\neq j$ at most one of them equals $n-1$; if $i<n-1$ then form $i$ has the
instance $(i,[i])$ and not $(i,[j])$, and symmetrically. With no forms there is nothing to
separate by. Unary separation is a finite search over forms and instances, hence decidable.
$\square$

So $n$ marks can be admitted and told apart at the cost of $n-1$ forms and $n-1$ instances.

Lean: `fm/lean/Studies/GenesisComputation.lean::canonicalRegime_pairwise`,
`fm/lean/Studies/GenesisComputation.lean::two_marks_without_forms_collapsed`,
`fm/lean/Studies/GenesisComputation.lean::unarySep_iff`,
`fm/lean/Studies/GenesisComputation.lean::pairwiseSeparated_iff`.

### 1.2 Renaming letters commutes with rewriting

DAG node: `COMP-C2-LETTER-RENAME-COMMUTES`

**Proposition.** For a letter map $f$, a step $w\to w'$ under rules $R$ gives a step
$f(w)\to f(w')$ under the image rules $f(R)$, and so for reach. If $f$ is injective, every step
from $f(w)$ under $f(R)$ is the image of a step from $w$, and a reach from $f(w)$ to $f(w')$ comes
from a reach from $w$ to $w'$.

*Proof.* $f$ acts letter by letter, so $f(u\,l\,v)=f(u)f(l)f(v)$. Conversely, if
$f(w)=u'\,f(l)\,v'$ then, cutting $w$ at the positions $|u'|$ and $|u'|+|l|$, $w=u\,l_0\,v$ with
$f(u)=u'$, $f(l_0)=f(l)$ and $f(v)=v'$; injectivity of $f$ on letters gives $l_0=l$, and the
result of the step is $f(u\,r\,v)$. Induct along the reach. $\square$

Lean: `fm/lean/Studies/GenesisComputation.lean::Step.map`, `fm/lean/Studies/GenesisComputation.lean::Reach.map`,
`fm/lean/Studies/GenesisComputation.lean::Reach.of_map`,
`fm/lean/Studies/GenesisComputation.lean::Step.exists_of_map`,
`fm/lean/Studies/GenesisComputation.lean::Reach.exists_of_map`.

### 1.3 One-hole contexts are word contexts

DAG node: `COMP-C2-ONE-HOLE-CONTEXTS`

**Proposition.** A Genesis context (a tuple of slots, each a hole or a letter) has exactly one
hole if and only if it is $u\,\square\,v$ for letter lists $u,v$, and $u,v$ are then unique.
Plugging $d$ into it gives $u\,d\,v$. So the one-hole contexts of arity $a$ are the pairs $(u,v)$
with $|u|+|v|=a-1$, for $a\ge1$; there are none at arity zero.

*Proof.* Cut the tuple at its unique hole. Two such decompositions of one tuple have the hole at
the same position, so the prefixes and suffixes agree. Plugging replaces the hole. $\square$

Lean: `fm/lean/Studies/GenesisComputation.lean::oneHole_iff_split`,
`fm/lean/Studies/GenesisComputation.lean::ofSplit_injective`,
`fm/lean/Studies/GenesisComputation.lean::plug1_ofSplit`,
`fm/lean/Studies/GenesisComputation.lean::holes_ofSplit`,
`fm/lean/Studies/GenesisComputation.lean::plug1_ofSplit_eq_plug`.

### 1.4 Bounded reach is decidable, and the three-valued verdict is sound

DAG nodes: `COMP-C3-BOUNDED-REACH-DECIDABLE` `COMP-C3-VERDICT-SOUND`

**Proposition.** Fix $k$ marks, a finite rule list and a bound $L\ge|a|$.

1. There are $\sum_{i=0}^{L}k^i$ words of length at most $L$, and the bounded successors of a
   word are computed from the rule list.
2. Bounded reach from $a$ is decided by iterating the successor map at most that many times.
3. Define the verdict on $(a,b)$: *reachable* if $b$ is in the bounded reach set of $a$;
   otherwise *unreachable* if the set is *closed* (no step from it leaves length $L$); otherwise
   *bound exceeded*. Then *reachable* implies reach, *unreachable* implies no reach at any
   length, and *bound exceeded* comes with a word of the set and a step from it to a word longer
   than $L$.
4. Every reach is a bounded reach for some bound.

*Proof.* (1) Count words by length. For each occurrence of a left side in $w$ there is one
successor. (2) Let $U$ be the finite set of words of length $\le L$; it is closed under bounded
successors. The sets $S_0=\{a\}$, $S_{m+1}=S_m\cup\mathrm{succ}(S_m)$ increase inside $U$, so they
are constant from $m=|U|$ on, and their union is the reach set. (3) A bounded reach is a reach.
If the set is closed, induction along any reach shows that it never leaves the set, so a word
outside it is not reachable. If it is not closed, the failure of closure is the witness. (4) Take
$L$ the largest length along the path. $\square$

Lean: `fm/lean/Studies/GenesisComputation.lean::reachB_iff`,
`fm/lean/Studies/GenesisComputation.lean::decideReachB_iff`,
`fm/lean/Studies/GenesisComputation.lean::card_wordsLE`,
`fm/lean/Studies/GenesisComputation.lean::mem_succList`,
`fm/lean/Studies/GenesisComputation.lean::reachSet_card_le`,
`fm/lean/Studies/GenesisComputation.lean::rtg_iff_mem_reachN_card`,
`fm/lean/Studies/GenesisComputation.lean::verdict_reachable_sound`,
`fm/lean/Studies/GenesisComputation.lean::verdict_unreachable_sound`,
`fm/lean/Studies/GenesisComputation.lean::verdict_boundExceeded_witness`,
`fm/lean/Studies/GenesisComputation.lean::closed_reach`,
`fm/lean/Studies/GenesisComputation.lean::reach_iff_reachB_of_closed`,
`fm/lean/Studies/GenesisComputation.lean::Reach.exists_bound`,
`fm/lean/Studies/GenesisComputation.lean::ReachB.reach`.

### 1.5 A machine that needs unboundedly many blanks

DAG node: `COMP-C3-RUNNER-NEEDS-BLANKS`

**Proposition.** If a regime reaches words of every length from $a$, its reach set is closed at
no bound $L\ge|a|$. At any such bound the verdict of §1.4 is *reachable* for a target in the
bounded reach set, and *bound exceeded* otherwise; it never reports *unreachable*. The one-state
machine that moves right forever is such a regime under the encoding of §1.6.

*Proof.* A closed set at bound $L$ contains every reachable word (§1.4), so all reachable words
would have length $\le L$. For the runner, each step at the right end applies the rule that
inserts a blank before the end marker, so the word grows by one at each such step. $\square$

So a finite bound cannot certify the absence of every as-yet unreached target for this runner.
Each reachable target is found at some finite bound; covering the whole run requires unbounded
blank supply and bounds.

Lean: `fm/lean/Studies/GenesisCompTM.lean::runner_unbounded`, `fm/lean/Studies/GenesisCompTM.lean::runner_step`,
`fm/lean/Studies/GenesisCompTM.lean::runner_not_closed`,
`fm/lean/Studies/GenesisCompTM.lean::runner_unboundedSupply`,
`fm/lean/Studies/GenesisComputation.lean::not_closed_of_unbounded`,
`fm/lean/Studies/GenesisComputation.lean::closed_bounds_reach`.

### 1.6 Rewriting simulates TM0 machines

DAG nodes: `COMP-C5-TM0-STEP-SIMULATION` `COMP-C5-CLOSURES-HALTING` `COMP-C5-MARK-BUDGET-RULE-LIST`

**Proposition.** Let $M$ be a Mathlib TM0 machine with tape alphabet $\Gamma$ (blank $\flat$)
and states $\Lambda$. Use the marks $\Gamma\sqcup\Lambda\sqcup\{\vdash,\dashv\}$, and write a
configuration with state $q$, head symbol $a$, left cells $u$ and right cells $v$ (each
determined up to trailing blanks) as $\vdash\,u^{\mathrm{rev}}\,q\,a\,v\,\dashv$. The rules are,
for each transition $M(q,a)=(q',s)$:

| $s$ | rule |
|---|---|
| write $b$ | $q\,a\to q'\,b$ |
| move right | $q\,a\,c\to a\,q'\,c$, and $q\,a\dashv\ \to a\,q'\,\flat\dashv$ |
| move left | $c\,q\,a\to q'\,c\,a$, and $\vdash q\,a\to\ \vdash q'\,\flat\,a$ |

Then:

1. every configuration has a word, and a word represents at most one configuration;
2. if $M$ steps from $c$ to $c'$ and $w$ represents $c$, some step $w\to w'$ has $w'$ representing
   $c'$; and every step from a word representing $c$ is of this kind;
3. the same holds for reach, and $M$ halts from $c$ if and only if some word reachable from a word
   representing $c$ is irreducible;
4. there are $|\Gamma|+|\Lambda|+2$ marks, and for finite $\Gamma,\Lambda$ the rules form a finite
   list, to which §1.4 applies.

*Proof.* (1) Existence is the displayed word. A represented word has exactly one state mark, so
the position of $q$ is determined, and with it $u$, $a$ and $v$ up to trailing blanks, which is
the identity of a Mathlib tape. (2) Every left side contains the state mark, so a step rewrites at
the state mark; the symbol after it is $a$, and determinism of $M$ fixes the transition. Each
transition has a rule that applies: a right move has a cell or $\dashv$ after $a$, and a left move
has a cell or $\vdash$ before $q$. Reading off the result gives the next configuration, with a
blank inserted where the head moves past an end. (3) Induct along the run. A word representing $c$
is irreducible exactly when no rule applies, which by (2) is exactly when $M(q,a)$ is undefined,
which is halting. (4) Count the four kinds of marks; there are finitely many triples
$(q,a,c)$. $\square$

Lean: `fm/lean/Studies/GenesisCompTM.lean::step_fwd`, `fm/lean/Studies/GenesisCompTM.lean::step_bwd`,
`fm/lean/Studies/GenesisCompTM.lean::rep_exists`, `fm/lean/Studies/GenesisCompTM.lean::rep_unique`,
`fm/lean/Studies/GenesisCompTM.lean::Rules`, `fm/lean/Studies/GenesisCompTM.lean::cfgWord`,
`fm/lean/Studies/GenesisCompTM.lean::split_st`, `fm/lean/Studies/GenesisCompTM.lean::reaches_fwd`,
`fm/lean/Studies/GenesisCompTM.lean::reach_bwd`, `fm/lean/Studies/GenesisCompTM.lean::halts_iff`,
`fm/lean/Studies/GenesisCompTM.lean::Halts`, `fm/lean/Studies/GenesisCompTM.lean::Irreducible`,
`fm/lean/Studies/GenesisCompTM.lean::card_sym`, `fm/lean/Studies/GenesisCompTM.lean::ruleList`,
`fm/lean/Studies/GenesisCompTM.lean::mem_ruleList`, `fm/lean/Studies/GenesisCompTM.lean::reach_ruleList_iff`.

### 1.7 One machine for every program, with finitely many marks

DAG nodes: `COMP-C6-EVAL-HAS-A-CODE` `COMP-C6-TM2-OUTPUT-FORM` `COMP-C6-TM0-HALTING-EQUIVALENCE` `COMP-C6-FINITE-MARKS`

**Proposition.**

1. There is a fixed code $u$ with $\mathrm{eval}\,u\,\langle\ulcorner c\urcorner,n\rangle=\mathrm{eval}\,c\,n$
   for all codes $c$ and inputs $n$, and a fixed `ToPartrec` code computing the same function of
   one number.
2. The fixed TM2 machine compiled from that code, started on the paired input, halts with output
   $\mathrm{eval}\,c\,n$ exactly when the value is defined.
3. The TM0 machine $M_0$ obtained by compiling further to TM1 and TM0 halts from the explicit
   initial configuration on $\langle\ulcorner c\urcorner,n\rangle$ if and only if
   $\mathrm{eval}\,c\,n$ is defined.
4. Every word reachable from a start word of the rewriting regime of $M_0$ uses marks from one
   finite set: the two end markers, the $1250$ tape marks, and the state marks of a finite set
   closed under the machine's steps.

*Proof.* (1) The map $(c,n)\mapsto\mathrm{eval}\,c\,n$ is partial recursive (Kleene's universal
function, in Mathlib), so it has a code; composing with the unpairing gives a function of one
number, which Mathlib's `ToPartrec` translation also computes. (2) is Mathlib's correctness
theorem for the `PartrecToTM2` compiler applied to that code. (3) The TM2→TM1 and TM1→TM0
compilers preserve the domain of evaluation from corresponding configurations, and the initial
configurations correspond. (4) The TM1 tape alphabet is $\mathrm{Bool}\times(K\to
\mathrm{Option}\,\Gamma')$ with $|K|=|\Gamma'|=4$, which has $2\cdot5^4=1250$ elements. Mathlib's
support lemmas give a finite set of states that contains the initial state and is closed under
steps. By §1.6(2) every reachable word represents a configuration reachable by $M_0$, so its marks
lie in this set. $\square$

So a single finite alphabet of marks, admitted and separated as in §1.1, carries a universal
computation.

Lean: `fm/lean/Studies/GenesisCompUniv.lean::univFun_partrec`, `fm/lean/Studies/GenesisCompUniv.lean::universal_code`,
`fm/lean/Studies/GenesisCompUniv.lean::univCode_exists`, `fm/lean/Studies/GenesisCompUniv.lean::univCode_eval`,
`fm/lean/Studies/GenesisCompUniv.lean::tm2_computes_eval`, `fm/lean/Studies/GenesisCompUniv.lean::dom_chain`,
`fm/lean/Studies/GenesisCompUniv.lean::halts_iff_dom`, `fm/lean/Studies/GenesisCompUniv.lean::halts_iff_eval_dom`,
`fm/lean/Studies/GenesisCompUniv.lean::trCfg_init_gen`, `fm/lean/Studies/GenesisCompUniv.lean::initCfg0`,
`fm/lean/Studies/GenesisCompUniv.lean::used_marks_finite`,
`fm/lean/Studies/GenesisCompUniv.lean::used_state_marks_finite`, `fm/lean/Studies/GenesisCompUniv.lean::card_G1`,
`fm/lean/Studies/GenesisCompUniv.lean::step_closed`, `fm/lean/Studies/GenesisCompUniv.lean::init_mem`,
`fm/lean/Studies/GenesisCompUniv.lean::markSet`.

### 1.8 Halting and normal-form reach are undecidable

DAG nodes: `COMP-C7-MACHINE-HALTING-UNDECIDABLE` `COMP-C7-NF-REACH-UNDECIDABLE`

**Proposition.** For each $n$, the predicate "$M_0$ halts from the initial configuration on
$\langle\ulcorner c\urcorner,n\rangle$" is not a computable predicate of $c$. For the fixed rules
of $M_0$ and its start words, "the start word reaches an irreducible word" is not computable, as
a predicate of the code $c$ or of the number input.

*Proof.* By §1.7(3) the first predicate is "$\mathrm{eval}\,c\,n$ is defined", which is not
computable (the halting problem, in Mathlib). The start word represents the initial
configuration, so by §1.6(3) the second predicate equals the first. As a predicate of the number
$x$ it is "$u$ halts on $x$"; if that were computable, composing with the computable map
$c\mapsto\langle\ulcorner c\urcorner,n\rangle$ would decide the first. $\square$

Lean: `fm/lean/Studies/GenesisCompUniv.lean::halting_not_computable`,
`fm/lean/Studies/GenesisCompUniv.lean::reach_irreducible_iff`,
`fm/lean/Studies/GenesisCompUniv.lean::reach_irreducible_not_computable`,
`fm/lean/Studies/GenesisCompUniv.lean::nfReach_iff`, `fm/lean/Studies/GenesisCompUniv.lean::nfReach_not_computable`,
`fm/lean/Studies/GenesisCompUniv.lean::startWord_rep`.

### 1.9 Two marks suffice for coding

DAG node: `COMP-C8-BINARY-CODING`

**Proposition.** For a finite alphabet $\alpha$, code each letter by its index in
$w=\lceil\log_2|\alpha|\rceil+1$ binary digits when $|\alpha|\ge1$ (choose $w=1$ for the empty alphabet), and a word by concatenating the codes. This is an
injective monoid homomorphism with an explicit decoder, and the same holds with the two separated
marks as the binary digits.

*Proof.* Indices are below $2^w$, so the $w$-digit representation is injective. The code of a
concatenation is the concatenation of codes by definition. The decoder cuts the input into blocks
of $w$ and reads each one, which inverts the encoder; a map with a left inverse is injective.
Replacing $0,1$ by two marks is a letter bijection (§1.2). $\square$

Lean: `fm/lean/Studies/GenesisComputation.lean::decode_encode`,
`fm/lean/Studies/GenesisComputation.lean::encodeWord_injective`,
`fm/lean/Studies/GenesisComputation.lean::encodeMarks_injective`,
`fm/lean/Studies/GenesisComputation.lean::encodeMarks_append`,
`fm/lean/Studies/GenesisComputation.lean::decodeMarks_encodeMarks`,
`fm/lean/Studies/GenesisComputation.lean::bits_injective`.

### 1.10 Admission is uncapped and supply drives growth

DAG nodes: `COMP-C4-STEPE-UNCAPPED` `COMP-C4-SUPPLY-GROWTH`

**Proposition.** In the event semantics, $k$ datum admissions raise the number of data by $k$,
so every natural number of data is reached from the empty regime, and no event lowers it. For natural-valued sequences, if $s_{n+1}=s_n-d_n+b_n$ with
$d_n\le s_n$ and $d_n<b_n$ for every $n$, then $s_n\ge s_0+n$.

*Proof.* An admission adds one datum and every other event leaves the count. For the recurrence,
$d_n\le s_n$ makes the subtraction exact, so $s_{n+1}=s_n+(b_n-d_n)\ge s_n+1$. $\square$

The births $b_n$ are an input of the recurrence; nothing here produces them.

Lean: `fm/lean/Studies/GenesisComputation.lean::replay_admitDatum_replicate`,
`fm/lean/Studies/GenesisComputation.lean::genesis_unbounded_admission`,
`fm/lean/Studies/GenesisComputation.lean::stepE_data_mono`, `fm/lean/Studies/GenesisComputation.lean::stepE`,
`fm/lean/Studies/GenesisComputation.lean::supply_growth`.

### 1.11 Executed-transition cost on the multi-tape TM0 model

The machine has a Boolean-word input/output tape, finitely many supplied work
tapes and a clocked run. Its program data give a halting budget and clean
output for every input. The measured cost in the model is the number of steps
executed before halting. The pairing and length-guard machines in
`multiTapePairTransport` provide the implementation required by the abstract
transport result of DER-191.

For supplied polynomial programs f and g with g(f(x)) = x, set L′(w) iff
L(g(w)). `multiTape_p_transport` and `multiTape_np_transport` give
the respective membership equivalences. `multiTape_np_preimage` needs
only a supplied polynomial map for its one-way implication. The Rust check
exercises the named finite cases.

The exhibited clock program terminates with an empty output. Lean gives the
lower bound 2^|x| on its executed transition count and uses that bound to
exclude this program from `PolyProg`. The bound is on an implementation
with a specified cost. The open output theorem for the specific compiled
interpreter is [OWE-57](../../atlas/atlas_claim_ledger.md#owe-57), and the general cost-model bridge
is still tracked under [OWE-54](../../atlas/atlas_claim_ledger.md#owe-54).
[DER-191 abstract transport](../../dag/derivations/29_computation/der_191_poly_time_classes.md) · [Multi-tape Lean definitions](../../lean4/OmegaCodex/WitnessedPackageComposition.lean#L8324) · [Clock theorem](../../lean4/OmegaCodex/WitnessedPackageComposition.lean#L8642) · [Rust check](../../code/rust/checks/checks_g08/tests/test_tm0_cost_model.rs#L1830)

### 1.12 Restricting a finite machine to a closed carrier

Give the smaller machine its own action and readout. If its inclusion
commutes with every labelled action and preserves readout, induction on the
word gives the same execution under inclusion. The theorem
`closedSubcarrier_shrink_behavioralEq_iff` identifies all-word behavioral
equivalence between retained states before and after restriction.

The recorded Rust lifecycle experiment compared dynamic refinement with
scratch Hopcroft on 32 steps per size, up to 16,384 states. The benchmark
checks the same canonical partitions at each step and includes atomic refusal
when the retained prefix fails transition closure. The operation ratios belong
to that finite benchmark and its stated counters.
[Lean restriction theorem](../../lean4/OmegaCodex/WitnessedPackageComposition.lean#L8695) · [Benchmark scope and controls](../../dag/derivations/integration/benchmarks/2026-11-14_hyp_b1_quotient/WAVE6.md) · [Recorded results](../../dag/derivations/integration/benchmarks/2026-11-14_hyp_b1_quotient/wave6-report.json)

## 2. Models of fault-tolerant viability

All quantities in this section are rational unless stated otherwise. The models are simple
recurrences; they say what each recurrence permits, not what a physical device does.

### 2.1 The repair queue

DAG node: `QCV-NET-RATE-BACKLOG-DICHOTOMY`

**Proposition.** Let $q_0\ge0$ and $q_{t+1}=\max(0,\ q_t+\delta)$ with drift
$\delta=\lambda+g\mu-\mu$ (arrivals $\lambda$, repairs $\mu$, of which a fraction $g$ create new
faults). The backlog is bounded if and only if $\lambda\le(1-g)\mu$. Consequently: for $g\ge1$
and $\lambda>0$ no $\mu\ge0$ bounds it; for $g<1$ and $\mu=\kappa r$ with $\kappa>0$ it is bounded
if and only if $r\ge\lambda/((1-g)\kappa)$; and with $r=0$ and $\lambda>0$, $q_t=q_0+t\lambda$.

*Proof.* If $\delta\le0$, then $q_t\le q_0$ by induction, since $\max(0,q_t+\delta)\le\max(0,q_t)$.
If $\delta>0$, the maximum is never truncated from $q_0\ge0$, so $q_t=q_0+t\delta$, unbounded. The
condition $\delta\le0$ is $\lambda\le(1-g)\mu$. For $g\ge1$ the right side is $\le0<\lambda$. For
$g<1$ divide by $(1-g)\kappa>0$. For $\mu=0$, $\delta=\lambda>0$. $\square$

Lean: `fm/lean/Math/Computation/QcRepairQueue.lean::backlog_bounded_iff`,
`fm/lean/Math/Computation/QcRepairQueue.lean::no_bounded_backlog_if_unit_gain`,
`fm/lean/Math/Computation/QcRepairQueue.lean::fresh_supply_threshold`,
`fm/lean/Math/Computation/QcRepairQueue.lean::no_supply_linear_growth`,
`fm/lean/Math/Computation/QcRepairQueue.lean::backlog_linear`, `fm/lean/Math/Computation/QcRepairQueue.lean::backlog_le_initial`.

### 2.2 Linear recurrences and the cost of repair

DAG node: `QCV-REPAIR-NEEDED-BUT-COSTLY`

**Proposition.** The union-bound recurrence $p_{k+1}=a\,p_k$ with $a\ge1$ and $p_0>0$ has
$p_k=a^kp_0$ and does not tend to zero. With $\binom a2$ fault pairs, the certified threshold
$1/\binom b2$ for $2\le a\le b$ fault locations is at most $1/\binom a2$.

*Proof.* Induction gives $p_k=a^kp_0\ge p_0$. $\binom x2=x(x-1)/2$ is increasing for $x\ge1$, and
both values are positive for $a\ge2$. $\square$

Thus the exact linear recurrence does not suppress a positive initial value; an upper bound of
this form alone does not establish the behavior of actual errors. Increasing the number of
fault locations weakly lowers this certified threshold.

Lean: `fm/lean/Math/Computation/QcConcatenation.lean::lin_not_goesToZero`, `fm/lean/Math/Computation/QcConcatenation.lean::lin_closed`,
`fm/lean/Math/Computation/QcConcatenation.lean::pairCount_mono`,
`fm/lean/Math/Computation/QcConcatenation.lean::threshold_decreases_with_repair`.

### 2.3 The concatenation threshold

DAG node: `QCV-CONCATENATION-THRESHOLD-DICHOTOMY`

**Proposition.** Let $p_{k+1}=c\,p_k^2$ with $c>0$, $p_0\ge0$, and $r=c\,p_0$. Then
$c\,p_k=r^{2^k}$, and:

1. if $r<1$, $p_k\to0$ with $c\,p_k\le r^{k+1}$, and for $r\le1/2$, $p_k\le(1/2)^{2^k}/c$;
2. if $r=1$, $p_k=1/c$ for all $k$;
3. if $r>1$, $c\,p_k\ge1+2^k(r-1)$, so $p_k$ diverges.

Hence $p_k\to0$ if and only if $p_0<1/c$.

*Proof.* $c\,p_{k+1}=(c\,p_k)^2$, and induction gives the closed form. (1) $2^k\ge k+1$ and
$0\le r<1$ give $r^{2^k}\le r^{k+1}\to0$; for $r\le1/2$, $r^{2^k}\le(1/2)^{2^k}$. (2) is the fixed
point. (3) is Bernoulli's inequality $(1+x)^m\ge1+mx$ with $x=r-1>0$. $\square$

Lean: `fm/lean/Math/Computation/QcConcatenation.lean::conc_closed`, `fm/lean/Math/Computation/QcConcatenation.lean::conc_eq_div`,
`fm/lean/Math/Computation/QcConcatenation.lean::threshold_trichotomy`,
`fm/lean/Math/Computation/QcConcatenation.lean::goesToZero_iff_below_threshold`,
`fm/lean/Math/Computation/QcConcatenation.lean::sub_bound`, `fm/lean/Math/Computation/QcConcatenation.lean::sub_half_bound`,
`fm/lean/Math/Computation/QcConcatenation.lean::super_bound`, `fm/lean/Math/Computation/QcConcatenation.lean::super_diverges`,
`fm/lean/Math/Computation/QcConcatenation.lean::fixed_point`.

### 2.4 Level-dependent overhead

DAG node: `QCV-OVERHEAD-GROWTH-CRITERION`

**Proposition.** Let $p_{k+1}=c_k\,p_k^2$ with $c_k\ge0$, and define $A_0=1$,
$A_{k+1}=c_kA_k^2$. Then $p_k=p_0^{2^k}A_k$, and some $p_0>0$ has $p_k\to0$ if and only if
$A_k\le M^{2^k}$ for some $M>0$ and all $k$. This criterion holds when

1. $c_k\le C$;
2. $c_k\le\alpha\beta^{k+1}$ with $\alpha,\beta\ge1$ (for example $c_k=(k+1)^2$);
3. $c_k\le\alpha\beta^{N_k}$ with $\alpha,\beta\ge1$ and block sizes $N_{k+1}\le sN_k$, $s<2$;

and it fails, so no $p_0>0$ has $p_k\to0$, when $c_k\ge\alpha\beta^{2^k}$ with $\alpha>0$,
$\beta>1$, or $c_k\ge\alpha\beta^{N_k}$ with $\alpha>0$, $N_k\ge2^k$ and $\beta>1$.

*Proof.* The closed form follows by induction. If $A_k\le M^{2^k}$, take $p_0<1/M$; then
$p_k\le(p_0M)^{2^k}\to0$. Conversely, if $p_k\to0$ then $p_k<1$ for $k\ge K$, so
$A_k<(1/p_0)^{2^k}$ there; take $M\ge\max(1/p_0,1,A_0,\dots,A_{K-1})$, using $M^{2^k}\ge M$ for
$M\ge1$.

In each positive case write $A_k=\prod_{j<k}c_j^{2^{k-1-j}}$. (1) $A_k\le C'^{2^k-1}\le C'^{2^k}$
with $C'=\max(C,1)$. (2) The exponent of $\beta$ is $\sum_{j<k}2^{k-1-j}(j+1)\le2^k\sum_{j\ge0}
(j+1)2^{-j-1}=2^{k+1}$, so $A_k\le(\alpha\beta^2)^{2^k}$; and $(k+1)^2\le4^{k+1}$. (3) The exponent
of $\beta$ is $E_k$ with $E_0=0$, $E_{k+1}=2E_k+N_k$, and induction with $N_{k+1}\le sN_k$ gives
$E_k+N_k/(2-s)\le2^kN_0/(2-s)$, so $A_k\le(\alpha\beta^{N_0/(2-s)})^{2^k}$.

For the negative case with $c_j=\alpha\beta^{2^j}$ exactly, induction gives
$(\alpha A_k)^2=(\alpha^2\beta^k)^{2^k}$, so $A_k^{1/2^k}$ grows like $\beta^{k/2}$ and no $M$
bounds it; larger $c_k$ give larger $A_k$. The block-size case reduces to it since
$\beta^{N_k}\ge\beta^{2^k}$. $\square$

Lean: `fm/lean/Math/Computation/QcConcatenation.lean::concv_eq_amp`,
`fm/lean/Math/Computation/QcConcatenation.lean::threshold_region_iff`,
`fm/lean/Math/Computation/QcConcatenation.lean::region_empty_iff`,
`fm/lean/Math/Computation/QcConcatenation.lean::ampBounded_of_bounded`,
`fm/lean/Math/Computation/QcConcatenation.lean::bounded_overhead_goesToZero`,
`fm/lean/Math/Computation/QcConcatenation.lean::ampBounded_of_geom`, `fm/lean/Math/Computation/QcConcatenation.lean::ampBounded_poly`,
`fm/lean/Math/Computation/QcConcatenation.lean::ampBounded_of_sizes`, `fm/lean/Math/Computation/QcConcatenation.lean::blockExp_le`,
`fm/lean/Math/Computation/QcConcatenation.lean::dexp_not_ampBounded`,
`fm/lean/Math/Computation/QcConcatenation.lean::dexp_region_empty`,
`fm/lean/Math/Computation/QcConcatenation.lean::sizes_not_ampBounded`, `fm/lean/Math/Computation/QcConcatenation.lean::amp_dexp_sq`.

### 2.5 Viability needs every requirement

DAG node: `QCV-VIABILITY-NEEDS-ALL-REQUIREMENTS`

**Proposition.** For $q_0\ge0$, $g<1$, $\kappa>0$ and $c_k\ge0$, the backlog is bounded and some positive
physical rate has $p_k\to0$ if and only if $r\ge\lambda/((1-g)\kappa)$ and $A_k\le M^{2^k}$ for
some $M>0$. If $\lambda>0$, without supply the backlog is unbounded, and with $g\ge1$ it is unbounded for every
nonnegative repair rate $\mu=\kappa r$. An error profile with $p_{k+1}\ge c_kp_k^2$, $c_k\ge\alpha\beta^{2^k}$, $\alpha>0$, $\beta>1$,
$p_0>0$ does not tend to zero.

*Proof.* The equivalence is the conjunction of §2.1 and §2.4. The two backlog statements are
§2.1. For the profile, induction gives $p_k\ge p'_k$, where $p'$ solves the recurrence with
equality from $p_0$, because squaring is monotone on non-negative numbers; by §2.4 $p'_k$ does
not tend to zero, so neither does $p_k$. $\square$

Lean: `fm/lean/Studies/QcSelfObstruction.lean::model_viable_iff`,
`fm/lean/Studies/QcSelfObstruction.lean::not_viable_without_supply`,
`fm/lean/Studies/QcSelfObstruction.lean::not_viable_unit_gain`,
`fm/lean/Studies/QcSelfObstruction.lean::not_viable_dexp_profile`,
`fm/lean/Studies/QcSelfObstruction.lean::level_error_ge`.

### 2.6 Noisy histories contract the trace distance exactly

DAG node: `QCV-NOISY-HISTORY-TRACE-DISTANCE-DECAY`

**Proposition.** For complex $d\times d$ matrices with $d\ge1$, let $\|X\|=\sup_U|\operatorname{tr}(UX)|$ over
unitaries $U$, and $\Delta_p(\rho)=(1-p)\rho+p\operatorname{tr}(\rho)I/d$. For $p\le1$ and
$\operatorname{tr}\rho=\operatorname{tr}\sigma$,
$\|\Delta_p(\rho)-\Delta_p(\sigma)\|=(1-p)\|\rho-\sigma\|$. Along a history of unitaries $V_i$
followed by depolarizing at rates $p_i\in[0,1]$, the distance is multiplied by
$\prod_i(1-p_i)$, which is at most $(1-p)^t$ if every $p_i\ge p$; and
$(1-p)^t\le1/(1+pt)$ for $p\in[0,1]$.

*Proof.* The supremum is finite since $|\operatorname{tr}(UX)|\le\sum_{ij}|X_{ij}|$. With equal
traces the identity terms cancel, so the difference is $(1-p)(\rho-\sigma)$ and $1-p\ge0$ comes
out of the supremum. Conjugation by a unitary $V$ does not change the supremum, since
$\operatorname{tr}(UVXV^*)=\operatorname{tr}((V^*UV)X)$ and $U\mapsto V^*UV$ is a bijection of the
unitary group; it also keeps traces equal. Induct along the history. Finally
$(1+pt)(1-p)^t\le(1+p)^t(1-p)^t=(1-p^2)^t\le1$ by Bernoulli's inequality. $\square$

For $0<p\le1$ and $\delta>0$, $(1-p)^t\le\delta$ once $t\ge(1/\delta-1)/p$: noise erases the record of the initial state at
a rate fixed by $p$, whatever the unitaries.

Lean: `fm/lean/Math/QuantumInfo/QcEntropySink.lean::tn`, `fm/lean/Math/QuantumInfo/QcEntropySink.lean::tn_smul`,
`fm/lean/Math/QuantumInfo/QcEntropySink.lean::tn_conj`, `fm/lean/Math/QuantumInfo/QcEntropySink.lean::pairingSet_bddAbove`,
`fm/lean/Math/QuantumInfo/QcEntropySink.lean::depol_dist`, `fm/lean/Math/QuantumInfo/QcEntropySink.lean::noisyStep_dist`,
`fm/lean/Math/QuantumInfo/QcEntropySink.lean::run_dist`, `fm/lean/Math/QuantumInfo/QcEntropySink.lean::run_dist_le`,
`fm/lean/Math/QuantumInfo/QcEntropySink.lean::decay_le_inv`, `fm/lean/Math/QuantumInfo/QcEntropySink.lean::decay_below`.

### 2.7 The qubit case on Bloch vectors

DAG node: `QCV-QUBIT-BLOCH-DECAY-EXACT`

**Proposition.** For rational Bloch vectors and noisy steps $r\mapsto(1-p)Rr$ with rational
rotations ($R^{\mathsf T}R=I$), the squared distance of two runs is multiplied by
$\prod_i(1-p_i)^2$, so it is at most $((1-p)^2)^t$ times the initial one when every
$p_i\in[p,1]$. Moreover $(v\cdot\vec\sigma)^2=(v\cdot v)I$, so the difference of two qubit states
with Bloch vectors $r,s$ has both singular values equal to $|r-s|/2$.

*Proof.* $|(1-p)R(r-s)|^2=(1-p)^2(r-s)^{\mathsf T}R^{\mathsf T}R(r-s)=(1-p)^2|r-s|^2$; induct. The
Pauli matrices square to $I$ and anticommute pairwise, so the cross terms of $(v\cdot\vec\sigma)^2$
cancel. The difference of the states is $\tfrac12(r-s)\cdot\vec\sigma$, a Hermitian matrix whose
square is $\tfrac14|r-s|^2I$, so its eigenvalues are $\pm|r-s|/2$. $\square$

Lean: `fm/lean/Math/QuantumInfo/QcEntropySink.lean::sqDist_runB`, `fm/lean/Math/QuantumInfo/QcEntropySink.lean::sqDist_runB_le`,
`fm/lean/Math/QuantumInfo/QcEntropySink.lean::sqDist_stepB`, `fm/lean/Math/QuantumInfo/QcEntropySink.lean::rot_dot`,
`fm/lean/Math/QuantumInfo/QcEntropySink.lean::blochMat_sq`.

## 3. Authorization

### 3.0 Definitions

A predicate $P$ on a set $X$ is *decided* by $d:X\to\mathrm{Bool}$ if $d(x)=\mathrm{true}\iff P(x)$.
A class of allowed deciders has *no total decider* for $P$ if no allowed $d$ decides it. A
*terminalizer* sends each proposal to one of *authorized*, *rejected*, *unresolved*. It is
*acceptance-sound* if authorized implies valid, *acceptance-complete* if valid implies
authorized, *rejection-sound* if rejected implies not valid, and *closed* if it never returns
unresolved. Its *acceptance bit* is true exactly on authorized proposals.

### 3.1 Class-relative transport

DAG nodes: `AUTHF-CLASS-RELATIVE-TRANSPORT` `AUTH-G5A-CLASS-RELATIVE-TRANSPORT` `AUTHF-MATHLIB-HALTING-BRIDGE`

**Proposition.** Let $m:H\to X$ satisfy $h(x)\iff\mathrm{valid}(m(x))$, and suppose that $a\circ m$
is an allowed source decider whenever $a$ is an allowed proposal decider. If the source predicate
has no allowed total decider, neither does validity. With the computable functions as the allowed
class on both sides and $m$ computable, the closure hypothesis holds, and for the source predicate
"code $c$ halts on input $n$" the conclusion holds.

*Proof.* If $a$ decides validity, $a\circ m$ decides $h$, since $a(m(x))=\mathrm{true}\iff
\mathrm{valid}(m(x))\iff h(x)$, and it is allowed. Computable functions are closed under
composition, and the halting predicate has no computable decider (Mathlib). $\square$

Lean: `fm/lean/Authorization/AuthIncompleteness/GlobalLift.lean::AuthorizationIncompleteness.GlobalComputabilityLift.Decides`,
`fm/lean/Authorization/AuthIncompleteness/GlobalLift.lean::AuthorizationIncompleteness.GlobalComputabilityLift.NoTotalDecider`,
`fm/lean/Authorization/AuthIncompleteness/GlobalLift.lean::AuthorizationIncompleteness.GlobalComputabilityLift.ValidityReduction`,
`fm/lean/Authorization/AuthIncompleteness/GlobalLift.lean::AuthorizationIncompleteness.GlobalComputabilityLift.ClosedUnderReduction`,
`fm/lean/Authorization/AuthIncompleteness/GlobalLift.lean::AuthorizationIncompleteness.GlobalComputabilityLift.total_authorizer_yields_source_decider`,
`fm/lean/Authorization/AuthIncompleteness/GlobalLift.lean::AuthorizationIncompleteness.GlobalComputabilityLift.no_source_decider_blocks_total_authorizer`,
`papers/foundations/authorization_incompleteness/evidence/original/formal/global_computability_lift_models.lean::AuthorizationIncompleteness.GlobalComputabilityLift.no_source_decider_blocks_total_authorizer`,
`papers/foundations/authorization_incompleteness/evidence/original/formal/global_computability_lift_models.lean::AuthorizationIncompleteness.GlobalComputabilityLift.total_authorizer_yields_source_decider`,
`fm/lean/Authorization/AuthIncompleteness/MathlibBridge.lean::AuthorizationIncompleteness.MathlibBridge.halting_has_no_computable_decider`,
`fm/lean/Authorization/AuthIncompleteness/MathlibBridge.lean::AuthorizationIncompleteness.MathlibBridge.computable_closed_under_computable_reduction`,
`fm/lean/Authorization/AuthIncompleteness/MathlibBridge.lean::AuthorizationIncompleteness.MathlibBridge.no_computable_authorizer_of_computable_reduction`,
`fm/lean/Authorization/AuthIncompleteness/MathlibBridge.lean::AuthorizationIncompleteness.MathlibBridge.halting_transport_instance`.

### 3.2 Terminal verdicts

DAG nodes: `AUTHF-TERMINAL-ACCEPT-BIT` `AUTHF-TERMINAL-CLOSED-TWO-SIDED` `AUTH-G5C-TERMINALIZATION-CONSEQUENCE` `AUTHF-TERMINAL-BOOL-FIXTURE`

**Proposition.**

1. The acceptance bit of an acceptance-sound and acceptance-complete terminalizer decides
   validity.
2. A rejection-sound, closed terminalizer is acceptance-complete.
3. Hence, if the acceptance bit is allowed and validity has no allowed total decider, no
   terminalizer is both acceptance-sound and acceptance-complete, and none is acceptance-sound,
   rejection-sound and closed.
4. On $\mathrm{Bool}$ with validity equal to the bit, sending true to authorized and false to
   rejected has all four properties.

*Proof.* (1) Soundness and completeness say authorized $\iff$ valid. (2) A valid proposal is not
rejected (rejection-soundness) and not unresolved (closure), so it is authorized. (3) follows from
(1) and (2). (4) Check the two cases. $\square$

The fixture shows that the obstruction in (3) comes from the absence of an allowed decider, not
from the three-valued format.

Lean: `fm/lean/Authorization/AuthIncompleteness/Terminal.lean::AuthorizationIncompleteness.TerminalAuthorizationBoundary.acceptance_bit_true_iff`,
`fm/lean/Authorization/AuthIncompleteness/Terminal.lean::AuthorizationIncompleteness.TerminalAuthorizationBoundary.acceptance_bit_decides_of_sound_complete`,
`fm/lean/Authorization/AuthIncompleteness/Terminal.lean::AuthorizationIncompleteness.TerminalAuthorizationBoundary.no_total_decider_blocks_sound_complete_authorization`,
`fm/lean/Authorization/AuthIncompleteness/Terminal.lean::AuthorizationIncompleteness.TerminalAuthorizationBoundary.closed_two_sided_terminalization_is_acceptance_complete`,
`fm/lean/Authorization/AuthIncompleteness/Terminal.lean::AuthorizationIncompleteness.TerminalAuthorizationBoundary.no_total_decider_blocks_closed_two_sided_terminalization`,
`fm/lean/Authorization/AuthIncompleteness/Terminal.lean::AuthorizationIncompleteness.TerminalAuthorizationBoundary.finite_closed_terminalizer_remains_possible`,
`fm/lean/Authorization/AuthIncompleteness/Terminal.lean::AuthorizationIncompleteness.TerminalAuthorizationBoundary.boolTerminalize`,
`fm/lean/Authorization/AuthIncompleteness/Terminal.lean::AuthorizationIncompleteness.TerminalAuthorizationBoundary.boolValidity`,
`papers/foundations/authorization_incompleteness/evidence/original/formal/terminal_authorization_boundary_models.lean::AuthorizationIncompleteness.TerminalAuthorizationBoundary.acceptance_bit_decides_of_sound_complete`,
`papers/foundations/authorization_incompleteness/evidence/original/formal/terminal_authorization_boundary_models.lean::AuthorizationIncompleteness.TerminalAuthorizationBoundary.no_total_decider_blocks_sound_complete_authorization`,
`papers/foundations/authorization_incompleteness/evidence/original/formal/terminal_authorization_boundary_models.lean::AuthorizationIncompleteness.TerminalAuthorizationBoundary.finite_closed_terminalizer_remains_possible`.

### 3.3 Reports that cannot decide

DAG nodes: `AUTHF-SELF-RECEIPT-TOY` `AUTHF-LOGICAL-EXTERNALITY` `AUTHF-TAPE-CONTROL-REPORTS` `AUTHF-TRANSITION-ADEQUACY`

**Proposition.** If a report $\pi$ takes the same value on two proposals with different validity,
no function of the report decides validity; the identity report always does. In particular:

1. for the one-bit packet with validity equal to its bit, the receipt into the one-point set does
   not decide validity, and the identity receipt does;
2. a presentation with the identity report admits a report-only authorization, and a presentation
   with a one-point report and two packets of different validity admits none, whether or not the
   source and evaluator sites coincide;
3. in the tape-control model, the control outcome and the always-unread report each take one value
   on two presentations that the content contract separates; and the same read token is given
   opposite verdicts by the two supplied semantic adapters;
4. on the four-configuration transition table, the identity report is adequate for the marked-cell
   contract, while the control-outcome report is not: the halted blank and halted marked
   configurations both report *stay* and the contract separates them.

*Proof.* The general statement is the factorization barrier: $a(\pi(x))=a(\pi(y))$ when
$\pi(x)=\pi(y)$. Items (1) to (4) exhibit the pair in each model; the identity report factors
validity through itself. The adapter claim in (3) is an evaluation of the two adapters. $\square$

So in these models physical separation of sites is neither needed nor sufficient: what matters is
whether the report separates proposals of different validity.

Lean: `fm/lean/Authorization/AuthIncompleteness/Core.lean::AuthorizationIncompleteness.self_receipt_splits_validity`,
`fm/lean/Authorization/AuthIncompleteness/Core.lean::AuthorizationIncompleteness.self_receipt_blocks_authorization`,
`fm/lean/Authorization/AuthIncompleteness/Core.lean::AuthorizationIncompleteness.complete_receipt_decides_toy_contract`,
`fm/lean/Authorization/AuthIncompleteness/Externality.lean::AuthorizationIncompleteness.LogicalExternalityModels.physical_separation_neither_needed_nor_sufficient_for_toy_authorization`,
`fm/lean/Authorization/AuthIncompleteness/Externality.lean::AuthorizationIncompleteness.LogicalExternalityModels.coLocatedComplete_can_authorize`,
`fm/lean/Authorization/AuthIncompleteness/Externality.lean::AuthorizationIncompleteness.LogicalExternalityModels.separatedCollapsed_cannot_authorize`,
`fm/lean/Authorization/AuthIncompleteness/TapeControl.lean::AuthorizationIncompleteness.TapeControlModels.same_halt_control_blocks_control_only_decider`,
`fm/lean/Authorization/AuthIncompleteness/TapeControl.lean::AuthorizationIncompleteness.TapeControlModels.unread_report_blocks_content_decider`,
`fm/lean/Authorization/AuthIncompleteness/TapeControl.lean::AuthorizationIncompleteness.TapeControlModels.same_read_token_allows_distinct_semantic_adapters`,
`fm/lean/Authorization/AuthIncompleteness/TapeControl.lean::AuthorizationIncompleteness.TapeControlModels.shared_halt_control_splits_content_contract`,
`fm/lean/Authorization/AuthIncompleteness/TapeTransition.lean::AuthorizationIncompleteness.TapeTransitionInvariantModels.full_configuration_report_adequate_for_marked_cell_contract`,
`fm/lean/Authorization/AuthIncompleteness/TapeTransition.lean::AuthorizationIncompleteness.TapeTransitionInvariantModels.full_configuration_report_admits_marked_cell_decider`,
`fm/lean/Authorization/AuthIncompleteness/TapeTransition.lean::AuthorizationIncompleteness.TapeTransitionInvariantModels.control_report_not_adequate_for_marked_cell_contract`,
`fm/lean/Authorization/AuthIncompleteness/TapeTransition.lean::AuthorizationIncompleteness.TapeTransitionInvariantModels.shared_stay_control_blocks_control_only_contract_decider`.

### 3.4 Finite fixtures

DAG nodes: `AUTHF-HALT-NOT-POLICY` `AUTHF-PD-EXTENSION-NONUNIQUE` `AUTHF-TRANSITION-INVARIANTS` `AUTHF-REPLAY-BOUND-SUBMISSION`

**Proposition.**

1. In the direct machine model, the tape-control model and the replay model, a halted or verified
   outcome receives different terminal values from two supplied policies (accept halted against
   leave all open; accept halt against reject all; authorize on verified against leave verified
   open).
2. Over the two-mark Boolean analogue of a primitive difference, the identity extension and the
   rejecting extension give different validity and terminal values at the same carrier point.
3. The four-configuration transition table maps every configuration to one that the
   clean-terminal contract accepts, so it preserves that contract. It does not preserve the
   marked-cell contract: the running marked configuration is accepted and its successor, the
   running blank configuration, is not.
4. In the finite replay model, if replay of a receipt on an observed submission returns
   *replayed*, the observed submission is the one bound in the receipt.

*Proof.* (1) to (3) are checks of finitely many cases. (4) Replay first compares the observed
submission with the bound one and returns *replayed* only in the equal branch. $\square$

Items (1) and (2) say that the syntax (a halt, a verified replay, a primitive difference) is
compatible with more than one policy, so the policy is an additional declaration.

Lean: `fm/lean/Authorization/AuthIncompleteness/DirectTM.lean::AuthorizationIncompleteness.DirectTuringMachineModels.syntactic_halt_does_not_select_direct_machine_policy`,
`fm/lean/Authorization/AuthIncompleteness/TapeControl.lean::AuthorizationIncompleteness.TapeControlModels.syntactic_halt_does_not_select_terminal_policy`,
`fm/lean/Authorization/AuthIncompleteness/Replay.lean::AuthorizationIncompleteness.ReplayPacketBindingModels.terminal_policy_is_not_selected_by_verification`,
`fm/lean/Authorization/AuthIncompleteness/PDModels.lean::AuthorizationIncompleteness.PrimitiveDifferenceModels.primitive_interface_has_distinct_authorization_extensions`,
`fm/lean/Authorization/AuthIncompleteness/PDModels.lean::AuthorizationIncompleteness.PrimitiveDifferenceModels.same_primitive_extensions_split_validity`,
`fm/lean/Authorization/AuthIncompleteness/PDModels.lean::AuthorizationIncompleteness.PrimitiveDifferenceModels.same_primitive_extensions_split_policy`,
`fm/lean/Authorization/AuthIncompleteness/TapeTransition.lean::AuthorizationIncompleteness.TapeTransitionInvariantModels.transition_preserves_clean_terminal_contract`,
`fm/lean/Authorization/AuthIncompleteness/TapeTransition.lean::AuthorizationIncompleteness.TapeTransitionInvariantModels.marked_contract_countertrace`,
`fm/lean/Authorization/AuthIncompleteness/TapeTransition.lean::AuthorizationIncompleteness.TapeTransitionInvariantModels.transition_does_not_preserve_marked_cell_contract`,
`fm/lean/Authorization/AuthIncompleteness/Replay.lean::AuthorizationIncompleteness.ReplayPacketBindingModels.replayed_status_requires_bound_submission`,
`fm/lean/Authorization/AuthIncompleteness/Replay.lean::AuthorizationIncompleteness.ReplayPacketBindingModels.replay`.

### 3.5 The direct machine model and its token code

DAG nodes: `AUTHF-DTM0-HALT-IFF-STATE` `AUTHF-DTM1-ROUNDTRIP` `AUTH-DTM1-TOKEN-CODE-ROUNDTRIP`

**Proposition.** In the direct machine model, a step returns *halted* exactly when the
configuration's state is the machine's halt state, and execution then returns *halted* at every
fuel budget. Encode a machine as its halt-state token followed by one five-token frame per rule
(state, scanned tag, next state, written tag, move tag). Decoding the encoding returns the
machine. The decoder, which must consume its whole input, rejects the empty list, a truncated
frame, an invalid symbol tag and an invalid move tag.

*Proof.* The step function tests the halt state first. Execution at fuel $f+1$ performs a step,
which is halted, and at fuel $0$ the halt test also applies; induct on the fuel. The tag codes
for symbols and moves round-trip by cases. The frame decoder reads five tokens and recurses, so
induction on the rule list gives $\mathrm{decode}(\mathrm{encode}(\mathit{rules}))=\mathit{rules}$,
and prefixing the halt token gives the machine. The four rejections are evaluations on the
fixtures $[\,]$, $[0,0,0,1]$, $[0,0,2,1,0,0]$ and $[0,0,0,1,0,3]$. $\square$

Lean: `fm/lean/Authorization/AuthIncompleteness/DirectTM.lean::AuthorizationIncompleteness.DirectTuringMachineModels.step_halted_iff_declared_halt`,
`fm/lean/Authorization/AuthIncompleteness/DirectTM.lean::AuthorizationIncompleteness.DirectTuringMachineModels.execute_halted_of_declared_halt`,
`fm/lean/Authorization/AuthIncompleteness/TokenCode.lean::AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.decodeMachine_encodeMachine`,
`fm/lean/Authorization/AuthIncompleteness/TokenCode.lean::AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.decodeRules_encodeRules`,
`fm/lean/Authorization/AuthIncompleteness/TokenCode.lean::AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.decodeTapeSymbol_encodeTapeSymbol`,
`fm/lean/Authorization/AuthIncompleteness/TokenCode.lean::AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.decodeMove_encodeMove`,

<div align="center">

# Computation in the Finite Models: Proofs of the Formalized Results

**Author:** Jeremy H. Carroll

**Date:** 2026-10-26

**License:** Creative Commons Attribution 4.0 International (CC-BY-4.0)

</div>

## Introduction

This note gives written proofs of the COMPUTATION-stage results that the derivation DAG
(`dag/derivation_dag.json`) records as proved in Lean. Each section states one result, proves
it, and names the Lean declarations that check it. The DAG identifier is on the line beginning
*DAG node*.

There are three groups. Section 1 shows that word rewriting over admitted marks simulates Turing
machines, so that reachability questions in the Genesis-style rewriting regimes are undecidable
in general and decidable under a length bound. Section 2 treats simple models of the viability
of fault-tolerant quantum computation: a repair queue, concatenated error recurrences, and the
contraction of distances under depolarizing noise. Section 3 treats the authorization models:
when a report or a terminal verdict can decide a validity predicate. Many results in Section 3
are about two- or four-element fixtures, and their proofs are evaluations; they are included
because the DAG records them, and the point is which hypothesis fails in each fixture.

Results that rest on Mathlib's computability library (Kleene's universal function, the
TM2→TM1→TM0 compilers, the undecidability of the halting problem) are cited as such; the proofs
here say how they are combined.

## 1. Rewriting over marks and Turing machines

### 1.0 Words and rules

A *rule* is a pair of words $(l,r)$ over an alphabet of marks. A *step* $w\to w'$ replaces an
occurrence of $l$ by $r$: $w=u\,l\,v$ and $w'=u\,r\,v$. *Reach* is the reflexive–transitive
closure, and a word is *irreducible* if no step applies to it. A *bounded* step also requires
both words to have length at most $L$, and *bounded reach* is the closure of bounded steps.

### 1.1 A separated alphabet of any size

DAG node: `COMP-C1-CANONICAL-SEPARATED-ALPHABET`

**Proposition.** Say that data $i,j$ are *unarily separated* in a regime if some unary form has an
instance at exactly one of $i,j$. For $n\ge1$, in the regime with $n$ data, $n-1$ unary forms and the
instances $(i,[i])$ for $i<n-1$, every two distinct data are unarily separated. Two data with no
forms are not.

*Proof.* For $i\neq j$ at most one of them equals $n-1$; if $i<n-1$ then form $i$ has the
instance $(i,[i])$ and not $(i,[j])$, and symmetrically. With no forms there is nothing to
separate by. Unary separation is a finite search over forms and instances, hence decidable.
$\square$

So $n$ marks can be admitted and told apart at the cost of $n-1$ forms and $n-1$ instances.

Lean: `fm/lean/Studies/GenesisComputation.lean::canonicalRegime_pairwise`,
`fm/lean/Studies/GenesisComputation.lean::two_marks_without_forms_collapsed`,
`fm/lean/Studies/GenesisComputation.lean::unarySep_iff`,
`fm/lean/Studies/GenesisComputation.lean::pairwiseSeparated_iff`.

### 1.2 Renaming letters commutes with rewriting

DAG node: `COMP-C2-LETTER-RENAME-COMMUTES`

**Proposition.** For a letter map $f$, a step $w\to w'$ under rules $R$ gives a step
$f(w)\to f(w')$ under the image rules $f(R)$, and so for reach. If $f$ is injective, every step
from $f(w)$ under $f(R)$ is the image of a step from $w$, and a reach from $f(w)$ to $f(w')$ comes
from a reach from $w$ to $w'$.

*Proof.* $f$ acts letter by letter, so $f(u\,l\,v)=f(u)f(l)f(v)$. Conversely, if
$f(w)=u'\,f(l)\,v'$ then, cutting $w$ at the positions $|u'|$ and $|u'|+|l|$, $w=u\,l_0\,v$ with
$f(u)=u'$, $f(l_0)=f(l)$ and $f(v)=v'$; injectivity of $f$ on letters gives $l_0=l$, and the
result of the step is $f(u\,r\,v)$. Induct along the reach. $\square$

Lean: `fm/lean/Studies/GenesisComputation.lean::Step.map`, `fm/lean/Studies/GenesisComputation.lean::Reach.map`,
`fm/lean/Studies/GenesisComputation.lean::Reach.of_map`,
`fm/lean/Studies/GenesisComputation.lean::Step.exists_of_map`,
`fm/lean/Studies/GenesisComputation.lean::Reach.exists_of_map`.

### 1.3 One-hole contexts are word contexts

DAG node: `COMP-C2-ONE-HOLE-CONTEXTS`

**Proposition.** A Genesis context (a tuple of slots, each a hole or a letter) has exactly one
hole if and only if it is $u\,\square\,v$ for letter lists $u,v$, and $u,v$ are then unique.
Plugging $d$ into it gives $u\,d\,v$. So the one-hole contexts of arity $a$ are the pairs $(u,v)$
with $|u|+|v|=a-1$, for $a\ge1$; there are none at arity zero.

*Proof.* Cut the tuple at its unique hole. Two such decompositions of one tuple have the hole at
the same position, so the prefixes and suffixes agree. Plugging replaces the hole. $\square$

Lean: `fm/lean/Studies/GenesisComputation.lean::oneHole_iff_split`,
`fm/lean/Studies/GenesisComputation.lean::ofSplit_injective`,
`fm/lean/Studies/GenesisComputation.lean::plug1_ofSplit`,
`fm/lean/Studies/GenesisComputation.lean::holes_ofSplit`,
`fm/lean/Studies/GenesisComputation.lean::plug1_ofSplit_eq_plug`.

### 1.4 Bounded reach is decidable, and the three-valued verdict is sound

DAG nodes: `COMP-C3-BOUNDED-REACH-DECIDABLE` `COMP-C3-VERDICT-SOUND`

**Proposition.** Fix $k$ marks, a finite rule list and a bound $L\ge|a|$.

1. There are $\sum_{i=0}^{L}k^i$ words of length at most $L$, and the bounded successors of a
   word are computed from the rule list.
2. Bounded reach from $a$ is decided by iterating the successor map at most that many times.
3. Define the verdict on $(a,b)$: *reachable* if $b$ is in the bounded reach set of $a$;
   otherwise *unreachable* if the set is *closed* (no step from it leaves length $L$); otherwise
   *bound exceeded*. Then *reachable* implies reach, *unreachable* implies no reach at any
   length, and *bound exceeded* comes with a word of the set and a step from it to a word longer
   than $L$.
4. Every reach is a bounded reach for some bound.

*Proof.* (1) Count words by length. For each occurrence of a left side in $w$ there is one
successor. (2) Let $U$ be the finite set of words of length $\le L$; it is closed under bounded
successors. The sets $S_0=\{a\}$, $S_{m+1}=S_m\cup\mathrm{succ}(S_m)$ increase inside $U$, so they
are constant from $m=|U|$ on, and their union is the reach set. (3) A bounded reach is a reach.
If the set is closed, induction along any reach shows that it never leaves the set, so a word
outside it is not reachable. If it is not closed, the failure of closure is the witness. (4) Take
$L$ the largest length along the path. $\square$

Lean: `fm/lean/Studies/GenesisComputation.lean::reachB_iff`,
`fm/lean/Studies/GenesisComputation.lean::decideReachB_iff`,
`fm/lean/Studies/GenesisComputation.lean::card_wordsLE`,
`fm/lean/Studies/GenesisComputation.lean::mem_succList`,
`fm/lean/Studies/GenesisComputation.lean::reachSet_card_le`,
`fm/lean/Studies/GenesisComputation.lean::rtg_iff_mem_reachN_card`,
`fm/lean/Studies/GenesisComputation.lean::verdict_reachable_sound`,
`fm/lean/Studies/GenesisComputation.lean::verdict_unreachable_sound`,
`fm/lean/Studies/GenesisComputation.lean::verdict_boundExceeded_witness`,
`fm/lean/Studies/GenesisComputation.lean::closed_reach`,
`fm/lean/Studies/GenesisComputation.lean::reach_iff_reachB_of_closed`,
`fm/lean/Studies/GenesisComputation.lean::Reach.exists_bound`,
`fm/lean/Studies/GenesisComputation.lean::ReachB.reach`.

### 1.5 A machine that needs unboundedly many blanks

DAG node: `COMP-C3-RUNNER-NEEDS-BLANKS`

**Proposition.** If a regime reaches words of every length from $a$, its reach set is closed at
no bound $L\ge|a|$. At any such bound the verdict of §1.4 is *reachable* for a target in the
bounded reach set, and *bound exceeded* otherwise; it never reports *unreachable*. The one-state
machine that moves right forever is such a regime under the encoding of §1.6.

*Proof.* A closed set at bound $L$ contains every reachable word (§1.4), so all reachable words
would have length $\le L$. For the runner, each step at the right end applies the rule that
inserts a blank before the end marker, so the word grows by one at each such step. $\square$

So a finite bound cannot certify the absence of every as-yet unreached target for this runner.
Each reachable target is found at some finite bound; covering the whole run requires unbounded
blank supply and bounds.

Lean: `fm/lean/Studies/GenesisCompTM.lean::runner_unbounded`, `fm/lean/Studies/GenesisCompTM.lean::runner_step`,
`fm/lean/Studies/GenesisCompTM.lean::runner_not_closed`,
`fm/lean/Studies/GenesisCompTM.lean::runner_unboundedSupply`,
`fm/lean/Studies/GenesisComputation.lean::not_closed_of_unbounded`,
`fm/lean/Studies/GenesisComputation.lean::closed_bounds_reach`.

### 1.6 Rewriting simulates TM0 machines

DAG nodes: `COMP-C5-TM0-STEP-SIMULATION` `COMP-C5-CLOSURES-HALTING` `COMP-C5-MARK-BUDGET-RULE-LIST`

**Proposition.** Let $M$ be a Mathlib TM0 machine with tape alphabet $\Gamma$ (blank $\flat$)
and states $\Lambda$. Use the marks $\Gamma\sqcup\Lambda\sqcup\{\vdash,\dashv\}$, and write a
configuration with state $q$, head symbol $a$, left cells $u$ and right cells $v$ (each
determined up to trailing blanks) as $\vdash\,u^{\mathrm{rev}}\,q\,a\,v\,\dashv$. The rules are,
for each transition $M(q,a)=(q',s)$:

| $s$ | rule |
|---|---|
| write $b$ | $q\,a\to q'\,b$ |
| move right | $q\,a\,c\to a\,q'\,c$, and $q\,a\dashv\ \to a\,q'\,\flat\dashv$ |
| move left | $c\,q\,a\to q'\,c\,a$, and $\vdash q\,a\to\ \vdash q'\,\flat\,a$ |

Then:

1. every configuration has a word, and a word represents at most one configuration;
2. if $M$ steps from $c$ to $c'$ and $w$ represents $c$, some step $w\to w'$ has $w'$ representing
   $c'$; and every step from a word representing $c$ is of this kind;
3. the same holds for reach, and $M$ halts from $c$ if and only if some word reachable from a word
   representing $c$ is irreducible;
4. there are $|\Gamma|+|\Lambda|+2$ marks, and for finite $\Gamma,\Lambda$ the rules form a finite
   list, to which §1.4 applies.

*Proof.* (1) Existence is the displayed word. A represented word has exactly one state mark, so
the position of $q$ is determined, and with it $u$, $a$ and $v$ up to trailing blanks, which is
the identity of a Mathlib tape. (2) Every left side contains the state mark, so a step rewrites at
the state mark; the symbol after it is $a$, and determinism of $M$ fixes the transition. Each
transition has a rule that applies: a right move has a cell or $\dashv$ after $a$, and a left move
has a cell or $\vdash$ before $q$. Reading off the result gives the next configuration, with a
blank inserted where the head moves past an end. (3) Induct along the run. A word representing $c$
is irreducible exactly when no rule applies, which by (2) is exactly when $M(q,a)$ is undefined,
which is halting. (4) Count the four kinds of marks; there are finitely many triples
$(q,a,c)$. $\square$

Lean: `fm/lean/Studies/GenesisCompTM.lean::step_fwd`, `fm/lean/Studies/GenesisCompTM.lean::step_bwd`,
`fm/lean/Studies/GenesisCompTM.lean::rep_exists`, `fm/lean/Studies/GenesisCompTM.lean::rep_unique`,
`fm/lean/Studies/GenesisCompTM.lean::Rules`, `fm/lean/Studies/GenesisCompTM.lean::cfgWord`,
`fm/lean/Studies/GenesisCompTM.lean::split_st`, `fm/lean/Studies/GenesisCompTM.lean::reaches_fwd`,
`fm/lean/Studies/GenesisCompTM.lean::reach_bwd`, `fm/lean/Studies/GenesisCompTM.lean::halts_iff`,
`fm/lean/Studies/GenesisCompTM.lean::Halts`, `fm/lean/Studies/GenesisCompTM.lean::Irreducible`,
`fm/lean/Studies/GenesisCompTM.lean::card_sym`, `fm/lean/Studies/GenesisCompTM.lean::ruleList`,
`fm/lean/Studies/GenesisCompTM.lean::mem_ruleList`, `fm/lean/Studies/GenesisCompTM.lean::reach_ruleList_iff`.

### 1.7 One machine for every program, with finitely many marks

DAG nodes: `COMP-C6-EVAL-HAS-A-CODE` `COMP-C6-TM2-OUTPUT-FORM` `COMP-C6-TM0-HALTING-EQUIVALENCE` `COMP-C6-FINITE-MARKS`

**Proposition.**

1. There is a fixed code $u$ with $\mathrm{eval}\,u\,\langle\ulcorner c\urcorner,n\rangle=\mathrm{eval}\,c\,n$
   for all codes $c$ and inputs $n$, and a fixed `ToPartrec` code computing the same function of
   one number.
2. The fixed TM2 machine compiled from that code, started on the paired input, halts with output
   $\mathrm{eval}\,c\,n$ exactly when the value is defined.
3. The TM0 machine $M_0$ obtained by compiling further to TM1 and TM0 halts from the explicit
   initial configuration on $\langle\ulcorner c\urcorner,n\rangle$ if and only if
   $\mathrm{eval}\,c\,n$ is defined.
4. Every word reachable from a start word of the rewriting regime of $M_0$ uses marks from one
   finite set: the two end markers, the $1250$ tape marks, and the state marks of a finite set
   closed under the machine's steps.

*Proof.* (1) The map $(c,n)\mapsto\mathrm{eval}\,c\,n$ is partial recursive (Kleene's universal
function, in Mathlib), so it has a code; composing with the unpairing gives a function of one
number, which Mathlib's `ToPartrec` translation also computes. (2) is Mathlib's correctness
theorem for the `PartrecToTM2` compiler applied to that code. (3) The TM2→TM1 and TM1→TM0
compilers preserve the domain of evaluation from corresponding configurations, and the initial
configurations correspond. (4) The TM1 tape alphabet is $\mathrm{Bool}\times(K\to
\mathrm{Option}\,\Gamma')$ with $|K|=|\Gamma'|=4$, which has $2\cdot5^4=1250$ elements. Mathlib's
support lemmas give a finite set of states that contains the initial state and is closed under
steps. By §1.6(2) every reachable word represents a configuration reachable by $M_0$, so its marks
lie in this set. $\square$

So a single finite alphabet of marks, admitted and separated as in §1.1, carries a universal
computation.

Lean: `fm/lean/Studies/GenesisCompUniv.lean::univFun_partrec`, `fm/lean/Studies/GenesisCompUniv.lean::universal_code`,
`fm/lean/Studies/GenesisCompUniv.lean::univCode_exists`, `fm/lean/Studies/GenesisCompUniv.lean::univCode_eval`,
`fm/lean/Studies/GenesisCompUniv.lean::tm2_computes_eval`, `fm/lean/Studies/GenesisCompUniv.lean::dom_chain`,
`fm/lean/Studies/GenesisCompUniv.lean::halts_iff_dom`, `fm/lean/Studies/GenesisCompUniv.lean::halts_iff_eval_dom`,
`fm/lean/Studies/GenesisCompUniv.lean::trCfg_init_gen`, `fm/lean/Studies/GenesisCompUniv.lean::initCfg0`,
`fm/lean/Studies/GenesisCompUniv.lean::used_marks_finite`,
`fm/lean/Studies/GenesisCompUniv.lean::used_state_marks_finite`, `fm/lean/Studies/GenesisCompUniv.lean::card_G1`,
`fm/lean/Studies/GenesisCompUniv.lean::step_closed`, `fm/lean/Studies/GenesisCompUniv.lean::init_mem`,
`fm/lean/Studies/GenesisCompUniv.lean::markSet`.

### 1.8 Halting and normal-form reach are undecidable

DAG nodes: `COMP-C7-MACHINE-HALTING-UNDECIDABLE` `COMP-C7-NF-REACH-UNDECIDABLE`

**Proposition.** For each $n$, the predicate "$M_0$ halts from the initial configuration on
$\langle\ulcorner c\urcorner,n\rangle$" is not a computable predicate of $c$. For the fixed rules
of $M_0$ and its start words, "the start word reaches an irreducible word" is not computable, as
a predicate of the code $c$ or of the number input.

*Proof.* By §1.7(3) the first predicate is "$\mathrm{eval}\,c\,n$ is defined", which is not
computable (the halting problem, in Mathlib). The start word represents the initial
configuration, so by §1.6(3) the second predicate equals the first. As a predicate of the number
$x$ it is "$u$ halts on $x$"; if that were computable, composing with the computable map
$c\mapsto\langle\ulcorner c\urcorner,n\rangle$ would decide the first. $\square$

Lean: `fm/lean/Studies/GenesisCompUniv.lean::halting_not_computable`,
`fm/lean/Studies/GenesisCompUniv.lean::reach_irreducible_iff`,
`fm/lean/Studies/GenesisCompUniv.lean::reach_irreducible_not_computable`,
`fm/lean/Studies/GenesisCompUniv.lean::nfReach_iff`, `fm/lean/Studies/GenesisCompUniv.lean::nfReach_not_computable`,
`fm/lean/Studies/GenesisCompUniv.lean::startWord_rep`.

### 1.9 Two marks suffice for coding

DAG node: `COMP-C8-BINARY-CODING`

**Proposition.** For a finite alphabet $\alpha$, code each letter by its index in
$w=\lceil\log_2|\alpha|\rceil+1$ binary digits when $|\alpha|\ge1$ (choose $w=1$ for the empty alphabet), and a word by concatenating the codes. This is an
injective monoid homomorphism with an explicit decoder, and the same holds with the two separated
marks as the binary digits.

*Proof.* Indices are below $2^w$, so the $w$-digit representation is injective. The code of a
concatenation is the concatenation of codes by definition. The decoder cuts the input into blocks
of $w$ and reads each one, which inverts the encoder; a map with a left inverse is injective.
Replacing $0,1$ by two marks is a letter bijection (§1.2). $\square$

Lean: `fm/lean/Studies/GenesisComputation.lean::decode_encode`,
`fm/lean/Studies/GenesisComputation.lean::encodeWord_injective`,
`fm/lean/Studies/GenesisComputation.lean::encodeMarks_injective`,
`fm/lean/Studies/GenesisComputation.lean::encodeMarks_append`,
`fm/lean/Studies/GenesisComputation.lean::decodeMarks_encodeMarks`,
`fm/lean/Studies/GenesisComputation.lean::bits_injective`.

### 1.10 Admission is uncapped and supply drives growth

DAG nodes: `COMP-C4-STEPE-UNCAPPED` `COMP-C4-SUPPLY-GROWTH`

**Proposition.** In the event semantics, $k$ datum admissions raise the number of data by $k$,
so every natural number of data is reached from the empty regime, and no event lowers it. For natural-valued sequences, if $s_{n+1}=s_n-d_n+b_n$ with
$d_n\le s_n$ and $d_n<b_n$ for every $n$, then $s_n\ge s_0+n$.

*Proof.* An admission adds one datum and every other event leaves the count. For the recurrence,
$d_n\le s_n$ makes the subtraction exact, so $s_{n+1}=s_n+(b_n-d_n)\ge s_n+1$. $\square$

The births $b_n$ are an input of the recurrence; nothing here produces them.

Lean: `fm/lean/Studies/GenesisComputation.lean::replay_admitDatum_replicate`,
`fm/lean/Studies/GenesisComputation.lean::genesis_unbounded_admission`,
`fm/lean/Studies/GenesisComputation.lean::stepE_data_mono`, `fm/lean/Studies/GenesisComputation.lean::stepE`,
`fm/lean/Studies/GenesisComputation.lean::supply_growth`.

### 1.11 Executed-transition cost on the multi-tape TM0 model

The machine has a Boolean-word input/output tape, finitely many supplied work
tapes and a clocked run. Its program data give a halting budget and clean
output for every input. The measured cost in the model is the number of steps
executed before halting. The pairing and length-guard machines in
`multiTapePairTransport` provide the implementation required by the abstract
transport result of DER-191.

For supplied polynomial programs f and g with g(f(x)) = x, set L′(w) iff
L(g(w)). `multiTape_p_transport` and `multiTape_np_transport` give
the respective membership equivalences. `multiTape_np_preimage` needs
only a supplied polynomial map for its one-way implication. The Rust check
exercises the named finite cases.

The exhibited clock program terminates with an empty output. Lean gives the
lower bound 2^|x| on its executed transition count and uses that bound to
exclude this program from `PolyProg`. The bound is on an implementation
with a specified cost. The open output theorem for the specific compiled
interpreter is [OWE-57](../../atlas/atlas_claim_ledger.md#owe-57), and the general cost-model bridge
is still tracked under [OWE-54](../../atlas/atlas_claim_ledger.md#owe-54).
[DER-191 abstract transport](../../dag/derivations/29_computation/der_191_poly_time_classes.md) · [Multi-tape Lean definitions](../../lean4/OmegaCodex/WitnessedPackageComposition.lean#L8324) · [Clock theorem](../../lean4/OmegaCodex/WitnessedPackageComposition.lean#L8642) · [Rust check](../../code/rust/checks/checks_g08/tests/test_tm0_cost_model.rs#L1830)

### 1.12 Restricting a finite machine to a closed carrier

Give the smaller machine its own action and readout. If its inclusion
commutes with every labelled action and preserves readout, induction on the
word gives the same execution under inclusion. The theorem
`closedSubcarrier_shrink_behavioralEq_iff` identifies all-word behavioral
equivalence between retained states before and after restriction.

The recorded Rust lifecycle experiment compared dynamic refinement with
scratch Hopcroft on 32 steps per size, up to 16,384 states. The benchmark
checks the same canonical partitions at each step and includes atomic refusal
when the retained prefix fails transition closure. The operation ratios belong
to that finite benchmark and its stated counters.
[Lean restriction theorem](../../lean4/OmegaCodex/WitnessedPackageComposition.lean#L8695) · [Benchmark scope and controls](../../dag/derivations/integration/benchmarks/2026-11-14_hyp_b1_quotient/WAVE6.md) · [Recorded results](../../dag/derivations/integration/benchmarks/2026-11-14_hyp_b1_quotient/wave6-report.json)

## 2. Models of fault-tolerant viability

All quantities in this section are rational unless stated otherwise. The models are simple
recurrences; they say what each recurrence permits, not what a physical device does.

### 2.1 The repair queue

DAG node: `QCV-NET-RATE-BACKLOG-DICHOTOMY`

**Proposition.** Let $q_0\ge0$ and $q_{t+1}=\max(0,\ q_t+\delta)$ with drift
$\delta=\lambda+g\mu-\mu$ (arrivals $\lambda$, repairs $\mu$, of which a fraction $g$ create new
faults). The backlog is bounded if and only if $\lambda\le(1-g)\mu$. Consequently: for $g\ge1$
and $\lambda>0$ no $\mu\ge0$ bounds it; for $g<1$ and $\mu=\kappa r$ with $\kappa>0$ it is bounded
if and only if $r\ge\lambda/((1-g)\kappa)$; and with $r=0$ and $\lambda>0$, $q_t=q_0+t\lambda$.

*Proof.* If $\delta\le0$, then $q_t\le q_0$ by induction, since $\max(0,q_t+\delta)\le\max(0,q_t)$.
If $\delta>0$, the maximum is never truncated from $q_0\ge0$, so $q_t=q_0+t\delta$, unbounded. The
condition $\delta\le0$ is $\lambda\le(1-g)\mu$. For $g\ge1$ the right side is $\le0<\lambda$. For
$g<1$ divide by $(1-g)\kappa>0$. For $\mu=0$, $\delta=\lambda>0$. $\square$

Lean: `fm/lean/Math/Computation/QcRepairQueue.lean::backlog_bounded_iff`,
`fm/lean/Math/Computation/QcRepairQueue.lean::no_bounded_backlog_if_unit_gain`,
`fm/lean/Math/Computation/QcRepairQueue.lean::fresh_supply_threshold`,
`fm/lean/Math/Computation/QcRepairQueue.lean::no_supply_linear_growth`,
`fm/lean/Math/Computation/QcRepairQueue.lean::backlog_linear`, `fm/lean/Math/Computation/QcRepairQueue.lean::backlog_le_initial`.

### 2.2 Linear recurrences and the cost of repair

DAG node: `QCV-REPAIR-NEEDED-BUT-COSTLY`

**Proposition.** The union-bound recurrence $p_{k+1}=a\,p_k$ with $a\ge1$ and $p_0>0$ has
$p_k=a^kp_0$ and does not tend to zero. With $\binom a2$ fault pairs, the certified threshold
$1/\binom b2$ for $2\le a\le b$ fault locations is at most $1/\binom a2$.

*Proof.* Induction gives $p_k=a^kp_0\ge p_0$. $\binom x2=x(x-1)/2$ is increasing for $x\ge1$, and
both values are positive for $a\ge2$. $\square$

Thus the exact linear recurrence does not suppress a positive initial value; an upper bound of
this form alone does not establish the behavior of actual errors. Increasing the number of
fault locations weakly lowers this certified threshold.

Lean: `fm/lean/Math/Computation/QcConcatenation.lean::lin_not_goesToZero`, `fm/lean/Math/Computation/QcConcatenation.lean::lin_closed`,
`fm/lean/Math/Computation/QcConcatenation.lean::pairCount_mono`,
`fm/lean/Math/Computation/QcConcatenation.lean::threshold_decreases_with_repair`.

### 2.3 The concatenation threshold

DAG node: `QCV-CONCATENATION-THRESHOLD-DICHOTOMY`

**Proposition.** Let $p_{k+1}=c\,p_k^2$ with $c>0$, $p_0\ge0$, and $r=c\,p_0$. Then
$c\,p_k=r^{2^k}$, and:

1. if $r<1$, $p_k\to0$ with $c\,p_k\le r^{k+1}$, and for $r\le1/2$, $p_k\le(1/2)^{2^k}/c$;
2. if $r=1$, $p_k=1/c$ for all $k$;
3. if $r>1$, $c\,p_k\ge1+2^k(r-1)$, so $p_k$ diverges.

Hence $p_k\to0$ if and only if $p_0<1/c$.

*Proof.* $c\,p_{k+1}=(c\,p_k)^2$, and induction gives the closed form. (1) $2^k\ge k+1$ and
$0\le r<1$ give $r^{2^k}\le r^{k+1}\to0$; for $r\le1/2$, $r^{2^k}\le(1/2)^{2^k}$. (2) is the fixed
point. (3) is Bernoulli's inequality $(1+x)^m\ge1+mx$ with $x=r-1>0$. $\square$

Lean: `fm/lean/Math/Computation/QcConcatenation.lean::conc_closed`, `fm/lean/Math/Computation/QcConcatenation.lean::conc_eq_div`,
`fm/lean/Math/Computation/QcConcatenation.lean::threshold_trichotomy`,
`fm/lean/Math/Computation/QcConcatenation.lean::goesToZero_iff_below_threshold`,
`fm/lean/Math/Computation/QcConcatenation.lean::sub_bound`, `fm/lean/Math/Computation/QcConcatenation.lean::sub_half_bound`,
`fm/lean/Math/Computation/QcConcatenation.lean::super_bound`, `fm/lean/Math/Computation/QcConcatenation.lean::super_diverges`,
`fm/lean/Math/Computation/QcConcatenation.lean::fixed_point`.

### 2.4 Level-dependent overhead

DAG node: `QCV-OVERHEAD-GROWTH-CRITERION`

**Proposition.** Let $p_{k+1}=c_k\,p_k^2$ with $c_k\ge0$, and define $A_0=1$,
$A_{k+1}=c_kA_k^2$. Then $p_k=p_0^{2^k}A_k$, and some $p_0>0$ has $p_k\to0$ if and only if
$A_k\le M^{2^k}$ for some $M>0$ and all $k$. This criterion holds when

1. $c_k\le C$;
2. $c_k\le\alpha\beta^{k+1}$ with $\alpha,\beta\ge1$ (for example $c_k=(k+1)^2$);
3. $c_k\le\alpha\beta^{N_k}$ with $\alpha,\beta\ge1$ and block sizes $N_{k+1}\le sN_k$, $s<2$;

and it fails, so no $p_0>0$ has $p_k\to0$, when $c_k\ge\alpha\beta^{2^k}$ with $\alpha>0$,
$\beta>1$, or $c_k\ge\alpha\beta^{N_k}$ with $\alpha>0$, $N_k\ge2^k$ and $\beta>1$.

*Proof.* The closed form follows by induction. If $A_k\le M^{2^k}$, take $p_0<1/M$; then
$p_k\le(p_0M)^{2^k}\to0$. Conversely, if $p_k\to0$ then $p_k<1$ for $k\ge K$, so
$A_k<(1/p_0)^{2^k}$ there; take $M\ge\max(1/p_0,1,A_0,\dots,A_{K-1})$, using $M^{2^k}\ge M$ for
$M\ge1$.

In each positive case write $A_k=\prod_{j<k}c_j^{2^{k-1-j}}$. (1) $A_k\le C'^{2^k-1}\le C'^{2^k}$
with $C'=\max(C,1)$. (2) The exponent of $\beta$ is $\sum_{j<k}2^{k-1-j}(j+1)\le2^k\sum_{j\ge0}
(j+1)2^{-j-1}=2^{k+1}$, so $A_k\le(\alpha\beta^2)^{2^k}$; and $(k+1)^2\le4^{k+1}$. (3) The exponent
of $\beta$ is $E_k$ with $E_0=0$, $E_{k+1}=2E_k+N_k$, and induction with $N_{k+1}\le sN_k$ gives
$E_k+N_k/(2-s)\le2^kN_0/(2-s)$, so $A_k\le(\alpha\beta^{N_0/(2-s)})^{2^k}$.

For the negative case with $c_j=\alpha\beta^{2^j}$ exactly, induction gives
$(\alpha A_k)^2=(\alpha^2\beta^k)^{2^k}$, so $A_k^{1/2^k}$ grows like $\beta^{k/2}$ and no $M$
bounds it; larger $c_k$ give larger $A_k$. The block-size case reduces to it since
$\beta^{N_k}\ge\beta^{2^k}$. $\square$

Lean: `fm/lean/Math/Computation/QcConcatenation.lean::concv_eq_amp`,
`fm/lean/Math/Computation/QcConcatenation.lean::threshold_region_iff`,
`fm/lean/Math/Computation/QcConcatenation.lean::region_empty_iff`,
`fm/lean/Math/Computation/QcConcatenation.lean::ampBounded_of_bounded`,
`fm/lean/Math/Computation/QcConcatenation.lean::bounded_overhead_goesToZero`,
`fm/lean/Math/Computation/QcConcatenation.lean::ampBounded_of_geom`, `fm/lean/Math/Computation/QcConcatenation.lean::ampBounded_poly`,
`fm/lean/Math/Computation/QcConcatenation.lean::ampBounded_of_sizes`, `fm/lean/Math/Computation/QcConcatenation.lean::blockExp_le`,
`fm/lean/Math/Computation/QcConcatenation.lean::dexp_not_ampBounded`,
`fm/lean/Math/Computation/QcConcatenation.lean::dexp_region_empty`,
`fm/lean/Math/Computation/QcConcatenation.lean::sizes_not_ampBounded`, `fm/lean/Math/Computation/QcConcatenation.lean::amp_dexp_sq`.

### 2.5 Viability needs every requirement

DAG node: `QCV-VIABILITY-NEEDS-ALL-REQUIREMENTS`

**Proposition.** For $q_0\ge0$, $g<1$, $\kappa>0$ and $c_k\ge0$, the backlog is bounded and some positive
physical rate has $p_k\to0$ if and only if $r\ge\lambda/((1-g)\kappa)$ and $A_k\le M^{2^k}$ for
some $M>0$. If $\lambda>0$, without supply the backlog is unbounded, and with $g\ge1$ it is unbounded for every
nonnegative repair rate $\mu=\kappa r$. An error profile with $p_{k+1}\ge c_kp_k^2$, $c_k\ge\alpha\beta^{2^k}$, $\alpha>0$, $\beta>1$,
$p_0>0$ does not tend to zero.

*Proof.* The equivalence is the conjunction of §2.1 and §2.4. The two backlog statements are
§2.1. For the profile, induction gives $p_k\ge p'_k$, where $p'$ solves the recurrence with
equality from $p_0$, because squaring is monotone on non-negative numbers; by §2.4 $p'_k$ does
not tend to zero, so neither does $p_k$. $\square$

Lean: `fm/lean/Studies/QcSelfObstruction.lean::model_viable_iff`,
`fm/lean/Studies/QcSelfObstruction.lean::not_viable_without_supply`,
`fm/lean/Studies/QcSelfObstruction.lean::not_viable_unit_gain`,
`fm/lean/Studies/QcSelfObstruction.lean::not_viable_dexp_profile`,
`fm/lean/Studies/QcSelfObstruction.lean::level_error_ge`.

### 2.6 Noisy histories contract the trace distance exactly

DAG node: `QCV-NOISY-HISTORY-TRACE-DISTANCE-DECAY`

**Proposition.** For complex $d\times d$ matrices with $d\ge1$, let $\|X\|=\sup_U|\operatorname{tr}(UX)|$ over
unitaries $U$, and $\Delta_p(\rho)=(1-p)\rho+p\operatorname{tr}(\rho)I/d$. For $p\le1$ and
$\operatorname{tr}\rho=\operatorname{tr}\sigma$,
$\|\Delta_p(\rho)-\Delta_p(\sigma)\|=(1-p)\|\rho-\sigma\|$. Along a history of unitaries $V_i$
followed by depolarizing at rates $p_i\in[0,1]$, the distance is multiplied by
$\prod_i(1-p_i)$, which is at most $(1-p)^t$ if every $p_i\ge p$; and
$(1-p)^t\le1/(1+pt)$ for $p\in[0,1]$.

*Proof.* The supremum is finite since $|\operatorname{tr}(UX)|\le\sum_{ij}|X_{ij}|$. With equal
traces the identity terms cancel, so the difference is $(1-p)(\rho-\sigma)$ and $1-p\ge0$ comes
out of the supremum. Conjugation by a unitary $V$ does not change the supremum, since
$\operatorname{tr}(UVXV^*)=\operatorname{tr}((V^*UV)X)$ and $U\mapsto V^*UV$ is a bijection of the
unitary group; it also keeps traces equal. Induct along the history. Finally
$(1+pt)(1-p)^t\le(1+p)^t(1-p)^t=(1-p^2)^t\le1$ by Bernoulli's inequality. $\square$

For $0<p\le1$ and $\delta>0$, $(1-p)^t\le\delta$ once $t\ge(1/\delta-1)/p$: noise erases the record of the initial state at
a rate fixed by $p$, whatever the unitaries.

Lean: `fm/lean/Math/QuantumInfo/QcEntropySink.lean::tn`, `fm/lean/Math/QuantumInfo/QcEntropySink.lean::tn_smul`,
`fm/lean/Math/QuantumInfo/QcEntropySink.lean::tn_conj`, `fm/lean/Math/QuantumInfo/QcEntropySink.lean::pairingSet_bddAbove`,
`fm/lean/Math/QuantumInfo/QcEntropySink.lean::depol_dist`, `fm/lean/Math/QuantumInfo/QcEntropySink.lean::noisyStep_dist`,
`fm/lean/Math/QuantumInfo/QcEntropySink.lean::run_dist`, `fm/lean/Math/QuantumInfo/QcEntropySink.lean::run_dist_le`,
`fm/lean/Math/QuantumInfo/QcEntropySink.lean::decay_le_inv`, `fm/lean/Math/QuantumInfo/QcEntropySink.lean::decay_below`.

### 2.7 The qubit case on Bloch vectors

DAG node: `QCV-QUBIT-BLOCH-DECAY-EXACT`

**Proposition.** For rational Bloch vectors and noisy steps $r\mapsto(1-p)Rr$ with rational
rotations ($R^{\mathsf T}R=I$), the squared distance of two runs is multiplied by
$\prod_i(1-p_i)^2$, so it is at most $((1-p)^2)^t$ times the initial one when every
$p_i\in[p,1]$. Moreover $(v\cdot\vec\sigma)^2=(v\cdot v)I$, so the difference of two qubit states
with Bloch vectors $r,s$ has both singular values equal to $|r-s|/2$.

*Proof.* $|(1-p)R(r-s)|^2=(1-p)^2(r-s)^{\mathsf T}R^{\mathsf T}R(r-s)=(1-p)^2|r-s|^2$; induct. The
Pauli matrices square to $I$ and anticommute pairwise, so the cross terms of $(v\cdot\vec\sigma)^2$
cancel. The difference of the states is $\tfrac12(r-s)\cdot\vec\sigma$, a Hermitian matrix whose
square is $\tfrac14|r-s|^2I$, so its eigenvalues are $\pm|r-s|/2$. $\square$

Lean: `fm/lean/Math/QuantumInfo/QcEntropySink.lean::sqDist_runB`, `fm/lean/Math/QuantumInfo/QcEntropySink.lean::sqDist_runB_le`,
`fm/lean/Math/QuantumInfo/QcEntropySink.lean::sqDist_stepB`, `fm/lean/Math/QuantumInfo/QcEntropySink.lean::rot_dot`,
`fm/lean/Math/QuantumInfo/QcEntropySink.lean::blochMat_sq`.

## 3. Authorization

### 3.0 Definitions

A predicate $P$ on a set $X$ is *decided* by $d:X\to\mathrm{Bool}$ if $d(x)=\mathrm{true}\iff P(x)$.
A class of allowed deciders has *no total decider* for $P$ if no allowed $d$ decides it. A
*terminalizer* sends each proposal to one of *authorized*, *rejected*, *unresolved*. It is
*acceptance-sound* if authorized implies valid, *acceptance-complete* if valid implies
authorized, *rejection-sound* if rejected implies not valid, and *closed* if it never returns
unresolved. Its *acceptance bit* is true exactly on authorized proposals.

### 3.1 Class-relative transport

DAG nodes: `AUTHF-CLASS-RELATIVE-TRANSPORT` `AUTH-G5A-CLASS-RELATIVE-TRANSPORT` `AUTHF-MATHLIB-HALTING-BRIDGE`

**Proposition.** Let $m:H\to X$ satisfy $h(x)\iff\mathrm{valid}(m(x))$, and suppose that $a\circ m$
is an allowed source decider whenever $a$ is an allowed proposal decider. If the source predicate
has no allowed total decider, neither does validity. With the computable functions as the allowed
class on both sides and $m$ computable, the closure hypothesis holds, and for the source predicate
"code $c$ halts on input $n$" the conclusion holds.

*Proof.* If $a$ decides validity, $a\circ m$ decides $h$, since $a(m(x))=\mathrm{true}\iff
\mathrm{valid}(m(x))\iff h(x)$, and it is allowed. Computable functions are closed under
composition, and the halting predicate has no computable decider (Mathlib). $\square$

Lean: `fm/lean/Authorization/AuthIncompleteness/GlobalLift.lean::AuthorizationIncompleteness.GlobalComputabilityLift.Decides`,
`fm/lean/Authorization/AuthIncompleteness/GlobalLift.lean::AuthorizationIncompleteness.GlobalComputabilityLift.NoTotalDecider`,
`fm/lean/Authorization/AuthIncompleteness/GlobalLift.lean::AuthorizationIncompleteness.GlobalComputabilityLift.ValidityReduction`,
`fm/lean/Authorization/AuthIncompleteness/GlobalLift.lean::AuthorizationIncompleteness.GlobalComputabilityLift.ClosedUnderReduction`,
`fm/lean/Authorization/AuthIncompleteness/GlobalLift.lean::AuthorizationIncompleteness.GlobalComputabilityLift.total_authorizer_yields_source_decider`,
`fm/lean/Authorization/AuthIncompleteness/GlobalLift.lean::AuthorizationIncompleteness.GlobalComputabilityLift.no_source_decider_blocks_total_authorizer`,
`papers/foundations/authorization_incompleteness/evidence/original/formal/global_computability_lift_models.lean::AuthorizationIncompleteness.GlobalComputabilityLift.no_source_decider_blocks_total_authorizer`,
`papers/foundations/authorization_incompleteness/evidence/original/formal/global_computability_lift_models.lean::AuthorizationIncompleteness.GlobalComputabilityLift.total_authorizer_yields_source_decider`,
`fm/lean/Authorization/AuthIncompleteness/MathlibBridge.lean::AuthorizationIncompleteness.MathlibBridge.halting_has_no_computable_decider`,
`fm/lean/Authorization/AuthIncompleteness/MathlibBridge.lean::AuthorizationIncompleteness.MathlibBridge.computable_closed_under_computable_reduction`,
`fm/lean/Authorization/AuthIncompleteness/MathlibBridge.lean::AuthorizationIncompleteness.MathlibBridge.no_computable_authorizer_of_computable_reduction`,
`fm/lean/Authorization/AuthIncompleteness/MathlibBridge.lean::AuthorizationIncompleteness.MathlibBridge.halting_transport_instance`.

### 3.2 Terminal verdicts

DAG nodes: `AUTHF-TERMINAL-ACCEPT-BIT` `AUTHF-TERMINAL-CLOSED-TWO-SIDED` `AUTH-G5C-TERMINALIZATION-CONSEQUENCE` `AUTHF-TERMINAL-BOOL-FIXTURE`

**Proposition.**

1. The acceptance bit of an acceptance-sound and acceptance-complete terminalizer decides
   validity.
2. A rejection-sound, closed terminalizer is acceptance-complete.
3. Hence, if the acceptance bit is allowed and validity has no allowed total decider, no
   terminalizer is both acceptance-sound and acceptance-complete, and none is acceptance-sound,
   rejection-sound and closed.
4. On $\mathrm{Bool}$ with validity equal to the bit, sending true to authorized and false to
   rejected has all four properties.

*Proof.* (1) Soundness and completeness say authorized $\iff$ valid. (2) A valid proposal is not
rejected (rejection-soundness) and not unresolved (closure), so it is authorized. (3) follows from
(1) and (2). (4) Check the two cases. $\square$

The fixture shows that the obstruction in (3) comes from the absence of an allowed decider, not
from the three-valued format.

Lean: `fm/lean/Authorization/AuthIncompleteness/Terminal.lean::AuthorizationIncompleteness.TerminalAuthorizationBoundary.acceptance_bit_true_iff`,
`fm/lean/Authorization/AuthIncompleteness/Terminal.lean::AuthorizationIncompleteness.TerminalAuthorizationBoundary.acceptance_bit_decides_of_sound_complete`,
`fm/lean/Authorization/AuthIncompleteness/Terminal.lean::AuthorizationIncompleteness.TerminalAuthorizationBoundary.no_total_decider_blocks_sound_complete_authorization`,
`fm/lean/Authorization/AuthIncompleteness/Terminal.lean::AuthorizationIncompleteness.TerminalAuthorizationBoundary.closed_two_sided_terminalization_is_acceptance_complete`,
`fm/lean/Authorization/AuthIncompleteness/Terminal.lean::AuthorizationIncompleteness.TerminalAuthorizationBoundary.no_total_decider_blocks_closed_two_sided_terminalization`,
`fm/lean/Authorization/AuthIncompleteness/Terminal.lean::AuthorizationIncompleteness.TerminalAuthorizationBoundary.finite_closed_terminalizer_remains_possible`,
`fm/lean/Authorization/AuthIncompleteness/Terminal.lean::AuthorizationIncompleteness.TerminalAuthorizationBoundary.boolTerminalize`,
`fm/lean/Authorization/AuthIncompleteness/Terminal.lean::AuthorizationIncompleteness.TerminalAuthorizationBoundary.boolValidity`,
`papers/foundations/authorization_incompleteness/evidence/original/formal/terminal_authorization_boundary_models.lean::AuthorizationIncompleteness.TerminalAuthorizationBoundary.acceptance_bit_decides_of_sound_complete`,
`papers/foundations/authorization_incompleteness/evidence/original/formal/terminal_authorization_boundary_models.lean::AuthorizationIncompleteness.TerminalAuthorizationBoundary.no_total_decider_blocks_sound_complete_authorization`,
`papers/foundations/authorization_incompleteness/evidence/original/formal/terminal_authorization_boundary_models.lean::AuthorizationIncompleteness.TerminalAuthorizationBoundary.finite_closed_terminalizer_remains_possible`.

### 3.3 Reports that cannot decide

DAG nodes: `AUTHF-SELF-RECEIPT-TOY` `AUTHF-LOGICAL-EXTERNALITY` `AUTHF-TAPE-CONTROL-REPORTS` `AUTHF-TRANSITION-ADEQUACY`

**Proposition.** If a report $\pi$ takes the same value on two proposals with different validity,
no function of the report decides validity; the identity report always does. In particular:

1. for the one-bit packet with validity equal to its bit, the receipt into the one-point set does
   not decide validity, and the identity receipt does;
2. a presentation with the identity report admits a report-only authorization, and a presentation
   with a one-point report and two packets of different validity admits none, whether or not the
   source and evaluator sites coincide;
3. in the tape-control model, the control outcome and the always-unread report each take one value
   on two presentations that the content contract separates; and the same read token is given
   opposite verdicts by the two supplied semantic adapters;
4. on the four-configuration transition table, the identity report is adequate for the marked-cell
   contract, while the control-outcome report is not: the halted blank and halted marked
   configurations both report *stay* and the contract separates them.

*Proof.* The general statement is the factorization barrier: $a(\pi(x))=a(\pi(y))$ when
$\pi(x)=\pi(y)$. Items (1) to (4) exhibit the pair in each model; the identity report factors
validity through itself. The adapter claim in (3) is an evaluation of the two adapters. $\square$

So in these models physical separation of sites is neither needed nor sufficient: what matters is
whether the report separates proposals of different validity.

Lean: `fm/lean/Authorization/AuthIncompleteness/Core.lean::AuthorizationIncompleteness.self_receipt_splits_validity`,
`fm/lean/Authorization/AuthIncompleteness/Core.lean::AuthorizationIncompleteness.self_receipt_blocks_authorization`,
`fm/lean/Authorization/AuthIncompleteness/Core.lean::AuthorizationIncompleteness.complete_receipt_decides_toy_contract`,
`fm/lean/Authorization/AuthIncompleteness/Externality.lean::AuthorizationIncompleteness.LogicalExternalityModels.physical_separation_neither_needed_nor_sufficient_for_toy_authorization`,
`fm/lean/Authorization/AuthIncompleteness/Externality.lean::AuthorizationIncompleteness.LogicalExternalityModels.coLocatedComplete_can_authorize`,
`fm/lean/Authorization/AuthIncompleteness/Externality.lean::AuthorizationIncompleteness.LogicalExternalityModels.separatedCollapsed_cannot_authorize`,
`fm/lean/Authorization/AuthIncompleteness/TapeControl.lean::AuthorizationIncompleteness.TapeControlModels.same_halt_control_blocks_control_only_decider`,
`fm/lean/Authorization/AuthIncompleteness/TapeControl.lean::AuthorizationIncompleteness.TapeControlModels.unread_report_blocks_content_decider`,
`fm/lean/Authorization/AuthIncompleteness/TapeControl.lean::AuthorizationIncompleteness.TapeControlModels.same_read_token_allows_distinct_semantic_adapters`,
`fm/lean/Authorization/AuthIncompleteness/TapeControl.lean::AuthorizationIncompleteness.TapeControlModels.shared_halt_control_splits_content_contract`,
`fm/lean/Authorization/AuthIncompleteness/TapeTransition.lean::AuthorizationIncompleteness.TapeTransitionInvariantModels.full_configuration_report_adequate_for_marked_cell_contract`,
`fm/lean/Authorization/AuthIncompleteness/TapeTransition.lean::AuthorizationIncompleteness.TapeTransitionInvariantModels.full_configuration_report_admits_marked_cell_decider`,
`fm/lean/Authorization/AuthIncompleteness/TapeTransition.lean::AuthorizationIncompleteness.TapeTransitionInvariantModels.control_report_not_adequate_for_marked_cell_contract`,
`fm/lean/Authorization/AuthIncompleteness/TapeTransition.lean::AuthorizationIncompleteness.TapeTransitionInvariantModels.shared_stay_control_blocks_control_only_contract_decider`.

### 3.4 Finite fixtures

DAG nodes: `AUTHF-HALT-NOT-POLICY` `AUTHF-PD-EXTENSION-NONUNIQUE` `AUTHF-TRANSITION-INVARIANTS` `AUTHF-REPLAY-BOUND-SUBMISSION`

**Proposition.**

1. In the direct machine model, the tape-control model and the replay model, a halted or verified
   outcome receives different terminal values from two supplied policies (accept halted against
   leave all open; accept halt against reject all; authorize on verified against leave verified
   open).
2. Over the two-mark Boolean analogue of a primitive difference, the identity extension and the
   rejecting extension give different validity and terminal values at the same carrier point.
3. The four-configuration transition table maps every configuration to one that the
   clean-terminal contract accepts, so it preserves that contract. It does not preserve the
   marked-cell contract: the running marked configuration is accepted and its successor, the
   running blank configuration, is not.
4. In the finite replay model, if replay of a receipt on an observed submission returns
   *replayed*, the observed submission is the one bound in the receipt.

*Proof.* (1) to (3) are checks of finitely many cases. (4) Replay first compares the observed
submission with the bound one and returns *replayed* only in the equal branch. $\square$

Items (1) and (2) say that the syntax (a halt, a verified replay, a primitive difference) is
compatible with more than one policy, so the policy is an additional declaration.

Lean: `fm/lean/Authorization/AuthIncompleteness/DirectTM.lean::AuthorizationIncompleteness.DirectTuringMachineModels.syntactic_halt_does_not_select_direct_machine_policy`,
`fm/lean/Authorization/AuthIncompleteness/TapeControl.lean::AuthorizationIncompleteness.TapeControlModels.syntactic_halt_does_not_select_terminal_policy`,
`fm/lean/Authorization/AuthIncompleteness/Replay.lean::AuthorizationIncompleteness.ReplayPacketBindingModels.terminal_policy_is_not_selected_by_verification`,
`fm/lean/Authorization/AuthIncompleteness/PDModels.lean::AuthorizationIncompleteness.PrimitiveDifferenceModels.primitive_interface_has_distinct_authorization_extensions`,
`fm/lean/Authorization/AuthIncompleteness/PDModels.lean::AuthorizationIncompleteness.PrimitiveDifferenceModels.same_primitive_extensions_split_validity`,
`fm/lean/Authorization/AuthIncompleteness/PDModels.lean::AuthorizationIncompleteness.PrimitiveDifferenceModels.same_primitive_extensions_split_policy`,
`fm/lean/Authorization/AuthIncompleteness/TapeTransition.lean::AuthorizationIncompleteness.TapeTransitionInvariantModels.transition_preserves_clean_terminal_contract`,
`fm/lean/Authorization/AuthIncompleteness/TapeTransition.lean::AuthorizationIncompleteness.TapeTransitionInvariantModels.marked_contract_countertrace`,
`fm/lean/Authorization/AuthIncompleteness/TapeTransition.lean::AuthorizationIncompleteness.TapeTransitionInvariantModels.transition_does_not_preserve_marked_cell_contract`,
`fm/lean/Authorization/AuthIncompleteness/Replay.lean::AuthorizationIncompleteness.ReplayPacketBindingModels.replayed_status_requires_bound_submission`,
`fm/lean/Authorization/AuthIncompleteness/Replay.lean::AuthorizationIncompleteness.ReplayPacketBindingModels.replay`.

### 3.5 The direct machine model and its token code

DAG nodes: `AUTHF-DTM0-HALT-IFF-STATE` `AUTHF-DTM1-ROUNDTRIP` `AUTH-DTM1-TOKEN-CODE-ROUNDTRIP`

**Proposition.** In the direct machine model, a step returns *halted* exactly when the
configuration's state is the machine's halt state, and execution then returns *halted* at every
fuel budget. Encode a machine as its halt-state token followed by one five-token frame per rule
(state, scanned tag, next state, written tag, move tag). Decoding the encoding returns the
machine. The decoder, which must consume its whole input, rejects the empty list, a truncated
frame, an invalid symbol tag and an invalid move tag.

*Proof.* The step function tests the halt state first. Execution at fuel $f+1$ performs a step,
which is halted, and at fuel $0$ the halt test also applies; induct on the fuel. The tag codes
for symbols and moves round-trip by cases. The frame decoder reads five tokens and recurses, so
induction on the rule list gives $\mathrm{decode}(\mathrm{encode}(\mathit{rules}))=\mathit{rules}$,
and prefixing the halt token gives the machine. The four rejections are evaluations on the
fixtures $[\,]$, $[0,0,0,1]$, $[0,0,2,1,0,0]$ and $[0,0,0,1,0,3]$. $\square$

Lean: `fm/lean/Authorization/AuthIncompleteness/DirectTM.lean::AuthorizationIncompleteness.DirectTuringMachineModels.step_halted_iff_declared_halt`,
`fm/lean/Authorization/AuthIncompleteness/DirectTM.lean::AuthorizationIncompleteness.DirectTuringMachineModels.execute_halted_of_declared_halt`,
`fm/lean/Authorization/AuthIncompleteness/TokenCode.lean::AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.decodeMachine_encodeMachine`,
`fm/lean/Authorization/AuthIncompleteness/TokenCode.lean::AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.decodeRules_encodeRules`,
`fm/lean/Authorization/AuthIncompleteness/TokenCode.lean::AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.decodeTapeSymbol_encodeTapeSymbol`,
`fm/lean/Authorization/AuthIncompleteness/TokenCode.lean::AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.decodeMove_encodeMove`,
`papers/foundations/authorization_incompleteness/evidence/original/formal/direct_turing_machine_token_code_models.lean::AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.decodeMachine_encodeMachine`,
`papers/foundations/authorization_incompleteness/evidence/original/formal/direct_turing_machine_token_code_models.lean::AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.empty_machine_code_is_rejected`,
`papers/foundations/authorization_incompleteness/evidence/original/formal/direct_turing_machine_token_code_models.lean::AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.truncated_rule_code_is_rejected`,
`papers/foundations/authorization_incompleteness/evidence/original/formal/direct_turing_machine_token_code_models.lean::AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.invalid_symbol_tag_is_rejected`,
`papers/foundations/authorization_incompleteness/evidence/original/formal/direct_turing_machine_token_code_models.lean::AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.invalid_move_tag_is_rejected`.

# U0 to a Bit

AuthorityEffect: None.

The notes were read from the snapshots mapped by [`source_pin_manifest.json`](_encyclopedia_intake/source_pin_manifest.json) at commit `9a4cf3ec08b886775fef538e391a5ba0bdb8350e` (with the five `experiments/z_jhc/*.md` Reader E intake files pinned at `fa12cfefa81d5aaa00d358686b4e203f7fdab9dc`). The names `dag_derivations` and `owe_05_bundle` are intake names. Those trees are not directories in this pull request. `classical_computation_definitions.md` is in this tree, and its bytes match the textbook-audit receipt. This collation is not a certified definition and not a Lean proof.

The files do not contain a derivation from the inscription `<>` to a bit. Each block states what one file contains and stops there. The breaks are listed at the end. They are not filled.

## The inscription

The inscription `<>` is received as a mark. `tfq_2600_comp_mark_admission_gap.md` states that the inscription alone does not specify a carrier, an identity convention, an alphabet, a rewriting rule, or a resource supply, and that no new Lean theorem is claimed.

`der_9143_first_things.md` states a conditional floor, not a derivation from the token. Under the constructive host, a supplied type `X` has one exchangeable two-ended occurrence when `TwoPointCarrier X := ∃ a b : X, a ≠ b ∧ ∀ x, x = a ∨ x = b`. Given a proof of that proposition, the exact token is associated with the unique class of pair labels up to exchange. Given a floor `p : U0`, it is associated with the unique orbit of the supplied partner. `inscription_underdetermines_floor` refutes any `String → Bool` classifier that sees only the literal token and decides, for every supplied `X`, whether `Ends X` is inhabited. A byte grammar or a custody receipt gives no reason to supply an instance of the floor. OWE-05 remains open.

## One unordered occurrence

`dag_derivations/01_pregenesis/owe_05/review.md` states the comparison that was checked. For one unordered occurrence, the earliest checked claim is that a supplied carrier is covered by two distinct ends, propositionally, and one symmetric irreflexive covering edge gives the same distinction. For operating on ends, the review keeps the free partner and one-orbit coverage of DER-800. The same token can be paired with `Unit` or with `Bool`, and only the latter has a free orbit.

## The bytes `3C 3E`

`der_9148_boundary_receipt.md` recognizes the bytes `3C 3E` and emits the existing supply event. Every other frame of length at most two is refused. The audit still requires a supplied boundary and frame. Licensing the association of that mark with a two-ended carrier or with `U0` remains OWE-05.

`der_9149_receipt_admission.md` interprets that frame in a supplied carrier by a total report `X → Bool` with one occupant in each fiber, with the same supplied scope identifier on the receipt and the report. Of 744 cases, four pass. The result is a sufficient policy over supplied data. OWE-05 remains open for a license that starts from the mark itself.

## Two readings of byte 0

`owe_05_bundle/dag_owe_05_occurrence_license/mark_byte_positions.md` assumes the carrier `X = Bool` and the report-binding terms. Two interpretations keep the same accepted frame and assign opposite occupants to byte 0. Any decoder correct on one returns `false`. Any decoder correct on the other returns `true`. One binary answer naming the occupant at byte 0 separates the rows. The file says this one-bit bound does not pay for establishing the carrier or the binding on an arbitrary carrier. OWE-05 remains open at that act.

## A bit named from a supplied edge

`owe_05_bundle/codex_omega_one/OmegaOne.agda` defines `Bit` as `zero` and `one`. Given irreflexivity, reversal, a unique neighbor, and an `Edge` record that already names two endpoints in order, every walk from the seed's first endpoint ends at one of those two endpoints. If a path from the seed reaches every occupant, the module builds inverse maps `name : X → Bit` and `occupant : Bit → X`. The comment states that the zero of `name` is the first endpoint supplied in the seed, that the theorem takes no byte receipt, and that it supplies no rule reading an occurrence of `<>` as any of those data. A second disjoint two-cycle shows that dropping connectivity leaves another component.

## A later map

`der_183_boole_from_difference.md` is a later map, not a step from the inscription. On a supplied two-slot carrier with decidable equality and a selected point `a`, reading `a` as false gives mutually inverse maps to `Bool` that send the involution to `not`. Without the two-slot hypothesis the transfer fails.

## Codes of an alphabet already in hand

`der_184_binary_coding.md` and `tfq_1312_comp_c8_binary_coding.md` code a finite alphabet that is already in hand. They are two different width sentences.

For injective fixed-width coding of `N` letters into Bool strings, a code exists if and only if `N ≤ 2^w`, so at `N = 2^k` the exact width is `k`. The legacy width `clog N + 1` is one more than that letter-code floor.

The letter-by-letter code of width `clog 2 |alphabet| + 1` is an injective monoid homomorphism with `decodeWord`, including when the target alphabet is the two separated marks. That code is not an isomorphism of free monoids, and the file claims no simulation of a machine over the original alphabet.

`tfq_1313_comp_c8_minimality_fence.md` says two separated marks code the words of any finite alphabet and a blank is a third symbol, and that simulation by a machine over those two marks and a blank stays open. Minimality of composite `M0` is not claimed.

## Another use of "one-bit"

`der_9118_lggr_i_e14_one_bit_reconstruction.md` uses the words "one-bit" for a different object. For a supplied five-field defect packet, packet-plus-local equality and packet-plus-global equality are each equivalent to diagnostic equality, and either supplied absolute verdict determines the other. On a legal packet, global = local + delta. The executable comparison covers eight traces, 64 ordered pairs, and 8192 signed-i8 packet/bit inputs. The file says this is a supplied finite Boolean-verdict theorem, not evaluator adequacy and not physical reconstruction.

## Two replies, not checked theorems

`fugu.md` says `U0` is already the bare two-element distinction, that weaker specifications exist, and that no unique predecessor follows. On `H`, no symmetry-respecting deterministic update is irreversible. Under the minimality criterion stated there, unordered two-copy configurations give three configurations and a unique symmetry-respecting non-injective update whose relative behavior is equal, then different, then different. The original swap symmetry never breaks, and the directed transition is not forced to execute by `U0`.

`classical_computation_definitions.md` boxes a different sentence. `U0` supplies distinction and symmetry, but neither selection, direction, nor irreversibility, and `U1 = (H, swap, e)` is only a minimal reset/erase machine, not a programmable computer.

## Breaks

- The inscription does not determine a carrier. `inscription_underdetermines_floor` and `tfq_2600_comp_mark_admission_gap.md` say so, and OWE-05 is the open license.
- Exact receipt of `3C 3E` does not supply that license (`der_9148_boundary_receipt.md`, `der_9149_receipt_admission.md`).
- The propositional two-point floor does not yield executable endpoint data. `der_9143_first_things.md` leaves uniform extraction from a bare `Prop` premise open, and self-swap obstructs an exchange-invariant choice of one end.
- The one-bit separation of the two byte-0 readings in `mark_byte_positions.md` starts only after `X = Bool` and the binding terms are supplied.
- `OmegaOne.agda` names a bit only after an ordered edge and a covering path are supplied. It does not read `<>`.
- The map to `Bool` in `der_183_boole_from_difference.md` reads a supplied point `a` as false and uses decidable equality on the carrier. The exchange-invariant floor supplies neither that selected end nor that equality decision.
- The binary codes start from an admitted finite alphabet. The width `k` at `N = 2^k` and the width `clog 2 |alphabet| + 1` are different sentences. Neither file simulates the original machine on two marks and a blank.
- The verdict bit in `der_9118_lggr_i_e14_one_bit_reconstruction.md` is determined by a supplied defect packet and a supplied absolute verdict. It is not extracted from the mark or from `U0`.
- `fugu.md` and the Kimi reply describe a next structure only after an explicit directed update, or a new noninvertible endofunction, is allowed. Neither reply is a discharge, and neither produces a programmable computer.

# Live External Inspection Receipt (`2026-11-24`): `pequalnp.com`, `brilliant-hq/pequalnp-proofs`, and Wild Lean 4 / Rust Sources

- **AuthorityEffect:** None.
- **Inspection Window:** `2026-11-24` (`07:15Z`–`07:26Z`, with commit-SHA & license verification at `08:56Z`)
- **Methods:** Direct browser inspection of `https://pequalnp.com` (host-verified origin) and direct read-only GitHub API metadata, license, commit, and file reads across external Lean 4 and Rust repositories.
- **Relationship to Historical Receipt:** Companion to the unchanged historical [`perplexity_p_np_2026_11_23_receipt.md`](perplexity_p_np_2026_11_23_receipt.md) (`10,635` bytes, `57` lines, SHA-256 `6916ced23725c8362666da8b5c05679bf2f08eb9d40d96c563fb7120c57a2985`, preserved verbatim per `SHA256_MANIFEST.json`).
- **Target Obligation:** `OWE-51` (`COMP-P-VERSUS-NP-OPEN` — remains `OPEN`)

---

## 1. Live `pequalnp.com` & `brilliant-hq/pequalnp-proofs` Findings

- **Live dashboard observation (`https://pequalnp.com`, `2026-11-24T07:15Z`):**
  - Reported hour `19` of day `2` (launched `2026-11-22`): `1,477` of `2,676` lemmas checked (`275` in `library`, `949` in `meta_complexity`, `144` in `gct`, `80` in `proof_complexity`, `29` in `circuit_lower_bounds`, `0` public in `p_eq_np_search`), `10` refuted counterexamples in `/graveyard`, and **`P vs NP` still open** (all headline program targets remain open conjectures).
  - The `/how` documentation explicitly notes that kernel verification checks internal Lean consistency on project-defined types and does not establish equivalence to textbook informal definitions.
- **Companion GitHub repository (`https://github.com/brilliant-hq/pequalnp-proofs`):**
  - **License:** `Apache-2.0` (`LICENSE` at repository root).
  - **Toolchain & Mathlib:** `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577`.
  - **Pinned blueprint commit inspected (`QueryEvasion.lean`):** `2b6fa22c84152fa166864e3063b738dc25911ed9` (`2026-11-22T23:21:45Z`).
  - **Observed modules (`lean/PEqualNP/`):** `Defs/` (`Classes`, `Oracle`, `AffinePlane`, `HeptadCover`, `Expanders`, `Peelable`, `ProofComplexity*`, `Search{CP,RUP,SoS}`, `Gct`, `SyntacticMultilinear`, `ReadK`, `Pebble`), `Library` (`120` files: Cook–Levin `L-lib-031`, 3-SAT `L-lib-032`, Ladner `L-lib-019`, Algebrization query evasion `L-lib-063`–`077`, Natural Proofs `L-lib-035`/`074`/`086`/`087`), `ProofComplexity` (`73`), `Gct` (`102`), `MetaComplexity` (`120`), and `CircuitLowerBounds` (`29`).
  - **Direct source findings:** `PEqualNP/Defs/Oracle.lean` wraps Mathlib `Turing.FinTM2` with `open Classical in noncomputable def OracleTM2.step`, and `PEqualNP/Library/Helpers/QueryEvasion.lean` (`L-lib-063`, Aaronson–Wigderson 2009 Lemma 4.3) uses Mathlib `Field`, `MvPolynomial`, `Module.finrank`, and `classical`.
  - **Omega Codex core reconstruction:** Inspired by `L-lib-063` (`2b6fa22c8415`, `Apache-2.0`), `FromU0ToComputation.AlgebrizationQueryEvasion` reconstructs Aaronson–Wigderson Lemma 4.3 independently in zero-Mathlib, choice-free Lean `4.33.0` (`[propext, Quot.sound]`, zero `Classical.choice`).

---

## 2. Wild Lean 4 & Rust Source Radar (`atlas/external_lean_sources.md`)

Direct read-only GitHub API inspection on `2026-11-24` verified URLs, SPDX licenses, toolchains, and module trees across external Lean 4 and Rust repositories relevant to Omega Codex, cataloged in full at [`atlas/external_lean_sources.md`](../../../../atlas/external_lean_sources.md):

- **Lean 4 libraries:** `brilliant-hq/pequalnp-proofs` (`Apache-2.0`), `cslib-community/cslib-frontier` (`Apache-2.0`, superseding `complexitylib`), `leanprover/cslib` (`Apache-2.0`), `leanprover-community/physlib` (`Apache-2.0`, absorbing `Timeroot/Lean-QuantumInfo` `MIT`), `google-deepmind/formal-quantum-computation` (`Apache-2.0`, commit `489edc7039aa4cdded53724b39ea90e33d2c88b4`), `inQWIRE/LeanQuantum` (`MIT`), `anthropics/formal-math` (`Apache-2.0`, Palomar layout; `eth/` and `vp-vnp/` kept `REPORTED / UNCHECKED`), `teorth/pfr` (`Apache-2.0`), `google-deepmind/formal-conjectures` (`Apache-2.0`), and `leanprover-community/{mathlib4,aesop,duper}` (`Apache-2.0`).
- **Rust crates:** `egraphs-good/{egglog,egg}` (`MIT`), `pulseengine/ordeal` (`Apache-2.0`), `chrjabs/rustsat` (`MIT`), `c-cube/batsat` (`MIT`, verified in `src/batsat/Cargo.toml`), `cmpute/dashu` & `rust-num/num-rational` (`Apache-2.0`), `rust-or/good_lp` (`MIT`; default `coin_cbc` requires native CBC, pure-Rust requires `--no-default-features --features microlp`), `petgraph/petgraph`, `sparsemat/sprs`, `sarah-quinones/faer-rs`, `dimforge/nalgebra`, `tomchaplin/lophat` (`MIT`), `tensor4all/tensor4all-rs` (`MIT`), `qevedo/qevedo-simulator` (`MIT`), `circlefin/malachite` (`Apache-2.0`), with `mhogrefe/malachite` (`LGPL-3.0`) and `symbolica-dev/symbolica` (`NOASSERTION`) flagged under license review.

---

## 3. Claim Hygiene Summary

1. **What this receipt supports:** Direct browser inspection of `https://pequalnp.com` and direct GitHub API reads on `2026-11-24` confirm the repository URLs, licenses, toolchains, pinned commits (`2b6fa22c8415`, `489edc7039aa`), and module layouts recorded above and in [`atlas/external_lean_sources.md`](../../../../atlas/external_lean_sources.md), while leaving the historical `2026-11-23` receipt byte-identical.
2. **What this receipt does not support:** It does not audit individual theorem bodies outside the inspected files (`Classes.lean`, `Oracle.lean`, `Peelable.lean`, `L035.lean`, `L063.lean`, `QueryEvasion.lean`, `L074.lean`, and DeepMind `QFT/{States,Operators,QFT,Verification}.lean`), does not independently recover transient dashboard counters after the inspection window, and does not resolve `OWE-51`.
3. **Narrowest defensible claim:** As of `2026-11-24`, `brilliant-hq/pequalnp-proofs` (`Apache-2.0`) and the wider Lean 4 / Rust repositories cataloged in `atlas/external_lean_sources.md` expose concrete, permissively licensed blueprints usable via zero-Mathlib core reconstruction or quarantined `ExternalHosts` bridges.
4. **Next tests needed:** Reconstruct a finite cyclotomic `QFT` slice (inspired by `google-deepmind/formal-quantum-computation` `489edc7039aa` `Algorithms/QFT/`) and a finite Natural Proofs / Sumcheck core in zero-Mathlib Lean `4.33.0`.


# P, NP and the Exponential Time Hypothesis from Genesis: Search, Signs and Presentations

**Author:** Jeremy H. Carroll

**Date:** 2026-10-27

**Status:** Retained exploratory source, consolidated 2026-11-05. Read the
[current derivation](from_first_mark_to_quantum_computing.md) first. The ETH
announcement below remains reported and unchecked; it is not a premise of the
new DAG route. This manuscript has not received a fresh complete proof audit.

**License:** Creative Commons Attribution 4.0 International (CC-BY-4.0)

</div>

For a degree-three Boolean phase, the local bridge passes a parsimonious width-three formula and its bit length to a supplied counting procedure. The external time estimate also requires an implementation and a machine-cost argument. OWE-51 remains open. [Compiler, scaling and time terms](from_u0_to_computation_paper.md#49-signed-tensor-reframing)

## Introduction

The computation stage of the derivation DAG (`dag/derivation_dag.json`) proves in Lean that word
rewriting over admitted marks simulates Turing machines step for step, that one finite alphabet of
marks carries a universal machine, and that halting and normal-form reach are undecidable
([computation proofs](computation_proofs.md), §1). The fermion-sign stage records
signed sums, switching normal forms and an imported NP-hardness reduction
(the historical fermion-sign source). The present Codex formalization of the
integer signed-sum calculation is [DER-193](../../../../../dag/derivations/29_computation/der_193_signed_sum_count.md). This note asks what lies
between those two facts: where, in the passage from the empty mark $\langle\rangle$ to a universal
machine, the gap between finding and checking appears, why a sign appears as early as it does, and
what the reported refutation of the Exponential Time Hypothesis would and would not change.

Four questions are taken in turn.

1. Where does exponential search enter the Genesis regimes, and is the P/NP boundary visible in
   the regimes' own operations? (§§2–3)
2. Why does a sign appear so early, and why is the sign problem hard? (§4)
3. What would a subexponential algorithm for $k$-SAT do to signed sums, and to this programme? (§5)
4. Are P and NP properties of the world or of a family of presentations, and does any of this bear
   on computational irreducibility? (§§6–7)

**Labels.** Every result carries one of these labels, and nothing in this note changes a DAG
status.

| Label | Meaning |
|---|---|
| *Lean* | Proved in this repository's Lean; the DAG node and declarations are named. |
| *Mathlib* | A theorem of Mathlib, not exercised by this repository's Lean. |
| *Prose* | Proved here in writing, not in Lean. Small cases are checked by `atlas/computation_complexity_pvnp/checks/complexity_checks.py`. |
| *Imported* | A published theorem, cited and not proved here. |
| *Reported* | A claim announced by others and not checked by us. |
| *Conditional* | Follows from an imported or reported result by an argument given here. |
| *Conjecture* | A precise statement we believe and have not proved. |
| *Reading* | An interpretation. It is not a theorem and is not evidence. |

The checks run with `python -I atlas/computation_complexity_pvnp/checks/complexity_checks.py` from the repository
root (standard library only, under a second).

## 1. From $\langle\rangle$ to a universal machine

This section only collects what is already proved, so that later sections can cite it.

- *Lean.* $n$ marks can be admitted and pairwise separated with $n-1$ unary forms
  (`COMP-C1-CANONICAL-SEPARATED-ALPHABET`), and two marks suffice to code any finite alphabet
  injectively (`COMP-C8-BINARY-CODING`).
- *Lean.* Rewriting over the marks $\Gamma\sqcup\Lambda\sqcup\{\vdash,\dashv\}$ simulates a TM0
  machine one step for one step, forward and backward, and the machine halts exactly when a
  reachable word is irreducible (`COMP-C5-TM0-STEP-SIMULATION`, `COMP-C5-CLOSURES-HALTING`).
- *Lean.* A fixed machine $M_0$, compiled from Kleene's universal function, runs every program
  over one finite mark set ($1250$ tape marks plus finitely many state marks)
  (`COMP-C6-EVAL-HAS-A-CODE`, `COMP-C6-FINITE-MARKS`), and both its halting and its normal-form reach
  are not computable (`COMP-C7-MACHINE-HALTING-UNDECIDABLE`, `COMP-C7-NF-REACH-UNDECIDABLE`).
- *Lean.* Under a length bound $L$ reach is decidable by iterating successors over the
  $\sum_{i\le L}k^i$ words of length at most $L$ (`COMP-C3-BOUNDED-REACH-DECIDABLE`).

What is *not* derived matters as much. The universal machine needs words of unbounded length, and
in Genesis terms every new blank is an admitted datum, a host event. The closed Genesis system
saturates after at most $n(n-1)/2$ rounds (`PGW-ENDOGENOUS-DEMANDS-EXOGENOUS-PAYMENTS`, *Lean*),
and unbounded supply is an imported assumption, not a theorem (`COMP-C4-UNBOUNDED-SUPPLY-IMPORT`).
So the route $\langle\rangle\to$ UTM is proved *given* an exogenous supply of fresh marks and a
declared rule list. Everything below inherits that hypothesis.

## 2. Where exponential search enters

### 2.1 The brute-force bound is the size of the bounded word space

The decision procedure of §1 for bounded reach explores up to $\sum_{i\le L}k^i$ words, exponential
in $L$. That is the generic cost of *search* in these regimes: a question whose answer is a
witness word, or a path of rewriting steps, is settled by enumerating the space in which the
witness lives.

**Proposition 2.1** (*Prose*). Fix a finite rule list over $k$ marks. The problem "given words
$a,b$ and a number $t$ written in unary, does $a$ reach $b$ in at most $t$ steps?" is in NP.

*Proof.* A certificate is the list of at most $t$ intermediate words together with, for each step,
the rule used and the position of its left side. Each word has length at most
$|a|+t\cdot\max_{(l,r)}|r|$, so the certificate has size polynomial in $|a|+|b|+t$, and each step
is checked by comparing the words around the stated position. $\square$

**Proposition 2.2** (*Imported*). For suitable fixed rule lists this problem is NP-complete.
String rewriting with a step bound simulates nondeterministic Turing machines with a step bound,
and Cook–Levin then applies (Cook 1971; Book and Otto 1993 for semi-Thue systems). The Lean
simulation of §1 is for deterministic machines (Mathlib's TM0); the nondeterministic version is not
formalized here.

Writing $t$ in binary invalidates the preceding polynomial certificate-size
argument; it does not by itself establish nonmembership in NP. Length-bounded
reach is a different problem and is PSPACE-complete for suitable rule lists;
that classification alone does not separate it from NP without a complexity
class separation. Unbounded reach is undecidable for the machine-simulating
rule families of §1. Keep the encoding and the kind of bound explicit.

### 2.2 The certificate is the payment

**Reading.** NP is the class of questions whose positive answers have a short *exogenous*
witness and a polynomial-time *endogenous* check. In the Genesis vocabulary the witness is a
payment (a supplied tag, an admitted mark, a chosen path) and the check is replay. The proved
Genesis facts say that payments are not generated by the closed system
(`PGW-ENDOGENOUS-DEMANDS-EXOGENOUS-PAYMENTS`), and that when a refinement is needed its choice is
not determined by the regime (`PGW-FORCED-SEPARATION-LIFT-NOT-UNIQUE`,
the legacy Genesis proofs §1.1). P versus NP asks, in this reading, whether
every short payment that replay can verify can also be produced by a polynomial-time procedure.
This is a description of the question and does not bear on its answer.

### 2.3 What the executable Turing cost model adds

The abstract transport theorem in DER-191 distinguishes a computable map
from a map whose declared costs and output sizes have polynomial bounds. On finite
Boolean words the multi-tape model now instantiates the required pairing
operations and witness-length guard. Its P and NP membership equivalences
apply to the specified presentation change with two supplied polynomial
programs and a decoder left-inverse condition.

The exponential clock is one explicit terminating program with constant
empty output and at least 2^|x| executed transitions. This establishes
a program-level lower bound. A separation of language classes would
require a bound against every permitted decider for a language. That
question remains [OWE-51](../../../../atlas_claim_ledger.md#owe-51). The broader bridge remains [OWE-54](../../../../atlas_claim_ledger.md#owe-54).
[DER-191](../../../../../dag/derivations/29_computation/der_191_poly_time_classes.md) · [Multi-tape transport](../../../../../lean4/OmegaCodex/WitnessedPackageComposition.lean#L8332) · [Exponential clock](../../../../../lean4/OmegaCodex/WitnessedPackageComposition.lean#L8650)

## 3. The P/NP boundary inside a Genesis operation

The Genesis refinement step adds a tag to a report to resolve conflicting pairs
(the legacy Genesis proofs §1.4, `PG-REFINE-SEPARATES`, *Lean* for the
separation; the colouring criterion is *Prose* there). A tag with values in $\{0,1\}^b$ resolves a
conflict set $C$ exactly when the conflict graph $(A,C)$ has a proper colouring with $2^b$ colours. The current finite colouring correspondence is registered in [DER-192](../../../../../dag/derivations/29_computation/der_192_tag_colouring.md).

**Proposition 3.1** (*Prose* + *Imported*). Let the conflict graph have $n$ vertices and $m$ edges.

1. Deciding whether a one-bit tag exists is bipartiteness, decidable in $O(n+m)$ time by
   breadth-first two-colouring.
2. Deciding whether a two-bit tag exists is 4-colourability, which is NP-complete.
3. For every fixed $b\ge2$ deciding whether a $b$-bit tag exists is NP-complete.

*Proof.* (1) The colouring criterion of §1.4 with $2^1=2$ colours, and the standard
breadth-first test: colour a vertex, give each neighbour the other colour, and report failure on
an edge whose ends share a colour; an odd cycle is the only obstruction. (2), (3) $3$-colourability
is NP-complete (*Imported*: Karp 1972; Garey, Johnson and Stockmeyer 1976). Adding $q-3$ new
vertices adjacent to everything and to each other turns a $3$-colouring question into a
$q$-colouring question, so $q$-colourability is NP-hard for every fixed $q\ge3$, in particular for
$q=2^b$ with $b\ge2$. Membership in NP is the tag itself. $\square$

The checks confirm on 150 random graphs with at most six vertices that a one-bit tag exists exactly
when the graph is bipartite and a two-bit tag exactly when it is 4-colourable (computed by
exhaustive search).

So the boundary between polynomial time and NP-completeness (assuming P $\neq$ NP) is crossed
inside a single Genesis operation, between one and two bits of supplied tag. The odd-cycle
obstruction to a one-bit tag is the same obstruction as the odd frustrated cycle of §4: both are
the failure of a $\mathbb Z/2$-valued potential to exist around a cycle.

**Conditional 3.2.** Under ETH, no algorithm decides the existence of a two-bit tag in time
$2^{o(n)}$ on conflict graphs with $O(n)$ edges. (ETH implies that $3$-colouring of graphs with
$O(n)$ edges needs $2^{\Omega(n)}$ time; *Imported*: Impagliazzo, Paturi and Zane 2001; Cygan
et al. 2015, Chapter 14. The apex construction above with one apex vertex adds $n$ edges.)

## 4. The sign

### 4.1 Three places the sign appears, each forced by a minimal structure

In the proved Genesis material the sign appears three times, from three different minimal structures, none of them physical.

**(a) Orientation.** A relation $arb$ that is irreflexive need not be symmetric: the relation
$\{(0,1)\}$ on $\{0,1\}$ contains $arb$ and not $bra$ (`PG-GEN-IRREFLEXIVE-DISTINCT`, *Lean*,
the legacy Genesis proofs §2.1(4)). Once edge data are compared with potentials,
the coboundary of the triangle is $d_0g=(g_b-g_a,\ g_c-g_b,\ g_a-g_c)$, and traversing an edge
backwards contributes the negative of its value; the circulation $I(x)=x_{ab}+x_{bc}+x_{ca}$ is an
obstruction with values in $\mathbb Z$ (`PGW-SN-E12-CIRCULATION-FUNCTIONAL`, *Lean*, §6.1 there).
The sign here is the cost of reversing an oriented edge.

**(b) Cancellation.** In the twenty-second Genesis Ongoing seed an assertion $xry$ and an
assertion $xsy$ cancel. The multiplicity tables, which were natural numbers and could only rise,
are replaced by the excess $e_G(x,y)=M_r(x,y)-M_s(x,y)\in\mathbb Z$, and sameness of results is
equality of excess (`PGW-GO-H1-CANCELLATION-EXCESS`, *Lean*, §4.8 there). This is the
Grothendieck completion of the multiplicity monoid: the first seed in which an addition can undo an
addition is the first seed with signed weights, and the earlier no-return property for additions
fails there. The next two seeds add the gauge $e\mapsto e+g(x)-g(y)$
(`PGW-GO-H2-STATE-RAISING-GAUGE`) and holonomy around filled triples
(`PGW-GO-H3-TWIN-FILLS-HOLONOMY`), both *Lean*. Signed weights, a gauge and holonomy are exactly the
data of a signed graph modulo switching.

**(c) Exchange.** Once there are $n\ge2$ marks that the regime does not tell apart, the symmetric
group acts on them, and no point is fixed by every permutation (`PG-WDP-PROTECTED-QUESTIONS`,
*Lean*, §2.3 there).

**Proposition 4.1** (*Mathlib* + *Prose*). For $n\ge2$ the symmetric group $S_n$ has exactly two
homomorphisms to the multiplicative group $\mathbb C^\times$: the trivial one and the sign.

*Proof.* A homomorphism to an abelian group is constant on conjugacy classes, and all
transpositions are conjugate, so it sends every transposition to one value $\varepsilon$ with
$\varepsilon^2=1$. Transpositions generate $S_n$, so $\varepsilon=1$ gives the trivial
homomorphism and $\varepsilon=-1$ gives the sign. Mathlib's
`Equiv.Perm.eq_sign_of_surjective_hom` states the uniqueness of the sign among surjective
homomorphisms to $\mathbb Z^\times$. $\square$

The checks compute the commutator subgroup of $S_n$ for $n=2,\dots,5$ and find the alternating
group in each case, which is the same statement.

**Reading.** If exchanging two indistinguishable marks is recorded by a single scalar factor,
that factor is $+1$ for every exchange or the sign of the permutation; there is no third
one-dimensional option. Bosonic and fermionic bookkeeping are the two characters of $S_n$, and the
fermionic one is available as soon as a regime has two exchangeable marks. Nothing here explains
why nature uses the sign character for some particles; it explains why, once a scalar exchange
rule is wanted, the sign is one of only two candidates. The Fock-space realization of the sign
character and the Jordan–Wigner hop sign are recorded separately (`FSP-CAR-EXTERIOR-FOCK`, *Prose*;
`FSP-JORDAN-WIGNER-HOP-SIGN`, computationally checked on six modes).

So the answer offered here to "why so early" is that the sign is the smallest structure that
records each of orientation, cancellation and exchange. It is cheap to introduce and appears at
the first stage that has any of the three.

### 4.2 Balance is easy, the frustration index is hard

Write a sign on each edge of a finite graph additively, $x_e\in\mathbb Z/2$ ($1$ for negative).
Switching at a vertex set $s$ replaces $x$ by $x+d_0s$. A signing is *balanced* when it switches to
all-positive.

**Proposition 4.2** (*Lean*: `FSP-SWITCHING-NORMAL-FORM`). For a supplied spanning forest, every
switching class has a unique representative that vanishes on the forest, determined by the chord
signs; there are $2^{|E|-|V|+c}$ classes. In particular balance is decided in polynomial time: it
holds exactly when every chord closes a positive fundamental cycle.

The checks confirm on 200 random signed graphs with at most seven vertices that the chord test
agrees with exhaustive search over switchings.

The hard question is not membership in the balanced class but distance to it. Define the
*frustration index* $\Phi_1^{\mathbb F_2}(x)=\min_s\operatorname{wt}(x+d_0s)$, the fewest negative
edges in the switching class. This is the weighted $\ell^1$ obstruction $\Phi_1$ of the Genesis
cochain calculus (the legacy Genesis proofs §6) with unit weights and
coefficients $\mathbb F_2$, and it is the coset-leader weight of $x$ for the binary code
$\operatorname{im}d_0$ (`MAJ-PHI1-SYNDROME-DECODING`, *Conditional*).

**Proposition 4.3** (*Prose*). For the all-negative signing $x=\mathbf 1$ of a graph $G$,
$\Phi_1^{\mathbb F_2}(\mathbf 1)=|E|-\operatorname{maxcut}(G)$. Hence computing the frustration
index of signed graphs is NP-hard.

*Proof.* After switching at $s$, an edge $uv$ is negative exactly when $1+s_u+s_v=1$, that is, when
$s_u=s_v$, which is when the cut defined by $s$ does not separate $u$ and $v$. So the number of
negative edges is $|E|$ minus the size of that cut, and minimizing over $s$ gives the claim.
MAX-CUT is NP-hard (*Imported*: Karp 1972). $\square$

The checks confirm the identity on 200 random graphs with at most seven vertices. The frustration
index is the ground-state energy (up to an affine change) of the $\pm J$ Ising spin glass on $G$;
Barahona (1982, *Imported*) proved it NP-hard on three-dimensional grids and on planar graphs in a
field, and polynomial on planar graphs without a field.

### 4.3 The coefficient dichotomy

The same functional $\Phi_1$ with ordered coefficients is easy.

**Proposition 4.4** (*Lean* + *Imported*). Over $\mathbb Q$, $\Phi_1(c)=\min_g\sum_e\omega_e
|c_e-(d_0g)_e|$ equals the maximum of $c^{\mathsf T}y$ over circulations $y$ with $|y_e|\le\omega_e$,
both attained (`PGW-SN-E08-WEIGHTED-L1-DUALITY`, `L1-FRAMEWORK-KKT-CERT`, *Lean*), so it is a linear
programme and is computed in polynomial time (*Imported*: Khachiyan 1979). When $d_0$ is the
incidence matrix of a graph it is totally unimodular, so for integer $c$ and $\omega$ the optimum is
attained at an integer potential (*Imported*: Schrijver 1986, §19), and the problem is the dual of
a minimum-cost flow problem.

The checks confirm on random small graphs, with integer $c\in[-2,2]^E$ and unit weights, that the
best integer potential and the best integer circulation $y\in\{-1,0,1\}^E$ have equal value; by weak
duality this pins the rational optimum to the integer one on those instances.

**Reading.** On the same graph and the same cochain, $\Phi_1$ is a polynomial-time linear programme
when the coefficients are $\mathbb Z$ or $\mathbb Q$ and NP-hard when they are $\mathbb Z/2$. The
difference is convexity: an ordered group has a convex relaxation whose optimum is exact (duality
plus total unimodularity), and $\mathbb Z/2$ has no order and no such relaxation. The cancellation
of §4.1(b) lives in $\mathbb Z$; the sign of §4.1(c) lives in $\mathbb Z/2$. The proposal of this
note is that the sign problem is hard where the bookkeeping passes from $\mathbb Z$ to
$\mathbb Z/2$, and not before.

**Conjecture 4.5.** For the families of finite cochain windows of the Genesis calculus (graph and
2-complex incidence matrices with integer weights), exact $\Phi_1$ over $\mathbb Z$ or $\mathbb Q$
is in P, and exact $\Phi_1$ over $\mathbb Z/p$ for any prime $p$ is NP-hard on the family of
2-complexes. The first half follows from Proposition 4.4 for graphs and from linear programming in
general; the second is proved above only for $p=2$ on graphs.

### 4.4 The sign problem proper

The fermion sign problem is a statement about estimators, not about a single number. For a path
representation with weights $W(c)$, the average sign is $\langle\mathrm{Sign}\rangle=Z/Z_{\mathrm{abs}}$
(`FSP-AVERAGE-SIGN-DEFINITION`), and a relative error $\epsilon$ needs about
$(1-\langle\mathrm{Sign}\rangle^2)/(\epsilon^2\langle\mathrm{Sign}\rangle^2)$ samples
(`FSP-SIGN-ESTIMATOR-VARIANCE`, *Prose*). The repository's sign results fit the dichotomy above.

- *Lean.* A sign-reversing, weight-preserving involution cancels in pairs; zero signed mass does
  not require one (`FSP-INVOLUTION-PAIR-CANCELLATION`). This is the $\mathbb Z$-level, convex
  mechanism: cancellation by an explicit matching.
- *Imported.* Troyer and Wiese (2005): a polynomial-time estimator for the frustrated quantum
  model $-\sum J_{ij}\sigma^x_i\sigma^x_j$ at the stated temperature would give P $=$ NP
  (`FSP-TROYER-WIESE-REDUCTION`). The hard instances are exactly the frustrated $\pm J$ signings of
  §4.2.
- *Lean* (a refutation). The claimed dichotomy "every finite system either has a polynomial-time
  sign-eliminating involution or is NP-hard" is refuted: NP-hardness belongs to input families, and
  the free triangle has no equal-weight involution in its declared basis yet is solved by one-body
  diagonalization (`FSP-MASTER-DICHOTOMY-REFUTED`).
- *Imported.* Whether a local Hamiltonian can be made sign-free (stoquastic) by a local basis
  change is itself NP-hard to decide in general (Marvian, Lidar and Hen 2019; Klassen and Terhal
  2019 for two-local qubit Hamiltonians).
- *Open.* No efficient sampler or general solution is established here
  (`FSP-EFFICIENT-SAMPLING-OBLIGATIONS`).

**Reading.** The sign problem is a property of a presentation (a basis and a path expansion) of a
system, as the free triangle shows; finding a better presentation can itself be NP-hard. This
supports the view in §6 that hardness belongs to families of presentations and the translations
between them, and not to a single physical system.

## 5. Signed sums, counting, and the reported refutation of ETH

### 5.1 The hypothesis

**Definition.** The Exponential Time Hypothesis (Impagliazzo and Paturi 2001) states that there is
$\delta>0$ such that no algorithm decides $3$-SAT on $n$ variables in time $2^{\delta n}$. By the
sparsification lemma (Impagliazzo, Paturi and Zane 2001) it is equivalent to the statement that
$3$-SAT has no $2^{o(n)}$ algorithm, and it may be stated with $n$ the number of clauses instead.
ETH implies P $\neq$ NP; its failure does not imply P $=$ NP.

### 5.2 The report

*Reported.* On 2026-10-25 OpenAI announced that one of its systems had proved ETH false, with a
natural-language manuscript dated 2026-10-16 and a Lean formalization dated 2026-10-17, and that a
group including Russell Impagliazzo, Ramamohan Paturi and Ryan Williams would examine and explain
it (OpenAI 2026). As described in a public issue of the `complexitylib` project (cslib-community
2026), the formal statement gives, for each fixed $k\ge2$, one deterministic multi-tape machine that
outputs the exact number of satisfying assignments of a width-$k$ CNF on $n$ declared variables,
together with the satisfiability bit, in

$$C\,(L+1)^d\;2^{A\,n\,(\log\log(n+16))^2/\sqrt{\log(n+16)}}$$

steps, $L$ the encoding length, with polynomially bounded space. The listed technique is rational
interpolation over shared linear summaries, low-degree replacement forms, and counting common
zeros of sparse $\mathbb F_2$ polynomial systems lifted to $\mathbb Z$.

We have not read the manuscript in full, built the Lean, or checked that the formal statement is
ETH. Three cautions are on record. The `complexitylib` issue notes that the formal statement counts
declared rather than occurring variables, so a bridge to the standard parameter is still open, and
that the strongest form of the bound needs fixed clause density. The announcement mentions no peer
review. A Lean proof certifies the formal statement, not its match with the intended one.

Everything below about the reported theorem is labelled *Conditional* on it.

### 5.3 Signed sums are model counts

The cleanest form of a signed sum over $n$ binary choices is $S(p)=\sum_{x\in\{0,1\}^n}(-1)^{p(x)}$
for a polynomial $p$ over $\mathbb F_2$. For degree $2$ it is computed in polynomial time
(*Imported*: Dickson's normal form of quadratic forms; Ehrenfeucht and Karpinski 1990), which is
the counting core of the Gottesman–Knill theorem. For degree $3$ it is $\#\mathrm P$-hard, and it
equals, up to a power of $\sqrt2$, an amplitude of a circuit of Hadamard and controlled-controlled-$Z$
gates with $n$ Hadamard variables (*Imported*: Dawson et al. 2005; Montanaro 2017). Degree three is
therefore where the sign becomes a universal quantum amplitude.

**Proposition 5.1** (*Prose*). Let $p$ have degree at most $3$, no constant term and $m$ monomials
over $n$ variables (a constant term only changes the sign of $S(p)$). There is a CNF with clauses of width at most $4$, $n+2m$ variables and at most $8m+1$
clauses whose models are in bijection with $\{x:p(x)=0\}$. Hence
$S(p)=2\,\#\mathrm{models}-2^n$.

*Proof.* Introduce $y_j$ for the $j$-th monomial with clauses $\neg y_j\vee x_i$ for each of its
variables and $y_j\vee\bigvee_i\neg x_i$, which force $y_j=\prod_ix_i$. Introduce $z_1=y_1$ and
$z_j=z_{j-1}\oplus y_j$ by the four width-3 clauses of an exclusive or, and add the unit clause
$\neg z_m$. Every $x$ determines all $y$ and $z$, and the formula is satisfied exactly when
$z_m=p(x)=0$. Then $S(p)=\#\{p=0\}-\#\{p=1\}=2\#\{p=0\}-2^n$. $\square$

The checks confirm the identity, and the width bound, on 80 random polynomials with at most four
variables and three monomials.

**Conditional 5.2.** If the reported theorem holds for $\#4$-SAT at bounded clause density, then
$S(p)$ for degree-$3$ polynomials with $m=O(n)$ monomials is computed exactly in time
$2^{O(n(\log\log n)^2/\sqrt{\log n})}$, that is, in $2^{o(n)}$. Equivalently, exact amplitudes of
Hadamard–CCZ circuits with $h$ Hadamard gates and $O(h)$ CCZ gates would be computable in
$2^{o(h)}$ time, against the $2^h$ of the direct path sum.

*Argument.* Proposition 5.1 produces $n+2m=O(n)$ variables and $O(n)$ clauses of width at most $4$,
so the clause density is bounded. $\square$

What Conditional 5.2 would and would not do:

- It would falsify the counting versions of ETH and SETH, which some conditional lower bounds for
  strong classical simulation of quantum circuits assume (see Huang, Newman and Szegedy 2018), at
  least for circuits of linear size.
- It would not give a polynomial-time algorithm, would not make the sign problem tractable, and
  would not touch the estimator variance of §4.4. The bound is $2^{n^{1-o(1)}}$.
- It does not transfer directly to the frustration index of §4.2. Encoding "at most $K$ negative
  edges" as a bounded-width CNF needs a counting circuit with $\Theta(m\log m)$ auxiliary variables,
  which loses the $o(n)$ in the exponent. Whether MAX-CUT on bounded-degree graphs would also
  fall below $2^{\Omega(n)}$ is left open here.

### 5.4 What it would do to this programme

**Reading.** Most of this repository's statements are exact finite certificates (Lean proofs, exact
rational arithmetic, exhaustive enumeration), and none is conditional on ETH. The conditional
statements that cite hardness (`MAJ-PHI1-SYNDROME-DECODING`, `FSP-TROYER-WIESE-REDUCTION`) cite
NP-hardness, which a refutation of ETH does not affect. A search of the DAG for statements that
assume ETH or SETH finds none. So the reported result changes no DAG status. Its relevance is
direct only for §5.3: the signed sums that the fermion-sign stage studies are model counts, and the
reported technique is a model-counting technique over $\mathbb F_2$, the same coefficients as the
hard half of §4.3.

## 6. Intrinsic or a perspective of the presentation family?

**Proposition 6.1** (*Prose*, using *Lean* §1.6 of the Genesis proofs). Let presentations $P,Q$ of
the same finite objects be related by translations $f:P\to Q$ and $g:Q\to P$ that are computable in
polynomial time, change size polynomially, and satisfy $g\circ f=\mathrm{id}$ and
$f\circ g=\mathrm{id}$. Then a family of questions is in P (respectively NP) in presentation $P$ if
and only if the translated family is in P (respectively NP) in presentation $Q$.

*Proof.* Compose a decider (respectively a verifier) for one side with the translation. The round
trips are what make the two families the same questions (`PGW-FAITHFUL-DESCENT-ROUND-TRIP`, *Lean*:
a faithful common carrier exists exactly when the round trips close). $\square$

So within a family of presentations closed under polynomial-time faithful translation, P and NP
are invariants, not perspectives. Three things are not invariant.

1. **Finer exponents.** ETH and its relatives depend on the size measure: number of variables,
   number of clauses, or encoding length. The sparsification lemma makes the first two equivalent
   for $3$-SAT; the declared-versus-occurring variable caveat of §5.2 is a concrete case where the
   measure is the open point.
2. **The basis.** The sign problem depends on the basis and the path expansion (§4.4).
3. **The machine model.** The extended Church–Turing thesis, that every physically realizable
   computation is simulated with polynomial overhead by a probabilistic Turing machine, is a
   physical hypothesis. Quantum computation is the standard reason to doubt it: BQP contains
   factoring (Shor 1994), which is not known to be in BPP.

**Reading.** The question "why does the universe contain NP and P" splits in two. P and NP are
classes of question families about finite presentations, robust under every polynomial-time
change of presentation (Proposition 6.1), so they are not artefacts of one presentation. NP-hard
families appear in any setting that supplies, without bound, independent binary choices and local
checks on them. In Genesis these are exactly the exogenous payments of §2.2 and the tags of §3; the
closed system does not supply them, and the regimes with external supply do. Which side of the P/NP
line a *physical* question falls on depends on the third point above, which is a question about
physics and not about presentations.

## 7. Computational irreducibility

Computational irreducibility (Wolfram 2002) is the informal thesis that for many systems there is
no way to predict the state after $t$ steps substantially faster than running the $t$ steps. It is
not a single mathematical statement, so it cannot be refuted outright; specific formalizations can
be proved or refuted.

- *Lean.* For the universal regime of §1 there is no total computable predictor of normal-form
  reach (`COMP-C7-NF-REACH-UNDECIDABLE`). This is a proved form of irreducibility for long-run
  questions about universal systems.
- *Imported.* The time hierarchy theorem (Hartmanis and Stearns 1965) gives, unconditionally,
  problems decidable in time $t(n)$ and not in time $o(t(n)/\log t(n))$ on multitape machines: some
  computations have no substantial shortcut.
- *Imported.* The Blum speedup theorem (1967) gives computable functions with no fastest program,
  so "the irreducible computation" of such a function is not well defined.
- *Imported.* Some rules do have shortcuts: additive cellular automata such as rule 90 have closed
  forms by Lucas' theorem, giving the state at step $t$ in time polynomial in $\log t$ per cell.

**Reading.** A refutation of ETH concerns *search* over an exponential certificate space; it says
that one specific belief, that exhaustive search over $n$ binary choices cannot be beaten by much,
is wrong. Computational irreducibility concerns *simulation* of a given run. These are different
quantities, and an algorithm that beats brute-force search does not by that fact shortcut the
simulation of any system. Nothing proved or reported here refutes computational irreducibility, and
the first two items above prove weak forms of it. A real argument against the thesis would be a
theorem of the form "for a natural class of systems $X$, the state after $t$ steps is computable in
time $o(t)$", together with evidence that physical systems belong to $X$. The repository has no
such theorem; this is recorded as an open target.

**Conjecture 7.1** (a presentation-relative form). For the rewriting regimes of §1, whether the
$t$-step state of a family of runs has a shortcut depends on the presentation only up to
polynomial-time faithful translation (Proposition 6.1), so "irreducible" is meaningful for a family
of runs, not for a single run. A single finite run is always reducible: its result can be stored.

## 8. Ledger

| Claim | Label | Evidence |
|---|---|---|
| Rewriting over admitted marks is Turing-universal; halting and NF reach undecidable | Lean | `COMP-C5-*`, `COMP-C6-*`, `COMP-C7-*` |
| Unbounded supply of fresh marks | Imported assumption | `COMP-C4-UNBOUNDED-SUPPLY-IMPORT` |
| Step-bounded reach (unary $t$) in NP | Prose | Prop. 2.1 |
| Step-bounded reach NP-complete for some rule lists | Imported | Prop. 2.2 |
| One-bit tag in linear time, $b\ge2$-bit tag NP-complete | Prose + Imported | Prop. 3.1; checks |
| Signs from orientation, cancellation and exchange | Lean (a), (b); Mathlib + Prose (c) | §4.1; checks |
| Balance decided by chord signs | Lean | `FSP-SWITCHING-NORMAL-FORM` |
| Frustration index of the all-negative signing is $\lvert E\rvert-\mathrm{maxcut}$, so NP-hard | Prose + Imported | Prop. 4.3; checks |
| $\Phi_1$ over $\mathbb Q$ is an LP; integral on graphs | Lean + Imported | Prop. 4.4; checks |
| $\Phi_1$ over $\mathbb Z/p$ NP-hard on 2-complexes, every prime $p$ | Conjecture | Conj. 4.5 |
| ETH is false | Reported, unchecked | §5.2 |
| Degree-3 signed sums are $\#4$-SAT counts with $n+2m$ variables | Prose | Prop. 5.1; checks |
| Subexponential exact Hadamard–CCZ amplitudes at linear size | Conditional on the report | Cond. 5.2 |
| P and NP invariant under polynomial-time faithful translations | Prose | Prop. 6.1 |
| Computational irreducibility refuted | Not claimed | §7 |

**Candidate DAG nodes.** Propositions 3.1, 4.3, 5.1 and 6.1 and Conjecture 4.5 are candidates for
new nodes in the COMPUTATION and FERMION_SIGN stages, with Lean formalization of 3.1(1), 4.3 and 5.1
as the natural next step (each is a finite combinatorial statement). They are not added to the DAG
by this note.

## References

- R. V. Book and F. Otto, *String-Rewriting Systems*, Springer, 1993.
- F. Barahona, On the computational complexity of Ising spin glass models, *J. Phys. A* 15 (1982)
  3241–3253.
- M. Blum, A machine-independent theory of the complexity of recursive functions, *J. ACM* 14
  (1967) 322–336.
- S. A. Cook, The complexity of theorem-proving procedures, *STOC* 1971, 151–158.
- cslib-community, Port OpenAI's ETH refutation (subexponential #k-SAT) natively into complexitylib,
  issue 1226, https://github.com/cslib-community/complexitylib/issues/1226 (read 2026-10-27).
- M. Cygan et al., *Parameterized Algorithms*, Springer, 2015, Chapter 14.
- C. M. Dawson, H. L. Haselgrove, A. P. Hines, D. Mortimer, M. A. Nielsen and T. J. Osborne,
  Quantum computing and polynomial equations over the finite field $\mathbb Z_2$, *Quantum Inf.
  Comput.* 5 (2005).
- A. Ehrenfeucht and M. Karpinski, The computational complexity of (XOR, AND)-counting problems,
  ICSI technical report, Berkeley, 1990.
- M. R. Garey, D. S. Johnson and L. Stockmeyer, Some simplified NP-complete graph problems,
  *Theoret. Comput. Sci.* 1 (1976) 237–267.
- J. Hartmanis and R. E. Stearns, On the computational complexity of algorithms, *Trans. AMS* 117
  (1965) 285–306.
- C. Huang, M. Newman and M. Szegedy, Explicit lower bounds on strong quantum simulation,
  arXiv:1804.10368, 2018.
- R. Impagliazzo and R. Paturi, On the complexity of $k$-SAT, *J. Comput. Syst. Sci.* 62 (2001)
  367–375.
- R. Impagliazzo, R. Paturi and F. Zane, Which problems have strongly exponential complexity?,
  *J. Comput. Syst. Sci.* 63 (2001) 512–530.
- R. M. Karp, Reducibility among combinatorial problems, in *Complexity of Computer Computations*,
  1972, 85–103.
- L. G. Khachiyan, A polynomial algorithm in linear programming, *Soviet Math. Dokl.* 20 (1979)
  191–194.
- J. Klassen and B. M. Terhal, Two-local qubit Hamiltonians: when are they stoquastic?, *Quantum* 3
  (2019) 139.
- M. Marvian, D. A. Lidar and I. Hen, On the computational complexity of curing non-stoquastic
  Hamiltonians, *Nature Commun.* 10 (2019) 1571.
- A. Montanaro, Quantum circuits and low-degree polynomials over $\mathbb F_2$, *J. Phys. A* 50
  (2017) 084002.
- OpenAI, Building scientific understanding with academic communities,
  https://openai.com/index/building-scientific-understanding-with-academic-communities/ (read
  2026-10-27).
- A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986.
- P. W. Shor, Algorithms for quantum computation: discrete logarithms and factoring, *FOCS* 1994,
  124–134.
- M. Troyer and U.-J. Wiese, Computational complexity and fundamental limitations to fermionic
  quantum Monte Carlo simulations, *Phys. Rev. Lett.* 94 (2005) 170201.
- S. Wolfram, *A New Kind of Science*, Wolfram Media, 2002.


## GEMINI CARBON HIGH

1. What Is a Computation?
The plain version: Computation isn’t a Turing tape you get for free out of the box; it’s a sequence of finite local rewrites where every resource and rule is explicitly priced in.

Order only matters when events collide: Independent local updates commute, so two schedules that just swap disjoint steps collapse into the same causal history.

Infinite memory isn't free: Pure finite-state rewriting hits a wall. To get full Turing completeness, you have to explicitly pay for an unbounded supply of fresh scratch space (ancillas) or track the thermodynamic cost of erasing old bits.

Complexity classes depend on your allowed grammar: Even if you hold the data type, pairing, and runtime cost completely fixed, changing which programs are legal to write flips the verdict on questions like
P
=

NP
P=NP.

Classical outcomes are just path sums without minus signs: Asking "can we reach this output?" (
NP
NP) or "how many ways reach this output?" (

#

P

# P) is the exact same mathematical operation: summing weights over all internal histories that land on a given boundary state—using OR for reachability and + for counting

1. What Is a Quantum Computation?
The plain version: Quantum computation is the exact same sum over finite histories as classical computation, except the weights are allowed to have minus signs and discrete phases (integers and roots of unity like
𝑍
[
𝜁
2
𝑛
]
Z[ζ
2
n

 ]) instead of just positive counts. You don't need an infinite continuum or a complex Hilbert space
𝐶
𝑁
C
N
  to define it.

Interference is just cancellation: With non-negative classical counts, if at least one path reaches an output, the sum can never be zero (1 + 1 > 0). Once weights carry signs or phases, two valid paths (+1 and -1, or +i and -i) can land on the same boundary state and sum to zero. That breakdown of "nonzero path implies nonzero output" is quantum interference.

Exact integer algebra replaces floating-point
𝐶
C: By clearing denominators (scaling Hadamard by
2
2 and the Quantum Fourier Transform by
2
𝑛
2
n
 ), unitarity, norm preservation (Parseval), and Shor’s period-finding peaks all work via exact finite ring arithmetic—zero real/complex analysis required.

1. Computational Irreducibility — and (4) Where Wolfram Overclaims
The plain version: Computational irreducibility means there’s no shortcut to find out what happens at step
𝑡
t other than running all
𝑡
t steps. The argument splits this into what is provably true versus where Wolfram turns a real theorem into a sweeping mythology.

Where irreducibility is real: Diagonalization (time-hierarchy theorems) proves there are always problems requiring
𝑇
T steps that no
𝑡
t-step shortcut can solve, and simple counting (Kraft inequality) proves most strings cannot be compressed.

Where Wolfram overreaches:

Non-linearity
≠

= proven hardness: Rule 90 is additive over
𝐹
2
F
2

 , so you can jump ahead
2
𝑘
2
k
  steps with just 2 lookups. Rule 30 and Rule 110 break that specific linear shortcut—but breaking one algebraic shortcut doesn't prove no shortcut exists.

Structure collapses exponential work: A
2
𝑛
×
2
𝑛
2
n
 ×2
n
  Quantum Fourier Transform looks exponentially huge (
4
𝑛
4
n
  entries), yet cyclotomic symmetry factors it into just
𝑂
(
𝑛
2
)
O(n
2
 ) simple gates.

Life is a shortcut engine, not blind simulation: Wolfram frames biology and physics as riding irreducible chaos step-by-step. The counter-thesis here is that organisms survive precisely by factoring irreducibility away—finding coarse-grained invariants and symmetries so they only spend compute on the stubborn local-to-global obstructions that refuse to simplify.

1. How Qubits & QFT Connect to the chalmers Experiments
The plain version: Three pieces of Lean code in two separate domains (quantum circuits vs. Regge/interferometer geometry and erasure shadows) turn out to be using the exact same underlying machinery:

Same discrete phase ring: A 4-leg interferometer with
𝜋
π-phase holonomy uses
𝑄
[
2
,
𝑖
]
=

𝑄
[
𝜁
8
]
Q[
2

 ,i]=Q[ζ
8

 ]—the exact same 8th-root-of-unity algebra needed for 3-qubit QFT gates. If you erase the gauge connection on the interferometer legs, you lose detector contrast for the same reason dropping controlled phases ruins QFT.

Entanglement/relative phase = local-to-global obstruction: Multi-qubit phase structure can’t be reconstructed by looking at individual qubits one at a time, matching the exact schema where erasing a "witnessed second end" destroys global gluing.

Scaling up without
𝐶
C: The 8th-turn phase boundary (
𝜁
8
ζ
8

 ) cleanly generalizes up a dyadic tower (
𝜁
16
,
𝜁
32
,
…
,
𝜁
2
𝑛
ζ
16

 ,ζ
32

 ,…,ζ
2
n

 ) to handle
𝑛
n-qubit QFT purely inside discrete algebra.

Three Sharp Points Worth Discussing
Looking at this stripped of jargon, three questions jump right out:

Does clearing denominators (
2
𝑛
2
n
  scaling) hide a physical cost?
Algebraically, replacing
1
/
2
1/
2

  with integer entries and tracking a global
2
𝑛
2
n
  scale factor is spotless—no
𝑅
R or
𝐶
C needed. Operational question: when you finally connect boundary weights back to Born-rule probabilities (especially if different branches had different circuit depths before interfering), you have to normalize paths to equal depth—which just amounts to padding idle wires with identity/ancilla steps. Does your cost model charge for that depth-equalization, or treat scale alignment as free bookkeeping?

Is the Rule 30 critique slightly too charitable—or spot on?
Saying "Rule 30 isn't
𝐹
2
F
2

 -linear, which breaks Rule 90's shortcut, though it doesn't prove general hardness" is 100% rigorous mathematically (since proving unconditional super-polynomial shortcuts don't exist for PSPACE/time-bounded prediction hits classic complexity barriers). Meanwhile, the autopoiesis/organism point in #4 is arguably the strongest philosophical punch in the whole text: life exists in the reducible quotient, not the raw micro-state trajectory.

Is "gluing obstruction = entanglement" doing real work in #5, or just sharing a type signature?
Right now, #5 points out that both single-qubit marginals (in QFT) and erased second-end witnesses instantiate LocalGlobalObstructionSchema. That's a great structural unification—you have local marginals that agree everywhere locally yet fail to determine a unique global state because relative phase lives on the overlaps/edges. The real test is whether that shared schema lets you prove one theorem that gives you results in both places, rather than just observing both fit the same interface.

Where do you want to push first—the discrete quantum pushforward (no Hilbert space), the Wolfram/biology critique, or whether the chalmers bridge is deep vs. cosmetic?

Want me to rewrite all 5 points into tight, publication-ready prose with zero Lean leakage?

Yes

# External Search and Provenance Receipt: 2026 Perplexity P=NP Query and Oct–Nov 2026 Complexity Claims

- **AuthorityEffect:** None.
- **Retrieval Window:** `2026-11-23` local (`2026-11-24T00:47Z`–`00:52Z`)
- **Tool:** `search_web` (public web index via Google Vertex AI grounding summaries and domain labels; no unindexed, private, or paywalled content inspected)
- **Target Obligation:** `OWE-51` (`COMP-P-VERSUS-NP-OPEN` — remains `OPEN`)

## 1. Executive Summary

Exhaustive web searches on `2026-11-23` found **no public announcement, preprint, code repository, or proof attempt by Perplexity AI (the company) claiming to resolve or attack `P = NP`**. Public activity in Oct–Nov 2026 splits into three distinct, verifiable threads: (1) the live Lean 4 multi-agent project `pequalnp.com` (Nov 2026, Amichai Mantinband and Lior), (2) OpenAI's `"Perplexity and Intelligence"` essay on language-model log-perplexity scaling (`2026-11-22`, Jakub Pachocki), and (3) OpenAI and Anthropic's Oct 2026 subexponential `3-SAT` / `#k-SAT` Exponential Time Hypothesis (ETH) refutation preprints (`anthropics/formal-math`, still uncertified by independent review). None of these artifacts resolves `OWE-51` or alters any node in `dag/derivation_dag.json`.

## 2. Negative Perplexity AI Search Receipt (Queries Q1–Q13)

| Query ID | Exact `search_web` Query | Observed Result and Surfaced Domains | Status |
|---|---|---|---|
| `Q1` | `Perplexity "P=NP" OR "P = NP" 2026` | Returned that `P vs NP` remains unsolved at Clay Mathematics Institute; highlighted Oct 2026 OpenAI/Anthropic ETH claims and AI agent swarms (`kingy.ai`, `techcrunch.com`, `openai.com`, `computationalcomplexity.org`, `reddit.com`). | No Perplexity AI `P=NP` artifact |
| `Q2` | `Perplexity AI "P vs NP" OR "P!=NP" 2026` | Returned `P vs NP` unsolved as of Nov 2026; summarized Oct 2026 ETH papers (`ransomnews.com`, `mindstudio.ai`, `forklog.com`, `reddit.com`). | No Perplexity AI `P=NP` artifact |
| `Q3` | `Perplexity math "P=NP" November 2026` | Returned Nov 2026 landscape: Oct 2026 ETH claims, Emanuele Viola Nov 2026 *BLOG@CACM* essay, live agent swarms (`ycombinator.com`, `explainx.ai`, `openai.com`). | No Perplexity AI `P=NP` artifact |
| `Q4` | `"Perplexity" "P = NP" arxiv OR github OR blog 2026` | Surfaced `pequalnp.com` on Hacker News (`ycombinator.com`), fall 2026 AI proof commentary (`explainx.ai`), and unrelated `arxiv.org` conditional hardness papers. | No Perplexity AI `P=NP` artifact |
| `Q5` | `Aravind Srinivas Perplexity "P=NP" OR "P vs NP" 2026` | Confirmed Srinivas's ML/RL background and Perplexity AI CEO role; distinguished the LM perplexity metric from Perplexity AI; zero `P=NP` claim. | No Perplexity AI `P=NP` artifact |
| `Q6` | `site:perplexity.ai/hub OR site:perplexity.ai/blog 2026 math OR "P=NP" OR "complexity"` | **Negative domain receipt:** no 2026 article found on `perplexity.ai/hub` or `perplexity.ai/blog` addressing `P=NP` or complexity theory (noted Perplexity Computer as a multi-model workflow product). | Negative receipt |
| `Q7` | `"Perplexity" "P=NP" "solving" OR "attempt" 2026 -openai -"log-perplexity"` | **Negative receipt:** search returned `no summary returned from GenerateContent` once OpenAI and `"log-perplexity"` were excluded. | Negative receipt |
| `Q8` | `"Perplexity" "November 23, 2026" OR "Nov 23, 2026" OR "November 22, 2026"` | Surfaced two distinct items: (1) OpenAI Chief Scientist Jakub Pachocki's `"Perplexity and Intelligence"` (`2026-11-22`, with TechCrunch warning readers not to confuse log-perplexity with Perplexity AI), and (2) Perplexity AI Nov 16–23, 2026 enterprise orchestration/API guides (`perplexity.ai`). | Disambiguated |
| `Q9` | `"Perplexity AI" ("P=NP" OR "P = NP" OR "P vs NP" OR "P vs. NP")` | Returned general explanations of `P vs NP` and how users query Perplexity AI as an answer engine. | No Perplexity AI `P=NP` artifact |
| `Q10` | `"perplexity" "p=np" site:x.com OR site:twitter.com` | **Negative domain receipt:** no indexed posts matched `'perplexity'`, `'p=np'`, and `x.com` / `twitter.com`. | Negative receipt |
| `Q11` | `site:github.com "perplexity" ("P=NP" OR "P vs NP" OR "P = NP") 2026` | **Negative domain receipt:** no 2026 `github.com` repository matched `'perplexity'` as a core component of a `P=NP` effort. | Negative receipt |
| `Q12` | `site:arxiv.org "perplexity" ("P=NP" OR "P vs NP" OR "P = NP") 2026` | **Negative domain receipt:** only unrelated ML papers mentioning LM perplexity alongside standard conditional bounds, plus older withdrawn preprints (`arXiv:2405.08051`). | Negative receipt |
| `Q13` | `site:zenodo.org OR site:osf.io "perplexity" ("P=NP" OR "P vs NP") 2026` | Returned unrelated March/July 2026 Zenodo preprints; zero Perplexity AI `P=NP` artifacts. | Negative receipt |

## 3. Disambiguation of Oct–Nov 2026 Public Developments

### 3.1 OpenAI `"Perplexity and Intelligence"` (`2026-11-22`, Jakub Pachocki)

- **What it is:** A blog/policy essay by OpenAI Chief Scientist Jakub Pachocki (`2026-11-22`) discussing language-model cross-entropy **log-perplexity** scaling and safety/capability governance.
- **Why it is distinct:** TechCrunch explicitly cautioned against conflating the information-theoretic perplexity metric in OpenAI's post with Perplexity AI. It makes no claim regarding `P = NP` or complexity-class separations (`OWE-51`).

### 3.2 `pequalnp.com` (Nov 2026, Amichai Mantinband and Lior): Lean-Agent Contrast

- **What was observed (`Q14`, 6 queries on `pequalnp.com`):** Launched in Nov 2026 by Amichai (Amichai Mantinband) and Lior (with *Brilliant*), [pequalnp.com](https://pequalnp.com) runs a live multi-agent LLM fleet (Claude Opus / Fable) paired with a **Lean 4** formal checker across Circuit Lower Bounds, Proof Complexity, Geometric Complexity Theory, Meta-Complexity, and `P = NP` algorithm search. It maintains a **"Barrier Desk"** screening candidates against Relativization (Baker–Gill–Solovay 1975), Natural Proofs (Razborov–Rudich 1994), and Algebrization (Aaronson–Wigderson 2008), alongside a public **"Graveyard"** of refuted attempts.
- **Status:** No resolved proof of `P = NP` or `P != NP`.
- **Methodological contrast with Omega Codex:** `pequalnp.com` uses Lean 4 as an automated judge and heuristic barrier desk for candidate search. By contrast, Omega Codex's `29_computation/` and `witnessed_difference_erasure/` derivations mechanize concrete structural results directly on stated terms: constructive Baker–Gill–Solovay separation (`DER-44987`, `OracleTapeBGS`, `¬ OraclePEqualsNP bgsOracle`), cost-model independence (`DER-44981`, `DER-44985`), and finite lower bounds on `CountDeriv` and expander reversal (`DER-44983`, `DER-44984`, `DER-44988`, `DER-44989`).

### 3.3 Updated Oct 2026 OpenAI / Anthropic ETH Note (`REPORTED / UNCHECKED`)

- **Baseline in retained source:** `p_vs_np_and_eth_from_genesis.md` (§5.2–5.4, dated `2026-10-27`, consolidated `2026-11-05`) already documents OpenAI's `2026-10-25`/`2026-10-26` ETH refutation announcement (manuscript `2026-10-16`, Lean `2026-10-17`, [OpenAI announcement](https://openai.com/index/building-scientific-understanding-with-academic-communities/)) and `cslib-community/complexitylib` [issue 1226](https://github.com/cslib-community/complexitylib/issues/1226), quoting the deterministic `#k-SAT` bound $C(L+1)^d 2^{A n (\log\log(n+16))^2 / \sqrt{\log(n+16)}}$ and recording three cautions: (i) declared vs. occurring variables gap, (ii) fixed clause density requirement, and (iii) absence of peer review (Lean checks the formal statement, not its match to the intended complexity statement).
- **Nov 2026 update (`Q15`, 3 queries):**
  - Alongside OpenAI's preprint (*"The Exponential Time Hypothesis is False"*, `2026-10-26`), Anthropic released a parallel preprint (*"A $2^{o(n)}$ Time Algorithm for 3-SAT"*) with Lean 4 files in `github.com/anthropics/formal-math` (`eth/Challenge.lean`, `eth/Solution.lean`). Discovery is pinned to `2026-10-16`, with reported crossover sizes $\ge 10^{108}$.
  - The independent review panel (Russell Impagliazzo, Ramamohan Paturi, Ryan Williams) stated explicitly that participation *"should not be taken as certification of the claim"*.
  - Lance Fortnow (*Computational Complexity*) noted that OpenAI's Lean formalization checked a slightly weaker bound than its prose manuscript.
- **Impact on Omega Codex:** Both ETH preprints remain strictly **`REPORTED / UNCHECKED`** and uncompiled locally. Neither claims `P = NP`. In Omega Codex, no DAG theorem assumes ETH/SETH (`OWE-51` stays `OPEN`; `OWE-53` at `DER-16210` records ETH *"recorded and not used"*). As scoped in `p_vs_np_and_eth_from_genesis.md` §5.3–5.4, a verified bounded-density `#4-SAT` subexponential algorithm would affect only conditional counting corollaries of `DER-193` (degree-3 $\mathbb{F}_2$ signed sums $S(p)$ and linear-size Hadamard–CCZ amplitudes).

## 4. Claim Hygiene Summary (4-Part Format)

1. **What this receipt supports:** Public `search_web` queries executed on `2026-11-23` found zero announcements, preprints, or code repositories from Perplexity AI regarding `P = NP`; Oct–Nov 2026 public artifacts consist of `pequalnp.com` (an uncompleted Lean-checked multi-agent harness), OpenAI's `"Perplexity and Intelligence"` log-perplexity post (`2026-11-22`), and the uncertified Oct 2026 OpenAI/Anthropic ETH preprints (`anthropics/formal-math`, `eth/`), none of which resolves `OWE-51` or modifies any node in `dag/derivation_dag.json`.
2. **What this receipt does not support:** It does not establish that Perplexity AI lacks private or unindexed internal work, does not certify or refute the Oct 2026 OpenAI/Anthropic ETH preprints (no external Lean repo was cloned or built here), and does not settle `OWE-51` or `OWE-53`.
3. **Narrowest defensible claim:** Public web searches up to `2026-11-23` find no Perplexity AI `P = NP` proof artifact; the only computationally adjacent 2026 external claims remain the uncertified Oct 2026 ETH preprints already scoped as `REPORTED / UNCHECKED` in `p_vs_np_and_eth_from_genesis.md` §5.2–5.4 (relevant only conditionally to `DER-193` signed-sum counting, leaving `OWE-51` open).
4. **Next tests needed:** (a) If a primary Perplexity AI or `pequalnp.com` proof artifact is published later, inspect its raw Lean/code bytes directly and audit specification fidelity against `StandardTapeClasses` (`DER-16233`); (b) inside Omega Codex, mechanize the collapsing-oracle half (`OraclePEqualsNP A`) of `OracleTapeBGS` (`DER-44987`) and formalize natural-proofs / algebrization checks as concrete computational barriers.


# Witnessed-Difference Erasure: Boundary Relations, Local Replacement Obstructions, Matchgate Crossings, Two-Sided Oracle-Tape Relativization, Explicit Expanders, Representation Shortcuts, Sparse `#P` Compilation, and Boundary Pushforwards Around `OWE-51`

**Authoring workspace:** `experiments/computation/witnessed_difference_erasure/`  
**Pinned base revision:** synced with `origin/main` (`85aa5df295`; manuscript revision `v0.6`)  
**Target obligation:** `OWE-51` (`COMP-P-VERSUS-NP-OPEN` — remains `OPEN`)  
**Formal verification:** 16 core-only Lean 4.33.0 modules (`470` public theorems [`78` with zero axioms `[]`]; `744` total receipt-checked theorems including private helpers [`151` zero-axiom `[]`]; zero `sorryAx`, zero `Classical.choice`, zero Mathlib, all axioms within `[propext, Quot.sound]`), exact integer Python replays (`erasure_census.py`, `review_bridges_check.py`, `check_526.py`, `check_gambit.py`), and offline Rust + explicit Lean 4.35.0 formal replay verification (`tfqm_auth_incompleteness`, `32/32` tests, `auth_incompleteness_replay --formal-replay` `PASS`).

---

The signed crossing provides a companion example of erasure. An exterior integer weight can read the reconstructed scalar after summing the row and column contributions. A request for either individual contribution requires retaining the branch label and sign. [Signed crossing and cost examples](from_u0_to_computation_paper.md#49-signed-tensor-reframing)

## Abstract

In a setting built from self-witnessed differences, a certificate is a witnessed second end: an accepted pair `(x, y)` settles a positive case directly, while a presentation exposing only `x` asks whether an admissible calculation can decide if `x` has any compatible second end, describing the same relational structure without a global clock or a store of unrealized candidates. For a declared calculus, P equals NP precisely when erasing a polynomially bounded second end from any polynomially checkable relation leaves a relation decidable in polynomial cost (`pequalsnp_iff_second_end_erasure`, `0` axioms `[]`), posing the concrete question: *which local maps and representations preserve decidability or witness multiplicity at polynomial cost after erasure?*

Holding a two-pole readout fixed (`Bool`), retaining a single witness bit per 3-occurrence report reduces global compatibility to graph bipartiteness ($\mathbb{Z}/2$ gauge balance), whereas erasing that single bit yields Monotone Not-All-Equal 3-SAT (`AllMixed`). Starting from an author-supplied seed formalizing the punctured Fano plane's forced-agreement compression (`×5` interior multiplicity) and integrating all PR #526 and PR #559 mathematical review repairs, countermodels, and bridge theorems (`WDE_review_and_integration`), we develop sixteen core-only Lean 4.33.0 slices (`DER-44977`–`DER-44992`) around `OWE-51`:

1. **Single-Bit Erasure Threshold and Machine Reduction (`DER-44977`):** Formalizes the witness-erasure identity, arbitrary-context `×5` counting compression on boundary-agreeing ambient assignments for sealed-interior punctured Fano patches, equivalence between 1-bit witness retention and `TagColouring` (`DER-192`) / `SignedGraphBalance` (`DER-155`), and an end-to-end reduction from clocked nondeterministic `LocalTableau.Machine` (`DER-16200`) through `SATGraphGadgets` (`DER-16210`) to pure monotone 3-occurrence `AllMixed` reports of length `22 * nClauses` using a 7-report linear punctured-Fano negation gadget.
2. **Exact Classification of Boundary Relations (`DER-44978`):** Establishes that a finite $k$-ary Boolean relation is boundary-realizable by a finite monotone 3-occurrence difference patch (`BoundaryRealized`, permitting repeated ports) if and only if it is invariant under global pole flip $b \mapsto \neg b$, alongside concrete multiplicity contrasts (5-vertex non-linear `EQ_2` with multiplicity `4`, and a 2-edge tree on 4 boundary ports with multiplicity histogram `0:2, 1:10, 2:4`) and the baseline 16-mask ternary census (`9` linear, `7` non-linear).
3. **Obstructions to Local Replacement and the Parsimonious `AG(2,3)` Patch (`DER-44979`):** Exhibits Fano-free unsatisfiable linear 3-hypergraphs (`AG(2,3)` / $\mathrm{STS}(9)$, 9 vertices, 12 lines, in which every 7-vertex subset spans at most 5 lines); shows that deleting any two intersecting lines from `AG(2,3)` yields a strictly linear, Fano-free, **parsimonious (`×1`)** forced-equality patch with a unique interior realization `(a, !a, !a, a, !a, !a)` and exact arbitrary-context count preservation on boundary-agreeing ambient assignments; and establishes the **Hyperforest 3-Boundary Transparency Theorem** on **Boolean support** (`|B| = 4` is the exact threshold for excluding a boundary assignment on a non-edge boundary, whereas exact multiplicity already detects structure at `|B| = 2`).
4. **Pole-Flip Involution, Parity Obstruction, and Sealed-Interior Modular Blindness (`DER-44980`, `DER-44991`):** Connects global pole flip to `SignCancellation.involution_cancel` (`DER-12901`), establishes `totalCountHead = 2 * halfCount` and the odd-count parity obstruction ruling out raw `×1` `#P` parsimony into unpinned monotone NAE (`or2Formula` `x ∨ y` has `3` models, `x_or_y_three_models_unpinned_impossible` in `DER-44991`), and pairs mod-2 / mod-5 blindness countermodels on sealed-interior patches with breached-interior counterexamples (`halfCount = 4` on `7` vertices and strictly linear `halfCount = 1` on `14` vertices, `fano_unsealed_interior_breaks_mod5`).
5. **Cost-Model Independence (`DER-44981`):** Constructs a finite-AST adaptive bounded-query oracle algebra `OProg` with an explicit total coding and computable stage-diagonalizing oracle `diagOracle`, showing that `searchLang diagOracle` lies in `NP` but not `P` of `oModel diagOracle`. Paired with `PolyTimeClasses.fnModel_PEqualsNP` (`DER-191`), this shows that `PEqualsNP` is independent of the four abstract cost-model and pairing laws (`CostModel`, `PairLen`, `Projection`, `PairTransport`).
6. **Arbitrary-Arity Strictly Linear `×1` Parsimonious Patch Algebra on Explicit Finite Carriers (`DER-44982`):** Upgrades `DER-44978` to **strict 3-uniform linearity** and **exact `×1` parsimony** over an explicit finite duplicate-free port enumeration `allPorts` and equivalently on `Fin (k + m)` (`LinearParsimoniousFin`, `arbitrary_arity_linear_parsimonious_fin`) for **every** arity $k \in \mathbb{N}$ and decidable pole-flip-invariant $R : (\mathrm{Fin}\ k \to \mathrm{Bool}) \to \mathrm{Bool}$, using the deterministic 3-clause self-dual gate `relOr3` (`detGate_iff`) and `compileLinear`, plus the 27-vertex, 30–34-triple ternary census (`ternaryPatch27_strictlyLinear_all16`, `ternaryPatch27_exact_one`).
7. **Fano Dual-Interface Retraction, Planar Matchgate Fan Geometry, Both Crossing Normalizations, and Affine-Cover Lower Bound (`DER-44983`):** Mechanizes the Holographic Retraction Gambit, unit-wire crossing cancellation (`X_u ∘ X_u = I`, `4 -> 1`), `k`-crossing single-wire fan collapse (`2^k -> 2`) via two pole-pinned diagrams of `k` nested non-crossing chords `(1 + i, 2k + 1 - i)` and `2` boundary pins at `0` and `k + 1` whose local `phasedWire` pairs satisfy `fourPortResidual = 0` while the ordinary fan sum need not (`planarFanChords_length`, `planarFanChords_planar_noncrossing`, `phasedWire_parallel_pfaffian_zero`, `planar_fan_ordinary_and_fermionic`; `fourPortResidual unitOrdinary = 2` at `k = 1`), reconciles both disjoint-crossing normalizations (`1,562,500` & `±390,625` under weight-5 `adjacent` vs `2,500` & `±625` under `unitAdjacent`, `disjoint_two_crossings_normalizations`), and establishes the exponential binary-affine-cover lower bound on the easy `m`-link NAE chain (`3^m ≤ sectors.length * 2^m`).
8. **Local-Replacement Cost Systems and Bounded-Degree Graph Reversal Defect Barrier (`DER-44984`):** Formalizes `SupportDeriv` vs. `CountDeriv` (`peakArity`, `totalEntries`), separating them on `NAE(0, 1, 2)` (`true` vs. `(1, 2, 2, 1)`), lifting hyperforest 3-boundary transparency into `SupportDeriv` blindness, and exhibiting a `599`-entry Fano refutation; and under explicit permitted moves (single-occurrence flips) and charged defects (simultaneously violated reports), separates all-length chains (`≤ 2`, `chain_reversal_peak_le_two`) from `t`-stars (`≥ t`) and the 3-regular Petersen graph (`≥ 5`, `petersen_reversal_barrier`).
9. **Second-End Erasure Equivalence, Grammar vs Run-Charge Separation, and Three-Target Equivariant Symmetry (`DER-44985`):** Checks (`0` axioms `[]`) `pequalsnp_iff_second_end_erasure`, separates admitted grammar (`fnModel` vs `oOutLenModel diagOracle`) at identical output-length run charge, and separates **three** symmetry targets—decision (`FibreDecision`), witness selection (`IsSection`), and equivariant selection (`IsEquivariantSection` with both `actE` and `actB` named)—contrasting forgotten-base `Bool → Unit` (`2` sections, `0` swap-equivariant) against actual punctured-Fano boundary projection (`0` fixed full colorings, `25` ordinary sections, **`5` equivariant sections**, `fano_boundary_projection_equivariant_sections`).
10. **Strictly 3-Uniform Linear Machine Compiler (`DER-44986`):** Compiles `LocalTableau.Machine` (`DER-16200`) into strictly 3-uniform linear monotone hypergraphs via `ref0, ref1, ref2`, `cnfToDistinctSigned`, and `compileLinear` over `BoundedTableauVar w t` (`local_machine_to_strictly_linear_monotone`), documenting the `2^U` unused-flag multiplicity (`U = Σ_c (M - |c|)` in rectangular `FinLinWire`) removed in Slice 15 (`DER-44991`).
11. **Full Two-Sided Baker–Gill–Solovay Oracle-Tape Relativization (`DER-44987`):** Extends `StandardTapeClasses` (`DER-16233`) with an unbounded-loop write/clear/query oracle tape conserving `StandardP`/`StandardNP` at the empty oracle, constructs a computable separating oracle `bgsOracle` (`¬ OraclePEqualsNP bgsOracle`), and constructs a computable bounded-simulation collapsing oracle `bgsCollapseOracle` (`OraclePEqualsNP bgsCollapseOracle`), completing both directions of Baker–Gill–Solovay (1975) (`bgs_full_relativization`).
12. **Exact Live-Port-Indexed `ContractionDeriv` Marginals, Boolean Shadow Theorem, and Factor-Rank Lower Bounds (`DER-44988`):** Indexes read-once `ContractionDeriv rs L P` by live ports (`hlive : x ∈ P` with `removePort P x` filtering all occurrences of `x`, blocking the `12 ≠ 6` double-projection overcount `double_projection_guard_and_overcount_witness` and repeated-port overcounts), derives exact marginal evaluation (`contractionDeriv_eval_eq_marginal`), establishes the **Boolean Shadow Theorem** (`countDeriv_shadow_eval`, `countDeriv_zero_refutation_iff_support_refutation`: every zero-count scalar `CountDeriv` refutation projects via `shadowDeriv` to a same-cost `SupportDeriv` refutation; `signed_addition_breaks_shadow`), and establishes treewidth (`≥ b`, `2^b`) and exact-`Int` Gaussian-elimination factor-rank (`≥ 2k`, `2^{2k}`) lower bounds.
13. **Explicit Infinite Constant-Degree Zig-Zag Expander Family (`DER-44989`):** Mechanizes an explicit Reingold–Vadhan–Wigderson (2002) zig-zag expander family `expanderG t` (`N_t = 37^{6 + 8t}`, fixed degree `37⁴ = 1,874,161`, `SpectralBound (expanderG t) 3 5`) 100% over `Int`, lifting single-port reversal defects to `≥ 370,000 * N_t` and read-once `ContractionDeriv` entries to `≥ 2^(N_t / 43)`.
14. **Equality-Assembly Component Shortcut and Quantitative `r`-Erased-Mark Indexed-Array Solver (`DER-44990`):** Establishes `#Models(graphAssembly G) = 2^{c(G)}` (`graphAssembly_models_count_eq_two_pow_components`), giving exact model count `2` via `numComponents = 1` on `expanderG t` right beside read-once `ContractionDeriv`'s `≥ 2^{N_t/43}` (`expanderG_shortcut_beside_contraction`), plus compact `k`-wire parallel equality (`k` comparisons vs `2^{2k}` table rank) and a linearly-threaded `SizedArr` `Array`-store solver (`solvePartialErasureArr_spec`, `quantitative_erasure_regimes_arr`, paired with `functional_closure_lookup_depth_counterexample`) executing in `≤ 2^r * (13n + 21m + 7)` indexed-array store operations across `r` erased witness bits out of `m` reports.
15. **Sparse Symmetry-Normalized `#P` Compiler, Size/Exponent Arithmetic, and Binary Runtime Accounting (`DER-44991`):** Eliminates rectangular flag padding (`SparseWire`, `|W| = |V| + Σ|c| + 3`, `U = 0` unused padding flags) and quadratic occurrence grids (`compileLinearSparse` / `cnfToSparseLinearMonotone`, `31 * cs.length` reports, `O(|V| + Σ|c|)`), establishing exact symmetry-normalized `#P` parsimony (`pinnedSparseModelCount = #F` and `unpinnedSparseModelCount = 2 · #F`, `sparse_counting_compiler_main`, `local_machine_sparse_counting`), elementary size/exponent scaling arithmetic (`eth_linear_vs_quadratic_exponent_transfer`), `≤ m * (6d + 6)` binary encoding (`encodeReportBin_length_le`, `encodeHypergraphBin_length_le`), `|rs|`-step array-backed verification (`verifyColoringLinear_spec`), and unary `t` vs binary `log t` clock accounting (`clock_value_vs_bitlength`).
16. **Unified Finite Boundary Projection Across Computation Stages (`DER-44992`):** Formalizes finite pushforward `(q_* w)(b) = Σ_{q(e)=b} w(e)` over `CommAddMonoid` targets `Bool`, `Nat`, `Int`, and `GI = ℤ[i]` (`pushforward_comp`, `pushforward_hom`, `support_pushforward_commutes`, `signed_and_phased_cancellation_break_support`, `schedule_vs_quotient_class_multiplicity`, `diamond_schedule_vs_class_counts`, `fibre_descent_vs_fibre_aggregation`), while separating order-preserving `pathListPushforward` (`pathListPushforward_length_eq_nat`, `ordered_list_pushforward_noncomm_counterexample`).

Finally, a complete 42-file LF-SHA-256 reconciliation of `C:\.ana\authorization_an_incompleteness_theory` against `dag/derivations/29_computation/` confirms that all 11 external Lean files (79 theorems) are already accounted for in `DER-188`–`DER-190`, repairs the stale archive paths and missing `lean-toolchain` in `code/rust/src/auth_incompleteness/` (`32/32` offline tests passing), and records an explicit Lean 4.35.0 formal-replay receipt (`evidence/auth_incompleteness_formal_replay.json`). **`OWE-51` remains open.**

---

## 1. Witnessed-Difference Presentations and the Single-Bit Erasure Threshold (`DER-44977`)

### 1.1 Two Presentations of Second-End Erasure Without a Global Clock (`DER-44985`)

In the Witnessed Difference setting, **a certificate is a witnessed second end**. Rather than assuming an external clock or a store of unrealized candidates, compare two presentations of the same relational structure ($q = f \circ r$):

- **Paired presentation `(x, y)`:** An accepted pair `(x, y)` within the polynomial length bound `|y| ≤ c * (|x| + 1)^k` settles a positive case directly (`accepted_pair_settles_first_end`, `0` axioms `[]`).
- **First-end presentation `x` (`EraseRelSecondEnd`, `EraseSecondEnd`):** A presentation exposing only `x` asks whether an admissible calculation in the declared calculus can decide if `x` has any compatible second end.

Unfolding `InP`, `NP`, and `PEqualsNP` in `lean4/Computation/WitnessedOccurrenceCost.lean` checks directly with **`0` axioms (`[]`)** (`pequalsnp_iff_second_end_erasure`, `pequalsnp_iff_paired_second_end_erasure`):

> For a declared calculus, P equals NP precisely when erasing a polynomially bounded second end from any polynomially checkable relation leaves a relation decidable in polynomial cost.

This zero-axiom equivalence holds in every declared `(CostModel, pair)` and isolates the concrete structural question investigated across Slices 1–16: **which local maps and representations preserve decidability or witness multiplicity at polynomial cost after erasure?**

Holding a two-pole readout fixed (`Bool`, with unnamed poles `false` and `true`), consider a report over three occurrences `(a, b, c)`:

- **Witnessed (`Marked`):** The report retains 1 witness bit `b : Bool` indicating which pair with anchor `a` differs: `b = false` records `a ≠ b'`, and `b = true` records `a ≠ c`.
- **Erased (`Mixed`):** Forgetting that 1 witness bit leaves only `a ≠ b' ∨ a ≠ c` (equivalently, `a`, `b'`, `c` are not all equal: Monotone NAE-3-SAT).

In `lean4/Computation/WitnessedDifferenceErasure.lean`, `forget_marks` checks directly (0 axioms) that `Mixed a b c ↔ ∃ w : Bool, Marked w a b c`.

### 1.2 Retaining One Witness Bit: Bipartiteness and $\mathbb{Z}/2$ Gauge Balance

When each triple retains its witness bit `w`, each marked report specifies a single disequality edge `markedEdge` (`(a, b)` when `w = false`, `(a, c)` when `w = true`). We establish three exact bridges to existing Omega Codex computation and WDP modules:

- `marked_iff_gauge`: A marked report holds under readout `ρ` iff the induced edge is negative in `WitnessedDifference.SignedGraphBalance` (`DER-155`), i.e., `ρ u ≠ ρ v`.
- `marked_sat_iff_two_colourable`: A list of marked reports is simultaneously satisfiable iff its induced undirected edge list is 2-colourable in `Computation.TagColouring` (`DER-192`).
- `marked_sat_implies_even_closed`: Any satisfiable marked report system forces every closed walk in its induced edge graph to have even length (`SignedGraphBalance.balanced_implies_even_negative_closed`).

Thus, with 1 witness bit per report retained, global compatibility is decidable by parity propagation on the induced graph.

### 1.3 Punctured Fano Plane: Exact Decision and $\times 5$ Counting Compression

Arrange seven occurrences `0..6` in the seven triples of the Fano plane ($\mathrm{PG}(2,2)$):
`(0,1,2), (0,3,4), (0,5,6), (1,3,5), (1,4,6), (2,3,6), (2,4,5)`.

- **Seven-report obstruction (`seven_impossible`, `fanoComplete_unsat`):** No two-pole assignment satisfies all seven triples (0 axioms). Under any split of 7 points into $k$ and $7-k$, the number of monochromatic pairs is $\binom{k}{2} + \binom{7-k}{2} \ge \binom{3}{2} + \binom{4}{2} = 9 > 7$, whereas seven NAE triples can absorb at most one monochromatic pair each.
- **Six-report forced agreement (`six_forces_agreement`, `six_realizes_agreement`, `boundary_iff`, `extension_count`):** Erasing the triple `(0,1,2)` leaves six reports (`fanoPatch`) whose boundary `{0,1,2}` is forced to satisfy `a = b = c`. Both `000` and `111` admit exactly **5** interior assignments on `{3,4,5,6}`, while the other 6 boundary tuples admit **0** (all 0 axioms).
- **Arbitrary-context compression (`replace_in_context`, `replace_fano_in_reports`, `countModels_fano_compression`):** In any larger difference hypergraph `ctx` supported on ports `< n` and meeting a punctured Fano patch only at boundary ports `(a, b, c)`, replacing the 6 patch reports by identifying `a = b = c` (`mergePort`) preserves satisfiability exactly and scales the exact count of **boundary-agreeing** ambient assignments by **5**:
  $$\mathrm{countModels}(n + 4, \mathrm{fanoPatch}(a, b, c, n, n+1, n+2, n+3) \cup \mathrm{ctx}) = 5 \cdot \bigl|\{\,\rho \in \{0,1\}^n \mid \mathrm{AllMixed}(\rho, \mathrm{ctx}) \land \rho(a) = \rho(b) = \rho(c)\,\}\bigr|.$$
  Equivalently, quotienting the three boundary coordinates `(a, b, c)` into a single boundary coordinate on `n - 2` bits recovers `5 × countModels(n - 2, ctx / (a = b = c))`. The equality filter $\rho(a) = \rho(b) = \rho(c)$ is essential: on an empty context (`ctx = []`, `n = 3`), unfiltered `countModels 3 [] = 8`, whereas `countModels 7 fanoPatch = 10 = 5 × 2` (`empty_context_counts` in `DER-44984`).

### 1.4 End-to-End Core Reduction from Clocked Nondeterministic Machines

Previously, `Computation.LocalTableau` (`DER-16200`) and `Computation.SATGraphGadgets` (`DER-16210`) reduced clocked local Boolean machines (`LocalTableau.Machine`) to CNF and then to **signed** NAE-3-SAT (`cnf_to_nae`). To eliminate all negative literals into pure monotone 3-occurrence reports, we introduce a 7-report negation gadget `negGadget(x, y)`:

- Six reports form a punctured Fano patch forcing three boundary ports `(x, x_1, x_2)` to agree (`x = x_1 = x_2`), where `x_1, x_2` are fresh interior ports.
- A seventh report `(x_1, x_2, y)` forces `y ≠ x_1 = x`.

Because `(x_1, x_2)` is the omitted seventh Fano line `(0,1,2)` replaced by `(x_1, x_2, y)` with `y` outside the patch, every pair of triples in an individual `negGadget` has 3 distinct ports and intersects in at most one occurrence (`negGadget_uniform_and_linear`). Chaining this gadget with `SATGraphGadgets.cnf_to_nae` yields:

- `signedToMonotone_length` & `signed_nae_iff_monotone_mixed`: Any signed NAE-3-SAT list of `nClauses` triples compiles to an equisatisfiable pure monotone 3-occurrence `AllMixed` report list of exact length **`22 * nClauses`** (emitting one 7-report `negGadget` list per literal occurrence and one monotone triple per clause. Occurrences of the same variable reuse gadget ports).
- `local_machine_iff_monotone_mixed`: A clocked local machine `M` accepts input `inp` in `T` steps iff the explicitly constructed pure monotone 3-occurrence `AllMixed` report list is satisfiable (strictly within `[propext, Quot.sound]`, zero `Classical.choice`).
- **Linearity scope note:** Strict 3-uniform linearity is checked here for each individual `negGadget` (`negGadget_uniform_and_linear`), while the machine pipeline emits general 3-occurrence reports because `SATGraphGadgets.cnf_to_nae` itself produces repeated-port clauses such as `(flag, bot, bot)`. A checked strictly linear `×1` compiler from distinct-variable signed NAE-3 is established separately in `DER-44982` (§6).

---

## 2. Exact Classification of Boundary Relations (`DER-44978`)

The punctured Fano patch forces ternary equality `a = b = c` solely from difference reports. A natural question arises: **what is the exact clone of $k$-ary boundary relations that finite monotone witnessed-difference patches can force?**

In `lean4/Computation/DifferencePatchAlgebra.lean`, we define `BoundaryRealized R` to mean there exists a finite number of interior vertices `m` and a finite monotone 3-occurrence report list `rs` on `k + m` ports (permitting repeated ports within a triple) whose projection onto the `k` boundary ports equals `R : (Fin k → Bool) → Prop`.

### 2.1 Necessity and Sufficiency (`boundary_relation_classification`)

- **Necessity (`boundaryRealized_poleFlip_invariant`):** Because `Mixed (!a) (!b) (!c) ↔ Mixed a b c` (`mixed_flip`), flipping every vertex preserves `AllMixed` (`allMixed_flip`). Hence every boundary-realizable relation is invariant under global pole flip $b \mapsto \neg b$.
- **Sufficiency (`poleFlip_invariant_boundaryRealized`):** Conversely, every decidable pole-flip-invariant $k$-ary relation `R` is realizable. For each antipodal forbidden pair $\{b, \neg b\}$ with `R b = false`, construct a signed NAE clause forbidding exactly $b$ and $\neg b$, split any width $> 3$ clause into width-3 signed NAE clauses via Tseitin auxiliary variables (`splitNae_spec`, `chainSplits_spec`), and compile all signed literals to pure monotone 3-occurrence `AllMixed` using `negGadget` from Slice 1.

Combining both directions gives the exact characterization:
$$\text{For every } k \in \mathbb{N} \text{ and decidable } R : (\mathrm{Fin}\ k \to \mathrm{Bool}) \to \mathrm{Bool},\quad \mathrm{BoundaryRealized}(R) \iff \forall b,\; R(\neg b) = R(b).$$

### 2.2 Multiplicity Contrasts and Baseline Ternary Census

Realizability of a relation does not fix its interior multiplicity or linearity:

- **Non-linear 5-vertex `EQ_2` (`eq2NonLinear_boundary_iff`, `eq2NonLinear_count`, 0 axioms):** Six non-linear triples on 5 vertices (`K_5`-style overlap around 3 interior vertices) force binary equality `a = b` with interior multiplicity **4** on `(0,0)` and `(1,1)` (and `0` on `(0,1),(1,0)`).
- **2-edge tree on 4 boundary ports (`twoEdgeTree_boundary_iff`, `twoEdgeTree_count_histogram`, 0 axioms):** Two triples `(a, b, x)` and `(c, d, x)` sharing one interior vertex `x` forbid exactly `(0,0,1,1)` and `(1,1,0,0)`—producing a **non-uniform** multiplicity profile across the 16 boundary tuples: `2` tuples with count `0`, `10` tuples with count `1`, and `4` tuples with count `2`.
- **Baseline ternary census (`erasure_census.py` -> `evidence/erasure_census.json`):** All 16 ternary pole-flip-invariant relations are explicitly realized and checked by exact integer replay, yielding **9** strictly linear constructions (`mults ∈ {1, 5, 25, 125}`) and **7** non-linear constructions (`mults ∈ {0, 5, 25}`). In §6 (`DER-44982`), all 16 ternary masks—and indeed every pole-flip-invariant relation of arbitrary arity $k$—are upgraded to strictly 3-uniform, strictly linear, exact **`×1`** parsimonious patches.

---

## 3. Obstructions to Local Replacement and the Parsimonious `AG(2,3)` Patch (`DER-44979`)

The motivating algorithmic question asks whether a uniform polynomial-time procedure can discover and compose local replacements (such as punctured-Fano contractions) to decide arbitrary witnessed-difference diagrams. In `lean4/Computation/LocalReplacementObstructions.lean`, we formalize three structural obstructions and one exact parsimonious gadget.

### 3.1 Fano-Free Unsatisfiable Linear Hypergraphs: `AG(2,3)` ($\mathrm{STS}(9)$)

A rewrite engine driven by punctured-Fano contractions (`6` triples on `7` vertices) fails to fire on unsatisfiable diagrams that contain no 7-vertex, 6-triple subpatch:

- **Non-linear $K_5^{(3)}$ (`k5_unsat`):** All $\binom{5}{3} = 10$ triples on 5 vertices are unsatisfiable with only 5 vertices (hence Fano-free).
- **Linear affine plane `AG(2,3)` (`ag23_uniform_and_linear`, `ag23_no_7v_6e_subpatch`, `ag23_unsat`):** The 12 lines of the finite affine plane of order 3 on 9 points form a strictly linear 3-uniform Steiner triple system ($\mathrm{STS}(9)$). It has **zero** satisfying 2-colourings (`ag23_unsat`), yet an exhaustive check over all $\binom{9}{7} = 36$ seven-vertex subsets confirms that **every 7-vertex subset of `AG(2,3)` spans at most 5 lines** (`ag23_no_7v_6e_subpatch`). Deleting any single line still leaves an unsatisfiable 11-line linear hypergraph (`ag23_eleven_impossible`, 0 axioms; all 12 single-deletions checked UNSAT in `erasure_census.json`).

### 3.2 Exact Parsimonious (`×1`) Linear Forced-Equality Patch from Double-Punctured `AG(2,3)`

Deleting **two intersecting lines** from `AG(2,3)`—for instance `(0,1,2)` and `(0,3,6)`, sharing point `0`—leaves **10 strictly linear, Fano-free triples** (`ag23TenPatch`) on 9 points with boundary `(0, 1, 2)` and interior `{3, 4, 5, 6, 7, 8}`:

- `ten_forces_agreement` & `ten_realizes_agreement` & `ten_boundary_iff` (all 0 axioms): `ag23TenPatch` holds iff `a = b = c` on boundary `(0, 1, 2)`.
- `ten_interior_unique` & `ten_extension_count` (all 0 axioms): For each `a ∈ Bool`, there is a **unique** interior assignment—namely `(a, !a, !a, a, !a, !a)` on `(3, 4, 5, 6, 7, 8)`—giving interior multiplicity **1** on `000` and `111` and **0** on the other six boundary tuples.
- `countModels_ten_parsimonious` (`[propext, Quot.sound]`): Replacing `ag23TenPatch` in any ambient hypergraph `ctx` supported on ports `< n` is **parsimonious**—it preserves the exact count of **boundary-agreeing** ambient assignments with multiplier **1**:
  $$\mathrm{countModels}(n + 6, \mathrm{ag23TenPatch}(a, b, c, n, \dots, n+5) \cup \mathrm{ctx}) = \bigl|\{\,\rho \in \{0,1\}^n \mid \mathrm{AllMixed}(\rho, \mathrm{ctx}) \land \rho(a) = \rho(b) = \rho(c)\,\}\bigr|.$$
  On an empty context (`ctx = []`, `n = 3`), `countModels 9 ag23TenPatch = 2 = 1 × 2` (`empty_context_counts` in `DER-44984`).

By symmetry of `AG(2,3)`, all **54** intersecting line pairs produce parsimonious `×1` forced-equality patches, whereas the **12** parallel line pairs each yield `6` extensions on `(0,0,0)` and `(1,1,1)` (`erasure_census.json`).

### 3.3 The Hyperforest 3-Boundary Transparency Theorem (Boolean Support vs. Multiplicity)

Any finite library of bounded-size cyclic patches (such as punctured Fano or double-punctured `AG(2,3)`) cannot match inside a diagram whose girth exceeds the library's maximum cycle length, leaving only **acyclic** (hyperforest) local neighbourhoods. We formalize finite 3-uniform hyperforests inductively (`Hyperforest`): starting from an empty edge set, each new 3-edge shares **at most one** vertex with the existing forest and introduces at least two fresh vertices.

- **`hyperforest_three_boundary_transparent` (`[propext, Quot.sound]`):** For *every* finite 3-uniform hyperforest `H` and *every* three distinct ports `a, b, c` (with `¬ isEdge H a b c`), **every** boundary assignment `f : Nat → Bool` on `{a, b, c}` extends to a full satisfying `AllMixed` assignment of `H`.
- **Corollaries (Boolean support):**
  - `hyperforest_sat`: Every finite 3-uniform hyperforest is satisfiable.
  - `hyperforest_forces_no_binary_relation`: No finite 3-uniform hyperforest of arbitrary size can exclude any assignment on 2 distinct boundary ports.
  - `hyperforest_forces_no_nonedge_ternary_relation`: No finite 3-uniform hyperforest of arbitrary size can exclude any assignment on 3 distinct boundary ports that do not already form a single hyperedge.

**Boolean-support qualifier:** Paired with `twoEdgeTree_boundary_iff` (`DER-44978`), where a 2-edge tree already excludes `(0,0,1,1)` and `(1,1,0,0)` on 4 boundary ports, this identifies **`|B| = 4` as the exact arity threshold for Boolean-support exclusion** on non-edge boundaries of acyclic patches. On **exact multiplicity**, structure already appears at `|B| = 2`: a single report `NAE(a, b, x)` projected onto `(a, b)` has extension counts `(1, 2, 2, 1)` on `(00, 01, 10, 11)` (`singleEdge_support_vs_count` in `DER-44984`, §8.1). Any complete **Boolean-support** local-replacement decision procedure on high-girth 3-chromatic hypergraphs (whose existence for every girth is cited as `IMPORTED`, Erdős–Hajnal 1966) must therefore track boundary relations of arity $\ge 4$ or traverse cycles; lower bounds for exact-multiplicity replacement require their own analysis (§8.1).

---

## 4. Global Pole-Flip Involution, Parity Obstruction, and Sealed-Interior Modular Blindness (`DER-44980`)

In `lean4/Computation/ErasureCountingAndBarriers.lean` (`17` public theorems, `2` zero-axiom `[]`, `21` receipt-checked declarations), we analyze exact model counts and signed sums under global pole flip `flipVec`:

- **Exact doubling and odd-count parity obstruction (`totalCountHead_eq_two_mul_halfCount`, `totalCountHead_mod_two_zero`; `unpinned_count_even_on_nonempty`, `unpinned_count_empty_le_one`, `x_or_y_three_models_unpinned_impossible` in `SparseCountingCompiler`, `DER-44991`):** Because `flipVec` is a fixed-point-free involution on nonempty bitvectors preserving `AllMixed`, the total satisfying count on $n+1$ vertices equals `2 * halfCount` (fixing vertex `0` to `false`), hence is always even (`% 2 = 0`), while the empty carrier $n = 0$ has at most $1$ assignment. Consequently, **no unpinned monotone NAE instance on any carrier size can have `3` models**, ruling out raw `×1` `#P` parsimony for arbitrary Boolean formulas such as $x \lor y$ (`or2Formula`, `3` satisfying assignments); `#P` reductions into monotone NAE must therefore target either pinned counts (`ref0 = false`), global-complement orbits (`halfCount`), or the controlled raw identity `#(compile F) = 2 · #F` (§14, `DER-44991`).
- **Direct `SignCancellation` bridge (`signed_sum_vanishes`):** Assigning any weight `f` that flips sign under `flipVec` (`f (flipVec v) = - f v`), `Computation.SignCancellation.involution_cancel` (`DER-12901`) gives `Σ_{v ∈ allBitsHead (n+1)} f v = 0` because `flipVec` has zero fixed points on nonempty vectors.
- **Modular blindness on sealed-interior patches and breached-interior countermodels (`mod2_blindness_countermodel`, `mod5_blindness_countermodel`, `fano_unsealed_interior_breaks_mod5`):**
  - `mod2_blindness_countermodel`: `eq2NonLinear` has `halfCount = 4 ≡ 0 (mod 2)` while `fanoComplete` has `halfCount = 0 ≡ 0 (mod 2)`—so parity of `halfCount` cannot distinguish satisfiable from unsatisfiable diagrams.
  - `mod5_blindness_countermodel`: when a punctured Fano patch has a **sealed interior** (the surrounding context meets the patch exclusively through its declared boundary `{a, b, c}`, as required by `countModels_fano_compression` in §1.3), every boundary-agreeing assignment extends in `5` ways, so `fanoPatch` has `halfCount = 5 ≡ 0 (mod 5)` while `fanoComplete` has `halfCount = 0 ≡ 0 (mod 5)`.
  - **Counterexamples / Excluded Scope (`fano_unsealed_interior_breaks_mod5`, `[propext, Quot.sound]`):** *Countermodel:* Adding the report `NAE(0, 1, 3)` touching interior vertex `3` (`fanoBreached7Nat`, `7` vertices, `7` reports) leaves `8` models (`halfCount = 4 ≢ 0 (mod 5)`); within the **strictly 3-uniform linear** class, attaching an `ag23TenPatch` equality block between boundary port `0` and interior port `3` with fresh remaining ports (`fanoBreachedLinear14Nat`, `14` vertices, `16` reports, `StrictlyLinear`) leaves `2` models (`halfCount = 1 ≢ 0 (mod 5)`). *Obstructs:* Inferring mod-5 divisibility from the syntactic presence of six punctured-Fano triples once interior ports `{3, 4, 5, 6}` are exposed to outside occurrences (mod-5 divisibility can fail, as above, and is no longer guaranteed, even though some contacts such as `NAE(3, 7, 8)` with fresh `7, 8` retain `30` models and `halfCount = 15`).
  - By contrast, `ag23Ten_halfCount_one` has `halfCount = 1` (total `2`) even with a sealed interior, showing that `×1` linear patches avoid introducing a nontrivial modulus factor.

---

## 5. Cost-Model Independence via Constructive Bounded-Query Oracle Algebra (`DER-44981`)

`Computation.PolyTimeClasses` (`DER-191`) defines `InP M L`, `NP M pair L`, and `PEqualsNP M pair` relative to four abstract structures: `CostModel`, `PairLen`, `Projection`, and `PairTransport`. In `DER-191`, `fnModel_PEqualsNP` already shows that all four structures are satisfied by a model in which `PEqualsNP` **holds**.

In `lean4/Computation/CostModelIndependence.lean`, we construct a separating model in which all four structures hold and `PEqualsNP` **fails**, without `Classical.choice`:

1. **Adaptive bounded-query oracle algebra (`OProg`):** Inductive finite AST closed under `id`, `const`, `proj1`, `querySameLen`, `pmap`, `guard`, `comp`, and `branch`, evaluated by `evalWithLog O p w` returning `(output, stepCost, queryLog)`.
2. **Exact structural laws:** Every `OProg` satisfies `evalWithLog_size_law`, static query bound `(evalWithLog O p w).2.2.length ≤ queryBudget p` (`queries_le_budget`), and exact query locality (`evalWithLog_agree`). For every oracle `O : Word → Bool`, `(oModel O, tpair)` instantiates `CostModel`, `PairLen`, `Projection`, and `PairTransport`.
3. **NP membership (`searchLang_in_NP`):** For every `O`, the unary-length search language `searchLang O x := ∃ y, y.length = x.length ∧ O y = true` lies in `NP (oModel O) tpair`, verified by `.querySameLen` in linear cost and 1 oracle query.
4. **Constructive stage diagonalization (`diagOracle`):** Using explicit total coding/decoding `encodeOProg`/`decodeOProg` (`decode_encodeOProg`) and constructive pigeonhole choice `firstUnqueried` (`firstUnqueried_some`), we build a computable length-separated stage sequence `stage : Nat → Nat × List Word` and freeze `diagOracle w := (stage (w.length + 1)).2.contains w`. At stage `e = encodeOProg p`, choosing `L = curLen + queryBudget p + 1` ensures `queryBudget p < 2^L` and diagonalizes `p` on `0^L` while keeping all earlier stages unchanged (`diagOracle_eq_stage`).
5. **Independence theorem (`no_oprog_decides_diag`, `diag_not_PEqualsNP`, `pequalsnp_independent_of_costmodel_laws`):** No `p : OProg` decides `searchLang diagOracle` at any cost, so `¬ PEqualsNP (oModel diagOracle) tpair`. Paired with `fnModel_PEqualsNP`, `PEqualsNP` is independent of the four abstract `PolyTimeClasses` laws.

### 5.1 Repository Status Sync (`04dd962fe`): `OWE-54` and `OWE-62` Discharged, `OWE-51` Open

On `main` (`04dd962fe` / `dag/terms_ledger.md`), both **`OWE-54`** (`tm_cost_model_laws`: concrete binary tape machine `CostModel`, `PairLen`, `Projection`, `PairTransport` across `DER-16212`, `DER-16223`, `DER-16229`–`DER-16239`) and **`OWE-62`** (`standard_complexity_class_equivalence`: two-way equivalences `p_iff` and `np_iff` between `InP model` / `NP model tpair` and conventional state-accepting binary Turing machines `StandardP` / `StandardNP` in `lean4/Computation/StandardTapeClasses.lean`, `DER-16233`) are **discharged** (`DISCHARGED_PROOF_OBLIGATION`), whereas **`OWE-51`** (`p_versus_np_open_question`) **remains `OPEN`** (`OPEN_PROOF_OBLIGATION`). Header and declaration docstrings in `lean4/Computation/PolyTimeClasses.lean` are synced in this revision to record that exact state.

### 5.2 Holding Run Charge Fixed at Output Length: Admitted Grammar vs Run Charge (`DER-44985`)

In `lean4/Computation/WitnessedOccurrenceCost.lean`, we test whether `fnModel_PEqualsNP` arises from charging output length `(out e w).length` by equipping **both** `fnModel` (`Word → Word`) and the bounded-query diagonal-oracle algebra (`oOutLenModel diagOracle`) with the **exact same output-length charge on every run** (`SameRunChargeAsOutputLength`: `steps e w = (out e w).length`) and **same pairing `tpair`**, satisfying all four repository structures (`CostModel`, `PairLen`, `Projection`, `PairTransport`):

| Admitted programs | Charge on every run | Checked result |
|---|---|---|
| All host functions `Word → Word` (`fnModel`) | Output length `(out e w).length` | `PEqualsNP fnModel tpair` holds; for every `L`, both `InP fnModel L` and `NP fnModel tpair L` coincide with `Nonempty (DecidablePred L)` (`0 Classical.choice`, retaining distinct occurrences and opposite answers) |
| Bounded-query oracle programs `OProg` with `diagOracle` (`oOutLenModel diagOracle`) | Output length `(out p w).length` | `¬ PEqualsNP (oOutLenModel diagOracle) tpair`: `searchLang diagOracle` (`∃ y` of length `|x|` receiving `true` from `diagOracle`) lies in `NP` (`1` oracle query when `y` is supplied) and outside `P` when `y` is erased |

Checked together in `grammar_vs_output_length_charge_separation` (`fnModel_inP_iff_decidablePred`, `fnModel_np_iff_decidablePred`, `fnModel_retains_distinct_occurrences_and_opposite_verdicts`, `querySameLen_single_query_on_supplied_second_end`, `searchLang_in_NP_outLen`, `no_oprog_decides_diag_outLen`, `diag_outLen_not_PEqualsNP`), this separates **(a) what a calculation may do (admitted grammar)** from **(b) what it pays for doing it (run charge)**: in Lean's constructive core (`0 Classical.choice`), `fnModel` retains `[true] ≠ [false]` and opposite verdicts while collapsing cost distinctions onto host decidability `Nonempty (DecidablePred L)`, whereas restricting the admitted grammar to `OProg` leaves the diagonal failure intact under the exact same output-length charge when `y` is erased.

### 5.3 Three Symmetry Targets with Both Base and Total-Space Actions Named (`DER-44985`)

A section $s : B \to E$ of a projection $q : E \to B$ is already a **witness selector**, not a mere decision predicate. To avoid conflating witness existence with witness selection or forgetting the base action, `lean4/Computation/WitnessedOccurrenceCost.lean` (`22` public theorems, `11` zero-axiom `[]`) separates **three** explicit targets with both actions `actE : E → E` and `actB : B → B` named:

1. **Decision (`FibreDecision q d`):** Does the fibre over $b \in B$ contain at least one legal witness ($\exists e,\; q(e) = b \iff d(b) = \mathrm{true}$)?
2. **Ordinary witness selection (`IsSection q s`):** Can we return a deterministic witness $s(b) \in E$ satisfying $q(s(b)) = b$?
3. **Equivariant witness selection (`IsEquivariantSection q actE actB s`):** Can we return a section intertwining the specified actions on **both** spaces, $s(\mathrm{actB}(b)) = \mathrm{actE}(s(b))$?

Naming both `actE` and `actB` distinguishes two different projections that arise around the punctured Fano patch (`erasure_census.json`):

- **Forgotten-base two-occurrence projection (`minimalBoolSharedFirstEnd`, `shared_first_end_two_targets`, `fano_two_witness_shared_first_end`, `0` axioms `[]`):** Over $q : \mathrm{Bool} \to \mathrm{Unit}$ with $\mathrm{actE} = \mathrm{not}$ and trivial base action $\mathrm{actB} = \mathrm{id}_{\mathrm{Unit}}$, decision is trivial, **`2`** ordinary deterministic sections exist (`section_exists_on_shared_first_end`), and **`0`** equivariant sections exist (`no_section_on_two_fibre_respects_swap`).
- **Actual punctured-Fano boundary projection (`fano_boundary_projection_equivariant_sections`, `0` axioms `[]`):** Projecting the `10` legal 7-port colourings (`5` above `000` and `5` above `111`) onto the two legal boundary poles $\{000, 111\} \cong \mathrm{Bool}$, global pole flip $\rho \mapsto \neg\rho$ acts non-trivially on **both** total space (`fanoActE`) and boundary (`actB = not`, exchanging `000 ↔ 111`). Although **`0`** full 7-port colourings are fixed by global pole flip, there are **`25`** ($5 \times 5$) ordinary sections and **`5`** equivariant sections—each choosing any legal interior lift $e_0$ over `000` and pairing it with $\neg e_0$ over `111`.
- **Counterexamples / Excluded Scope:** *Countermodel:* `fano_boundary_projection_equivariant_sections` (`0` fixed full colourings coexisting with `5` equivariant sections under `actB = not`). *Obstructs:* Inferring absence of equivariant boundary sections from absence of global-flip-fixed full colourings without checking whether `actB` acts freely on the base.

**Scope note on oracle models:** In §5 and §5.2, `OProg` carries a static per-program query budget `queryBudget p` to test the abstract `PolyTimeClasses` laws; the full unbounded-loop Turing-machine relativization over `StandardTapeClasses` (`DER-16233`)—both separating and collapsing—is established in §10 (`DER-44987`).

---

## 6. Arbitrary-Arity Strictly Linear `×1` Parsimonious Patch Algebra (`DER-44982`, Track B Part 1)

Slice 2 (`DER-44978`) characterized boundary relations using repeated-port triples and non-unit multiplicities. In `lean4/Computation/ParsimoniousPatchAlgebra.lean` (`27` public theorems, `4` zero-axiom `[]`, `43` receipt-checked declarations, `[propext, Quot.sound]`), we strengthen both requirements simultaneously to **strict 3-uniform linearity** (`StrictlyLinear`: 3 distinct ports per report and at most 1 shared port between any two distinct reports) and **exact `×1` parsimony** over an **explicitly finite carrier**: `LinearParsimoniousRealized R` carries an exhaustive, duplicate-free finite port list `allPorts : List P` (`allChainPorts_nodup`, `mem_allChainPorts`), and `linearParsimoniousRealized_iff_fin` (`allSumPorts_nodup`, `mem_allSumPorts`) establishes exact two-way equivalence with the `Fin (k + m)` predicate `LinearParsimoniousFin R` (boundary embedded at indices `0..k-1`, unique `Fin (k + m) → Bool` extension on allowed boundaries, zero on forbidden boundaries).

### 6.1 Mechanized 27-Vertex, 30–34-Triple Ternary Census (All 16 Masks)

Following `sources/review_526_witnesses/check_526.py`, `ternaryPatch27 mask` places three disjoint copies of `ag23TenPatch` (`27` ports, `30` base triples) on the three boundary coordinates—each copy supplying four agreed ports `{1, 2, 3, 6}` and four negated ports `{4, 5, 7, 8}` with unique interior realization—and attaches one fresh-port extra NAE triple for each forbidden antipodal pair (`0` to `4` extra triples):

- `ternaryPatch27_strictlyLinear_all16`: Every mask `mask : Fin 16` satisfies `StrictlyLinear (ternaryPatch27 mask)` with `30 ≤ length ≤ 34`.
- `ternaryPatch27_exact_one`: For every `mask : Fin 16` and every `(a, b, c) : Bool^3`, `ternaryPatch27 mask` admits a unique extension `blockVal27 a b c` when `ternaryRelOfMask mask a b c = true` and zero extensions when `false`.

### 6.2 Deterministic Self-Dual 3-to-1 Gate and Variable-Chain Linear Compiler

Standard Tseitin NAE splitting fails `×1` parsimony because an auxiliary bit is unconstrained (multiplicity `2`) whenever both halves of a split clause are already mixed. To obtain exact `×1` parsimony at every arity $k \ge 3$, we introduce the self-dual 3-to-1 gate relative to anchor pole $u_1$:
$$\mathrm{relOr3}(u_1, u_2, u_3) := \begin{cases} u_1 & \text{if } u_2 = u_1 \land u_3 = u_1, \\ \neg u_1 & \text{otherwise.} \end{cases}$$

- **`detGate_iff` (0 axioms):** Three distinct-variable width-3 signed NAE clauses `NAE(u₂, u₃, !t) ∧ NAE(u₁, !u₂, t) ∧ NAE(u₁, !u₃, t)` uniquely determine `t = relOr3 u₁ u₂ u₃` across all 16 Boolean inputs.
- **`antipodalSplitClauses_distinct` & `antipodalSplitClauses_iff`:** Chaining `m = k - 3` deterministic gates splits any width-`k` antipodal-pair exclusion into `3(k - 3) + 1` distinct-variable signed NAE-3 clauses with every auxiliary variable uniquely fixed by the boundary `b`.
- **`compileLinear_strictlyLinear` & `compileLinear_allMixed_iff`:** Expanding every variable `v` into a chain of `L` linked `ag23TenPatch` equality blocks (`ChainPort V L`) and reading each clause literal from a never-reused non-junction port (`slot 1` = port `2` for positive, `slot 3` = port `4` for negated) compiles any distinct-variable signed NAE-3 system into a strictly 3-uniform, strictly linear monotone patch with exact `×1` unique lift, equipped with an explicit duplicate-free finite port enumeration (`allChainPorts_nodup`, `mem_allChainPorts`).

### 6.3 Main Arbitrary-Arity Characterization (`arbitrary_arity_linear_parsimonious`, `arbitrary_arity_linear_parsimonious_fin`)

Combining `k = 0, 1` (empty patch / `ag23Lines`), `k = 2` (a single `ag23TenFin` on ports `(0, 1)` for `EQ_2` and `(0, 4)` for `NEQ_2`), and `k = m + 3` (`antipodalSplitClauses` + `compileLinear`) yields on both `allPorts`-enumerated carriers and `Fin (k + m)`:
$$\text{For every } k \in \mathbb{N} \text{ and decidable } R : (\mathrm{Fin}\ k \to \mathrm{Bool}) \to \mathrm{Bool},\quad \mathrm{LinearParsimoniousFin}(R) \iff \mathrm{LinearParsimoniousRealized}(R) \iff \forall b,\; R(\neg b) = R(b).$$

---

## 7. Fano Dual-Interface Retraction, Planar Matchgate Fan Geometry, Crossing Normalizations, and Affine-Cover Lower Bound (`DER-44983`, Track B Part 2)

In `lean4/Computation/FanoRetractionAndMatchgates.lean` (`34` public theorems, `13` zero-axiom `[]`, `39` receipt-checked declarations, `[propext, Quot.sound]`), we integrate all 19 theorems of the Holographic Retraction Gambit (`sources/fano_retraction_gambit/FanoRetractionProbe.lean`), formalize explicit planar fan chord geometry and both disjoint-crossing normalizations, and establish the exponential binary-affine-cover lower bound on the easy chain.

### 7.1 Dual-Interface Fano Cover and Conditional Fixed-Target Completeness

- **Surviving-line cover (`canonical_present_line`, `present_line_iff`, `all_rows_lift_iff`, `present_line_count`):** Exposing a surviving line `(a, u, v)` of the same 6-report punctured Fano patch realizes `mixedBit a u v` directly (with extension count `3` when `u = v ≠ a` and `1` when `u ≠ v`). Putting three anchor-rotated copies in parallel yields uniform multiplicity **`3`** per legal triple (`three_rotations`, `fixed_readout_weight`) and scales total counts on any `m`-report instance by **`3^m`** (`total_rotated_count`).
- **Fixed-target completeness (`encoder_spec`, `reduces_iff_inP`, `universality_iff_pequalsnp`):** Over `PolyTimeClasses` (`DER-191`), assuming the declared `CostModel` can decide the fixed 3-bit deleted-line Fano boundary language in polynomial time and recode acceptance/rejection words to `000`/`001` in polynomial time, polynomial-time reduction of every NP language to that fixed Fano boundary target is equivalent to `PEqualsNP`.

### 7.2 Explicit Section Coexisting with Failed Sign Descent

- **`exchange_global_flip`, `section_and_failed_sign_descent`, `no_binary_exchange_factor`, `odd_fibre_survives_signs`:** Under the pole-flip-invariant exchange sign `(-1)^((u xor a)(v xor a))`, each 5-element legal fibre of `fanoPatch` has `2` positive and `3` negative lifts (and more generally any 5 unit signs have nonzero sum). Instantiating `LGGR.PrimitiveDifference` (`DER-16038`) on legal lifts with residual recording boundary-pole difference and exchange-sign difference exhibits an explicit constant-size section while `DeltaCongruent` fails, ruling out a binary quotient residual factor.

### 7.3 Matchgate Crossing Repair, Planar Fan Chord Geometry, and Disjoint-Crossing Normalizations

- **Walsh–Hadamard NAE table and Pfaffian repair (`walsh_nae_table`, `wire_is_weighted_equality`, `crossing_residuals`, `crossing_and_correction`, `closed_cancellation`):** The unnormalized Walsh transform of a single NAE report grouped by Hamming weight is `[6, 0, -2, 0]`. For 4-terminal weighted equality wires `W(a,b) = 5[a=b]`, the ordinary crossing `X = W(a,c)W(b,d)` has Pfaffian residual `1250`, whereas the fermionic crossing `F = (-1)^(ab) X`, the adjacent closure `C`, and the `1111`-pin `P` all have residual `0`, satisfying `X = F + 50P`. Closing `F` against `C` cancels `1,250` ordinary completions to signed sum `0`.
- **Unit-wire crossing cancellation (`unit_crossing_algebra`, `double_crossing_cancels_in_any_closure`):** For unit equality wires `X_u = F_u + 2P`, composition of 4-terminal 2-to-2 transfer operators satisfies `F_u ∘ F_u = I`, `F_u ∘ P = P ∘ F_u = -P`, and `P ∘ P = P` (0 axioms). Consequently, two consecutive crossings of the same carried wire pair satisfy `(F_u + 2P) ∘ (F_u + 2P) = I` identically inside **any** external 4-terminal linear closure `ext : Bool → Bool → Bool → Bool → Int`—collapsing the naive `4`-term expansion to **`1`** planar term.
- **`k`-crossing single-wire fan collapse and explicit planar chord geometry (`crossing_fan_two_terms`, `planarFanChords_length`, `planarFanChords_planar_noncrossing`, `phasedWire_parallel_pfaffian_zero`, `planar_fan_ordinary_and_fermionic`):** Conditioning on the carried bit `pole ∈ {false, true}` of a single wire `(a, a')` crossing `k` parallel wires `(b_i, b'_i)` decomposes both the ordinary fan (`fanOrdinary`) and the fermionic fan (`fanFermionic`) into **`2`** pole-pinned diagrams (`evalPlanarFanDiagram false ferm` + `evalPlanarFanDiagram true ferm`, `planar_fan_ordinary_and_fermionic`), beating the naive `2^k` expansion for every `k ≥ 2`. On cyclic disk boundary `0 .. 2k + 1`, each pole-conditioned diagram pins the two carried ends separately at positions `0` and `k + 1` and places **exact length `k`** nested equality or Z-phased-equality chords `(1 + i, 2k + 1 - i)` in `planarFanChords k` (`planarFanChords_length`, e.g., `planarFanChords 1 = [⟨1, 3⟩]` with pins at `0` and `2`), with `planarFanChords_planar_noncrossing` establishing strict endpoint separation `0 < c.u < k + 1 < c.v ≤ 2k + 1` and pairwise `¬ ChordsCross c₁ c₂`. Within each pinned diagram, parallel pairs of `phasedWire` satisfy `fourPortResidual = 0` (`phasedWire_parallel_pfaffian_zero`, `0` axioms `[]`); because the Pfaffian constraint is quadratic, summing two Pfaffian-zero diagrams need not preserve zero residual on the unpinned sum—already at $k = 1$, each pinned diagram and `unitFermionic` have `fourPortResidual = 0`, whereas `fourPortResidual unitOrdinary = 2` (`unit_crossing_algebra`).
- **Disjoint-pair contrast and explicit wire-weight normalizations (`disjoint_crossings_closure`, `disjoint_two_crossings_normalizations`, `0` axioms `[]`):** Two crossings `X = F + 50P` on disjoint wire pairs cancel to signed sum `0`, showing that `4 -> 1` survival requires shared-pair topology rather than applying to disjoint pairs; the unsigned magnitudes depend on the closing-wire normalization:
  - **Weight-5 `adjacent` closure (`W(a,b) = 5[a=b]`, matching `closed_cancellation`'s `1,250` per copy):** Two independent copies give unsigned total $1250^2 = \mathbf{1{,}562{,}500}$ and four signed contributions **`+390,625, -390,625, -390,625, +390,625`** summing to `0`.
  - **Unit-weight `unitAdjacent` closure (`[a=b]`, giving `50` per copy):** Two independent copies give unsigned total $50^2 = \mathbf{2{,}500}$ and four signed contributions **`+625, -625, -625, +625`** summing to `0`.

### 7.4 Mechanized Exponential Binary-Affine-Cover Lower Bound on the Easy Chain

- **`chainLinkTuples_length`, `chainRelReadouts_length`, `easy_chain_linear_witness`, `chainRelReadouts_legal`, `affine_subspace_chain_card_le`, `easy_chain_affine_cover_lower_bound`:** Consider the loose `m`-link chain `NAE(x_{i-1}, y_i, x_i)` (`i = 1..m`), which admits a trivial linear-time satisfying assignment (`x_i = false, y_i = true`, `easy_chain_linear_witness`). Under the invertible binary linear recoding `(x_0, (y_i ⊕ x_{i-1}, x_i ⊕ x_{i-1}))`, the legal support is `Bool × ({01, 10, 11})^m` of exact size `2 · 3^m`. Any binary affine subspace contained in this support has cardinality at most `2 · 2^m` (`affine_subspace_chain_card_le`, established by induction on `m` using coset-size splitting on each 2-bit block). Therefore every finite list of binary affine subspaces contained in the legal support that covers all legal readouts satisfies:
  $$3^m \le \mathrm{sectors.length} \cdot 2^m \qquad \bigl(\text{i.e., } \mathrm{sectors.length} \ge \lceil (3/2)^m \rceil\bigr).$$
  Thus an exponential blowup in explicit global affine-sector covers occurs already on a linearly decidable chain and does not by itself separate hard from easy instances.

---

## 8. Local-Replacement Cost Systems and Bounded-Degree Graph Reversal Barrier (`DER-44984`, Track C + Reversal Barrier)

In `lean4/Computation/ReplacementCostAndReversalBarrier.lean` (`26` public theorems, `3` zero-axiom `[]`, `51` receipt-checked declarations, `[propext, Quot.sound]`), we formalize Track C's two local-replacement cost systems and establish the single-occurrence-flip reversal defect barrier across chains, stars, and bounded-degree graphs.

### 8.1 Two Local-Replacement Systems: `SupportDeriv` vs. `CountDeriv`

We define two inductive derivation trees over any finite report list `rs : List (Report Nat)`:
- **`SupportDeriv rs`:** Leaves are input reports (`3` ports, Boolean `mixedBit`), combined by pointwise `&&` (`combine`) and existential projection `||` over `x ∈ {false, true}` (`project`).
- **`CountDeriv rs`:** Leaves are `0/1` indicator tables of input reports, combined by exact `Nat` multiplication (`combine`) and exact `Nat` summation over `x ∈ {false, true}` (`project`).

Both systems carry explicit cost measures: `peakArity` (maximum table arity across the derivation) and `totalEntries` (sum of `2^{|ports|}` across all nodes), and both support sound refutations. On a satisfying assignment `supportDeriv_sound` gives `true` and `countDeriv_sound` gives a positive weight. In unrestricted `CountDeriv`, projecting a non-live port a second time scales the table by `2` (`(1, 2, 2, 1) -> (2, 4, 4, 2)` on `NAE(0, 1, 2)`, §11); §11 (`DER-44988`) indexes read-once `ContractionDeriv` by its live port list so exact marginalization forbids double projection, and establishes that **every** nonnegative `CountDeriv` projects onto a same-shape, same-cost `SupportDeriv` Boolean shadow (`countDeriv_shadow_eval`).

- **Single-edge separation (`singleEdge_support_vs_count`, `singleEdge_two_system_fixture`):** On `rs = [Report.mk 0 1 2]` projected onto `[0, 1]`, both derivations have identical `peakArity = 3` and `totalEntries = 8 + 4 = 12`, yet `dSup` evaluates to constant `true` while `dCnt` outputs `(1, 2, 2, 1)` on `(00, 01, 10, 11)`.
- **Acyclic `|B| ≤ 3` blindness of `SupportDeriv` (`supportDeriv_local`, `supportDeriv_hyperforest_le3_trivial`):** Lifting `hyperforest_three_boundary_transparent` (`DER-44979`), any `SupportDeriv H` over any finite 3-uniform hyperforest `H` whose output ports lie inside three distinct non-edge ports `{a, b, c}` evaluates identically to `true` on every assignment.
- **Concrete Fano refutation cost (`fano_support_refutation`):** An explicit `SupportDeriv` tree refutes `fanoComplete` (`ports = []`, `eval ρ = false` for all `ρ`) at `peakArity = 7` and `totalEntries = 599`.

### 8.2 Reversal Defect Barrier Under Single-Port Flips and Simultaneous Report Defects

Every reversal lower bound below holds relative to an explicit **task** (transitioning from a satisfying colouring to its global pole complement), **permitted move** (**single-occurrence flips** `FlipWalk`, changing at most one port per step), and **cost measure** (**peak simultaneously violated reports** `totalDefect` along the walk):

- **PR #526 companion witnesses (`empty_context_counts`, `chain_route`, `hub_flip_cost`, `hub_sum`, `star_peak`):** All 5 theorems of `Review526.lean` are verified inside the core library: a single block reverses between `79` and `432` with peak defect `2` (`chainSteps9 = [0, 4, 2, 5, 3, 6, 7, 8, 1]`), while flipping the shared hub port `0` of a `t`-copy star forces `beforeHub + afterHub ≥ 2t` and hence peak defect **`≥ t`** even along walks that revisit states.
- **All-length `t`-copy chain gluing theorem (`chain_reversal_peak_le_two`):** Upgrading the companion's prose gluing argument to an inductive Lean theorem for **every** `t : Nat`, the `t`-copy chain (`8t + 1` ports, `10t` reports) has zero defect at `chainPoleVal false` and `chainStageState t` (the full pole complement on all `8t + 1` ports) and admits an explicit single-port `FlipWalk` whose simultaneous defect **never exceeds `2`**.
- **Bounded-degree graph / expander reversal lower bound (`cross_edge_has_defect`, `graphDefect_ge_cutSize`, `graph_discrete_ivt`, `graph_expander_reversal_barrier`):** Given any graph `G = (Fin n, edges)`, attach one disjoint `ag23TenPatch` block per edge `e = (u, v)` connecting shared vertex ports `u, v` at patch ports `0, 1` with `7` private interior ports (`max(4, 3Δ(G))` occurrence degree). Every crossing edge `ρ(u) ≠ ρ(v)` forces at least `1` violated report in its disjoint block (`cross_edge_has_defect`), so `totalDefect ρ ≥ cutSize edges (fun v => ρ (.vertex v))` (`graphDefect_ge_cutSize`). Because any single-port flip increases vertex popcount by at most `1`, the discrete intermediate value theorem (`graph_discrete_ivt`) forces every single-port reversal walk from all-`false` vertices to all-`true` vertices to pass through a `target`-vertex cut—yielding peak simultaneous defect at least the `target`-cut expansion `h` (`graph_expander_reversal_barrier`).
- **Concrete 3-regular Petersen witness (`petersen_3regular`, `petersen_bisection_ge_five`, `petersen_reversal_barrier`):** On the 3-regular Petersen graph (`10` vertices, `15` edges, `150` reports, max occurrence degree `≤ 9`), an exhaustive kernel-checked sweep over all `2^10 = 1,024` vertex subsets verifies that every 5-vertex cut crosses at least `5` edges (`petersen_bisection_ge_five`). Hence every single-port reversal walk on the Petersen assembly suffers peak defect **`≥ 5`**, separating it from the equal-size `15`-block chain (`150` reports, peak **`≤ 2`**).
- **Representation-sensitive scope note:** A large single-port reversal barrier does **not** make decision or model counting hard on `graphAssembly G`: changing the permitted move from local single-port flips to global connected-component parity propagation computes `#Models(graphAssembly G) = 2^{c(G)}` directly (§13, `DER-44990`).

---

## 9. Strictly 3-Uniform Linear Machine Compiler and Unused-Flag Accounting (`DER-44986`)

Slice 1 (`DER-44977`) compiled `LocalTableau.Machine` (`DER-16200`) through `SATGraphGadgets.cnf_to_nae` (`DER-16210`), which emitted repeated-port triples such as `(flag, bot, bot)`. In `lean4/Computation/LinearMachineCompiler.lean` (`20` public theorems, `27` receipt-checked declarations, `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`), we build a direct strictly 3-uniform linear equisatisfiable compiler on `LocalTableau.Machine` using `compileLinear` from `DER-44982`:

- **Three distinct reference wires (`refEqClauses_distinct`, `refEqClauses_iff`):** Over the rectangular finite carrier `FinLinWire V C M`, three distinct constant reference wires `ref0, ref1, ref2` are pinned equal by four distinct-variable signed NAE-3 clauses, eliminating every repeated port in empty, unit, binary, and arbitrary-width clause splits (`chainDistinct_distinct`, `topClauseDistinct_distinct`, `cnfToDistinctSigned_distinct`, `cnfToDistinctSigned_length`, `cnfToDistinctSigned_iff`).
- **Occurrence-copy linear compilation (`compileLinear_length`, `cnfToLinearMonotone_strictlyLinear`, `cnfToLinearMonotone_iff`, `cnfToLinearMonotone_length`):** Piping `cnfToDistinctSigned f` through `compileLinear` (`DER-44982`) yields a strictly 3-uniform, strictly linear pure monotone `AllMixed` hypergraph of exact report count `10 * (|baseVars| + C * M + 3) * (4 + C + Σ|c|) + (4 + C + Σ|c|)`.
- **Direct finite-carrier `LocalTableau.Machine` reduction (`mem_allBoundedTableauVars`, `allBoundedTableauVars_length`, `boundedFormula_iff`, `boundedFormula_size`, `local_machine_to_strictly_linear_monotone`):** Bounding the tableau variable carrier to `BoundedTableauVar w t` (`(t + 1) * w + t` variables) compiles every clocked nondeterministic `LocalTableau.Machine w` (with tap arity `≤ k`) directly into `compileMachineLinear m s t` satisfying `StrictlyLinear`, exact acceptance equisatisfiability, clause count `≤ w + t * (w * 2^(k + 1)) + 1`, and max clause width `≤ k + 2`.
- **Unused-flag `2^U` factor on `FinLinWire` (`finLinWire_unused_flag_doubles_witness` in `DER-44991`):** Because `FinLinWire V C M` allocates `M` flag slots per clause for the common maximum clause width `M` while clause `c` constrains only `|c|` slots, `U = Σ_c (M - |c|)` unused flags remain unconstrained—introducing an extra factor $2^U$ on satisfiable inputs (alongside non-deterministic Tseitin split multiplicities and quadratic `(|V| + C·M) · |cs|` chain sizing). Equisatisfiability in `DER-44986` is unaffected; §14 (`DER-44991`) replaces both `FinLinWire` and `compileLinear` with `SparseWire` (`U = 0`), `relOr3` deterministic splits, and sparse per-variable occurrence chains (`O(|V| + Σ|c|)`).

---

## 10. Full Two-Sided Baker–Gill–Solovay Oracle-Tape Relativization on `StandardTapeClasses` (`DER-44987`)

Slice 5 (`DER-44981`) and Slice 9 (`DER-44985`) established independence of `PolyTimeClasses.PEqualsNP` using the static-budget oracle AST `OProg`. In `lean4/Computation/OracleTapeBGS.lean` (`37` public theorems, `93` receipt-checked declarations, `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`), we extend `Computation.StandardTapeClasses` (`DER-16233`) with an explicit write/clear/query oracle tape supporting arbitrary unbounded loops and adaptive polynomial-time queries, and mechanize **both** directions of **Baker, Gill, and Solovay (1975)**:

- **Conservative equivalence at the empty oracle (`standardP_subset_oracleP`, `standardNP_subset_oracleNP`, `oracleP_empty_iff_standardP`, `oracleNP_empty_iff_standardNP`, `oraclePEqualsNP_empty_iff`):** At `O = fun _ => false`, `OracleP O` coincides identically with `StandardP`, `OracleNP O` with `StandardNP`, and `OraclePEqualsNP O` with `∀ lang, StandardNP lang → StandardP lang`.
- **Separating oracle `B` (`searchVerifier_in_OracleP`, `searchLang_in_OracleNP`, `decodeSpec_encodeSpec`, `bgsOracle_eq_stage`, `no_otm_decides_bgs`, `bgs_separating_oracle`):** A 20-state single-tape oracle TM verifies `tpair x y` in `≤ 5(|w| + 1)² + 4|w| + 4` steps, placing `oracleSearchLang O ∈ OracleNP O` for every `O`, while total Cantor specification coding and stage diagonalization at `c(L + 1)^d < 2^L` construct a computable `bgsOracle` satisfying `¬ OraclePEqualsNP bgsOracle`.
- **Collapsing oracle `A` (`otmTrace_init_query_len_lt`, `collapseQueryWord_len_gt`, `bgsCollapseFuel_stabilize`, `bgsCollapseOracle_query`, `oracleP_of_cleanQuery`, `collapseQueryClean_out`, `collapseQueryClean_poly`, `collapseQueryClean_out_len`, `bgs_collapsing_oracle`):** For a verifier specification `s : OTMSpec` (`e = encodeNPSpec s cw dw`) and input `x`, the formalization distinguishes three quantities: the certificate-length bound `B = npWitBound cw dw |x| = cw * (|x| + 1)^dw`, the verifier simulation-step bound `T = npStepBound s.c s.d cw dw |x| = s.c * (2|x| + 2 + B + 1)^{s.d}` (`verifier_budget_le_npStepBound`), and a padding bound `M ≥ T`. Queries are encoded as `collapseQueryWord e x (M + 1) = tpair (decodeWord e) (tpair x (List.replicate (M + 1) true))`, whose length strictly exceeds `M ≥ T` (`collapseQueryWord_len_gt`), whereas every nested oracle query issued from a fresh empty oracle tape during `T` steps has length strictly `< T` (`otmTrace_init_query_len_lt`). Fuel-bounded evaluation `bgsCollapseFuel` therefore stabilizes for all `fuel ≥ |w|` (`bgsCollapseFuel_stabilize`), yielding a computable collapsing oracle `bgsCollapseOracle w := bgsCollapseFuel |w| w` that tests `wordsUpTo B`—i.e., whether there exists a certificate `y` of length `|y| ≤ B` (distinct from `|y| ≤ T`) on which `otmTrace bgsCollapseOracle s.p T (otmInit s.start (tpair x y))` halts in an accepting state (`bgsCollapseOracle_query`). Choosing `(C, D)` with `npStepBound s.c s.d cw dw m ≤ C * (m + 1)^D` (`npStepBound_poly`), the clean routine `collapseQueryClean e C D` writes `collapseQueryWord e x (C * (|x| + 1)^D + 1)` in `PolyBounded` steps `≤ cq * (|x| + 1)^dq` with constants `(cq, dq)` depending on the fixed verifier code `e` and `(C, D)` (`collapseQueryClean_poly`, `collapseQueryClean_out_len`), and `oracleP_of_cleanQuery` compiles it into a deterministic `OTMProgram`, yielding `bgs_collapsing_oracle : OraclePEqualsNP bgsCollapseOracle`.

#### WDE-35: Two-Sided Oracle-Tape Relativization (`bgs_full_relativization`)

**Statement** `bgs_full_relativization` establishes `(∃ B : Word → Bool, ¬ OraclePEqualsNP B) ∧ (∃ A : Word → Bool, OraclePEqualsNP A)` (witnessed by `bgsOracle` and `bgsCollapseOracle`) over the unbounded-loop oracle-tape extension of `StandardTapeClasses`, alongside empty-oracle equivalence `(∀ lang, OracleP (fun _ => false) lang ↔ StandardP lang)` and `(∀ lang, OracleNP (fun _ => false) lang ↔ StandardNP lang)` (`oracleP_empty_iff_standardP`, `oracleNP_empty_iff_standardNP`, `oraclePEqualsNP_empty_iff`).

**Holds On (Terms)** `S0_lean_core_host` (`[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`) over `Computation.StandardTapeClasses` (`DER-16233`).

**Discharges / Extends** Completes both sides of Baker–Gill–Solovay (1975) inside Omega Codex's core Turing-machine stack (`DER-44987`), discharging the collapsing-oracle follow-up left open in `v0.4`.

**Counterexamples / Excluded Scope** *Countermodel:* `bgsCollapseOracle` (`OraclePEqualsNP bgsCollapseOracle`) paired with `bgsOracle` (`¬ OraclePEqualsNP bgsOracle`). *Obstructs:* Any proof strategy for or against `OWE-51` (`StandardP` vs `StandardNP`) whose steps relativize unchanged to arbitrary oracle-tape machines `OTMProgram`.

**Lean / Rust / Receipt Pointers** [`lean4/Computation/OracleTapeBGS.lean`](../../../../../fm/lean/Math/Computation/OracleTapeBGS.lean), [`der_44987_oracle_tape_bgs.md`](../../../../../dag/derivations/29_computation/der_44987_oracle_tape_bgs.md), [`computation_oracle_tape_bgs_verification.json`](../../../../../dag/derivations/29_computation/evidence/lean_receipts/computation_oracle_tape_bgs_verification.json).

---

## 11. Exact Live-Port `ContractionDeriv` Marginals, the Boolean Shadow Theorem, and Factor-Rank Lower Bounds (`DER-44988`)

In `lean4/Computation/CountDerivLowerBounds.lean` (`54` public theorems, `4` zero-axiom `[]`, `97` receipt-checked declarations, `[propext, Quot.sound]`), we repair the exact read-once contraction interface, relate nonnegative counting derivations to Boolean support derivations, and establish both treewidth and exact-`Int` factor-rank lower bounds:

- **Live-port-indexed `ContractionDeriv` and exact marginal semantics (`ContractionDeriv`, `ContractionDeriv.ports_eq`, `ContractionDeriv.elimVars_nodup_and_disjoint`, `contractionDeriv_eval_eq_marginal`, `double_projection_guard_and_overcount_witness`):**
  - *Interface repair:* Indexing `ContractionDeriv rs : List (Fin rs.length) → List Nat → Type` by both absorbed report indices `L` and current live ports `P`, `ContractionDeriv.project` requires **both** liveness (`hlive : x ∈ P`) **and** closure (`hclosed : ∀ i : Fin rs.length, i ∉ L → x ∉ reportPortList (rs.get i)`), updating live ports via `removePort P x` (`ReplacementCostAndReversalBarrier.removePort`), which filters out **every** occurrence of `x` from `P`. Removing all occurrences is essential because leaves accept general `Report Nat` triples with repeated ports: on `NAE(0, 0, 1)` (`2` models, live list `[0, 0, 1]`), projecting `0` once gives `[1, 1]`, and removing only one occurrence (`[0, 1]`) would leave `0` live and allow a second projection `[2, 2]` (total `4 ≠ 2`), whereas `removePort [0, 0, 1] 0 = [1]` blocks it and maintains `d.elimVars.Nodup ∧ ∀ x ∈ d.elimVars, x ∉ P` (`ContractionDeriv.elimVars_nodup_and_disjoint`).
  - *Exact marginal theorem (`contractionDeriv_eval_eq_marginal`):* Every `d : ContractionDeriv rs L P` evaluates on every `ρ : Nat → Bool` to `marginalSum d.elimVars (absorbedWeight rs L) ρ`, the exact sum of the absorbed indicator product `absorbedWeight rs L` over all Boolean assignments to the duplicate-free eliminated-variable list `d.elimVars` agreeing with `ρ` on `P`; at `P = []` and `L = List.finRange rs.length`, `d` outputs the exact model count.
  - *Counterexamples / Excluded Scope (`double_projection_guard_and_overcount_witness`, `0` axioms `[]`):* *Countermodel:* On the single report `NAE(0, 1, 2)` (`6` satisfying assignments), projecting `2` once yields `(1, 2, 2, 1)` on `(00, 01, 10, 11)`, while projecting `2` a second time in unguarded `CountDeriv` yields `(2, 4, 4, 2)` and total `12 ≠ 6` (`NAE(0, 0, 1)` likewise shows single-occurrence `.erase` would overcount `4 ≠ 2`). *Obstructs:* Treating closure (`x` absent outside `L`) without liveness (`x ∈ P`) or single-occurrence port erasure without full `removePort` filtering as sufficient for exact read-once marginalization.
- **Boolean Shadow Theorem (`shadowDeriv`, `shadow_ports`, `shadow_peakArity`, `shadow_totalEntries`, `countDeriv_shadow_eval`, `countDeriv_zero_refutation_iff_support_refutation`, `signed_addition_breaks_shadow`):**
  - Because `sigmaNat : Nat → Bool` (`n ↦ decide (0 < n)`) is a semiring homomorphism `(ℕ, +, ·, 0, 1) → ({false, true}, ∨, ∧, false, true)` with trivial additive and multiplicative zero-kernels (`sigmaNat_add`, `sigmaNat_mul`, `sigmaNat_eq_false_iff`), mapping every `CountDeriv` node by `shadowDeriv` commutes identically with evaluation (`(shadowDeriv d).eval ρ = sigmaNat (d.eval ρ)`, `countDeriv_shadow_eval`) while preserving `ports`, `peakArity`, and `totalEntries` (`shadow_ports`, `shadow_peakArity`, `shadow_totalEntries`).
  - Consequently, **nonnegative multiplicity cannot shorten zero-count refutations** (`countDeriv_zero_refutation_iff_support_refutation`): a `CountDeriv` evaluates everywhere to `0` at `(P, w, S)` iff its identical-cost `SupportDeriv` shadow `shadowDeriv d` evaluates everywhere to `false` at `(P, w, S)`, connecting nonnegative `CountDeriv` refutation width/size directly to Boolean width/size transfer in the sense of **Ben-Sasson and Wigderson (1999)**. By contrast, signed addition `(+1) + (-1) = 0` (`signed_addition_breaks_shadow`, `0` axioms `[]`) breaks zero-kernel triviality, isolating cancellation (`ℤ`, `𝔽_2`, `ℤ[i]`) as the algebraic ingredient needed to bypass the Boolean shadow.
- **Read-once balanced-separator and general `Int` factor-rank lower bounds (`contraction_lower_bound_of_balanced_boundary`, `graphAssembly_balanced_boundary_from_cut`, `chain_countDeriv_bounded_arity`, `int_linear_dep_of_lt`, `identity_factor_rank_ge`, `parallel_eq_countDeriv_ports_ge`):** Strengthening `ContractionDeriv` with `hlive : x ∈ P` preserves the `1/3–2/3` balanced-subtree separator bound (`peakArity ≥ b`, `totalEntries ≥ 2^b`) and bounded-degree graph cut lifting (`ag23Ten_interior_connected`), contrasted with `chainAssembly (t + 1)` (`peakArity ≤ 9`, `totalEntries ≤ 9020 * (t + 1)`), while zero-choice `Int` Gaussian elimination forces `ports.length ≥ 2k`, `peakArity ≥ 2k`, and `totalEntries ≥ 2^{2k}` on **any** `CountDeriv` (with arbitrary report reuse) computing the full `k`-wire parallel-equality table.

#### WDE-36: Exact Live-Port Marginalization and Boolean Shadow Equivalence

**Statement** Every `d : ContractionDeriv rs L P` evaluates to `marginalSum d.elimVars (absorbedWeight rs L) ρ` (`contractionDeriv_eval_eq_marginal`), and every `d : CountDeriv rs` satisfies `(shadowDeriv d).eval ρ = sigmaNat (d.eval ρ)` with `(shadowDeriv d).peakArity = d.peakArity` and `(shadowDeriv d).totalEntries = d.totalEntries` (`countDeriv_shadow_eval`, `countDeriv_zero_refutation_iff_support_refutation`).

**Holds On (Terms)** `S0_lean_core_host` (`[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`).

**Discharges / Extends** Repairs the v0.4 `ContractionDeriv` double-projection gap (`hlive : x ∈ P` + full `removePort P x` filtering) and resolves how zero-count `CountDeriv` refutations relate to `SupportDeriv` refutations (`countDeriv_zero_refutation_iff_support_refutation`).

**Counterexamples / Excluded Scope** *Countermodel:* `signed_addition_breaks_shadow` (`sigmaInt (1 + (-1)) = false ≠ (sigmaInt 1 || sigmaInt (-1))`). *Obstructs:* Extending the Boolean shadow equivalence to signed (`ℤ`), modular (`𝔽_2`), or Gaussian-integer (`ℤ[i]`) derivation systems where opposite-sign paths cancel.

**Lean / Rust / Receipt Pointers** [`lean4/Computation/CountDerivLowerBounds.lean`](../../../../../fm/lean/Math/Computation/CountDerivLowerBounds.lean), [`review_bridges_check.py`](../code/review_bridges_check.py), [`computation_count_deriv_lower_bounds_verification.json`](../../../../../dag/derivations/29_computation/evidence/lean_receipts/computation_count_deriv_lower_bounds_verification.json).

---

## 12. Explicit Infinite Constant-Degree Zig-Zag Expander Family (`DER-44989`)

In `lean4/Computation/ExplicitExpanderFamily.lean` (`61` public theorems, `16` zero-axiom `[]`, `89` receipt-checked declarations, `[propext, Quot.sound]`), we mechanize an explicit infinite constant-degree spectral expander family 100% over exact `Int` arithmetic following **Reingold, Vadhan, and Wigderson (2002)** to lift both the single-port reversal barrier (`DER-44984`) and the read-once `ContractionDeriv` lower bound (`DER-44988`) to explicit infinite asymptotic families:

- **Exact integer spectral graph toolkit (`cauchy_schwarz`, `sq_finSum_le`, `weighted_sum_normSq_le`, `adjOp_symm`, `adjOp_contraction`, `cheeger_cutSize_ge`, `spectralBound_sq`, `spectralBound_cube`, `spectralBound_zigzag`):** Formalizes rotation-map graphs `RotGraph N D`, integer spectral expansion `SpectralBound G p q`, integer Cheeger edge expansion `2 * (q - p) * D * k * (N - k) ≤ q * N * cutSize`, graph squaring/cubing, and the Reingold–Vadhan–Wigderson (2002) zig-zag product spectral bound via orthogonal `fPar`/`fPerp` decomposition over `Int`.
- **Finite-field affine plane base expanders (`FinField.*`, `affineFieldGraph_spectralBound`, `baseH2_spectral`, `baseH1_spectral`, `baseB_spectral`, `baseH4_spectral`):** Constructs `𝔽_37` (`field37`, `baseH2`: `37²` vertices, degree `37`, `λ ≤ 1/6`) and `𝔽_37[√2] = 𝔽_1369` (`field1369`, `baseH1`: `37⁴` vertices, degree `37²`, `λ ≤ 1/36`), and combines them into `baseB = baseH1 ⓩ baseH2` (`|V| = 37⁶`, `deg = 37²`, `λ ≤ 6/25`) and `baseH4 = baseB ⓩ baseH2` (`|V| = 37⁸ = expanderD²`, `deg = 37²`, `λ ≤ 101/300`).
- **Fixed-degree infinite iteration and model-specific asymptotic barriers (`expanderG_spectralBound`, `expanderG_bounded_degree`, `expanderG_bisection_linear`, `expanderG_balanced16_linear`, `infinite_bounded_degree_expander_reversal_barrier`, `expander_contraction_lower_bound`):** Iterating `expanderG 0 = rotSq baseB`, `expanderG (t + 1) = rotZigZag (rotSq (expanderG t)) baseH4` preserves fixed uniform degree `expanderD = 37⁴ = 1,874,161` (`≤ 3,748,322` incident edge ends per vertex), vertex count `N_t = 37^{6 + 8t}`, and uniform `SpectralBound (expanderG t) 3 5` for every `t : Nat`:
  1. **Under single-port flips charging simultaneous report violations:** Every bisection crosses `≥ 370,000 * N_t` edges, forcing every `FlipWalk` reversing `graphAssembly (edgesOfRot (expanderG t))` between opposite poles to hit **`≥ 370,000 * N_t`** (`Ω(N_t)`) simultaneously violated reports (vs. `≤ 2` on chains).
  2. **Under live-port-indexed read-once `ContractionDeriv`:** Every `[N_t/16, 15 N_t/16]` cut crosses `≥ 87,850 * N_t` edges, forcing every complete read-once `ContractionDeriv` on `graphAssemblyNat (edgesOfRot (expanderG t))` to have **`peakArity ≥ N_t / 43`** and **`totalEntries ≥ 2 ^ (N_t / 43)`** (vs. `peakArity ≤ 9`, `totalEntries ≤ 9020 * (t + 1)` on chains).

---

## 13. Representation-Sensitive Shortcuts and Quantitative `r`-Erased-Mark Regimes (`DER-44990`)

To demonstrate explicitly that the exponential lower bounds of §§11–12 are **representation- and operation-specific** rather than intrinsic hardness of the underlying equality-assembly or parallel-equality instances, `lean4/Computation/ShortcutsAndQuantitativeErasure.lean` (`36` public theorems, `3` zero-axiom `[]`, `49` receipt-checked declarations, `[propext, Quot.sound]`) places polynomial-time shortcuts right beside those lower bounds and quantifies partial witness erasure across `r` erased marks:

1. **Connected-component shortcut on `graphAssembly G` (`graphAssembly_models_count_eq_two_pow_components`, `expanderG_shortcut_beside_contraction`, `triangleParityConflict_unsat`):**
   - Because each `ag23TenPatch` block forces vertex agreement `ρ(u) = ρ(v)` with a unique interior lift (`×1`), satisfying colourings of `graphAssembly edges` biject onto assignments constant on every connected component of `G`:
     $$\#\mathrm{Models}\bigl(\mathrm{graphAssembly}(G)\bigr) = 2^{c(G)},$$
     where `numComponents n edges` (`c(G)`) is computed constructively by finite reachability closure (`compRep`).
   - On the infinite constant-degree expander family `expanderG t` (`DER-44989`), positive bisection/cut expansion implies connectedness (`numComponents_eq_one_of_positive_cuts`, `connected_graphAssembly_two_models`: `c(expanderG t) = 1`), so component collapse determines **`#Models = 2`** directly (`expanderG_shortcut_beside_contraction`) on the **exact same** hypergraph family where every read-once `ContractionDeriv` requires `≥ 2^{N_t / 43}` table entries. Replacing one block on `K_3` by negated port `(0, 4)` collapses `AllMixed` to `0` models (`triangleParityConflict_unsat`, `0` axioms `[]`—the frustration/odd-cycle regime).
2. **Compact `k`-wire parallel equality vs. flat table rank (`parallel_eq_compact_and_bit_flip_sensitive`):** Direct coordinate evaluation `evalParallelEq` decides `k`-wire parallel equality in **`k` coordinate comparisons**, while flipping any single one of the `2k` input bits flips a satisfied state to `false` (`2k` flip sensitivity), contrasting compact circuit representation with `CountDeriv`'s explicit truth-table factor-rank lower bound `2^{2k}` (`DER-44988`).
3. **Quantitative `r`-erased-mark indexed-array solver (`SizedArr`, `bipartiteAdjCheckArr_spec`, `solvePartialErasureArr_spec`, `quantitative_erasure_regimes_arr`, contrasted with `functional_closure_lookup_depth_counterexample`):**
   - *Store-cost separation:* In the pure functional reference model (`bipartiteAdjCheck`, `solvePartialErasure`), adjacency lists and colors are represented as nested closures `fun x => if x = v then ... else col x`; although the abstract visit counter `.2` satisfies `≤ 2^r (2n + 6m + 2)` (`solvePartialErasure_spec`), evaluating a nested-closure chain performs `O(depth)` equality comparisons per lookup (`n(n - 1)/2` color comparisons on `n` edgeless vertices; `28` vs `17` visits at `n = 8, m = 0` and `34` vs `22` at `n = 8, m = 1`, `functional_closure_lookup_depth_counterexample`, `0` axioms `[]`).
   - *Linearly-threaded `SizedArr` implementation:* `bipartiteAdjCheckArr` and `solvePartialErasureArr` refine the reference model onto contiguous length-`n` `Array` stores (`SizedArr n α`, `SizedArr.replicate_toFn`, `SizedArr.set_toFn`) and DFS `O(1)` `List.cons` branching (`dfsPartialErasureArr`, without materializing `allBoolLists` or copying `supEdges`), charging **every** `Array.replicate` cell initialization (`n` each for adjacency and color stores), `List.finRange n` allocation (`n + 1`), indexed `Array` read (`1`), linearly-threaded `Array.set` write (`1`), frontier stack push/pop (`1`), edge check (`4` per edge), and DFS `cons` step in `(solvePartialErasureArr sys).2 ≤ 2^r (13n + 21m + 7)` (`solvePartialErasureArr_spec`):

| Erased marks $r$ (out of $m$ triples on $n$ ports) | Induced problem | Verified `solvePartialErasureArr` store-op bound (unit-cost indexed-array model) |
|---|---|---|
| $r = 0$ (all witness bits retained) | Pure 2-colouring / $\mathbb{Z}/2$ gauge balance (`DER-192`, `DER-155`) | $\le 13n + 21m + 7 = O(n + m)$ (`r = 0` specialization) |
| $r \le c$ (constant erased marks) | Constant-branch bipartite check | $\le 2^c (13n + 21m + 7) = O(n + m)$ (`quantitative_erasure_regimes_arr`) |
| $2^r \le (n + m + 1)^k$ (logarithmic erasure) | Polynomial-branch bipartite check | $\le (n + m + 1)^k (13n + 21m + 7) = O\bigl((n + m)^{k+1}\bigr)$ (`quantitative_erasure_regimes_arr`) |
| $r = m$ (complete witness erasure) | Full Monotone NAE-3-SAT (`DER-44977`, `DER-44991`) | $\le 2^m (13n + 21m + 7)$ |

   - *Cost-model scope:* Under unit-cost indexed-array access (Word-RAM / linearly owned `Array`), `solvePartialErasureArr` executes in $O(2^r(n + m))$ operations; on a single-tape Turing machine (`StandardTapeClasses`) without random-access addressing, indexed lookups incur polynomial tape-scan overhead per pass (preserving polynomial time in the logarithmic regime $r = O(\log(n + m))$, while exact single-tape head-step constants remain distinct from the indexed-array operation count).

#### WDE-38: Representation Shortcut on Expanders and Quantitative Partial Erasure

**Statement** For every finite graph `(n, edges)`, `(allGraphAssemblyModels edges).length = 2 ^ numComponents n edges` (`graphAssembly_models_count_eq_two_pow_components`), specializing to `2` on `expanderG t` beside `totalEntries ≥ 2 ^ (N_t / 43)` for read-once `ContractionDeriv` (`expanderG_shortcut_beside_contraction`); and `solvePartialErasureArr sys` decides `PartiallyMarkedSat sys` in `≤ 2 ^ sys.erased.length * (13 * n + 21 * sys.totalReports + 7)` indexed-array store and list operations (`solvePartialErasureArr_spec`, `quantitative_erasure_regimes_arr`).

**Holds On (Terms)** `S0_lean_core_host` (`[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`).

**Discharges / Extends** Establishes representation sensitivity of the `DER-44988`–`DER-44989` lower bounds, repairs nested-closure lookup accounting via linearly-threaded `SizedArr` stores, and bridges `r = 0` (`DER-44977`) to `r = m` across `r`.

**Counterexamples / Excluded Scope** *Countermodel:* `expanderG_shortcut_beside_contraction` (`2` models via component collapse vs `≥ 2^{N_t/43}` entries in `ContractionDeriv`), `triangleParityConflict_unsat` (`0` models when one negated `(0, 4)` block closes an odd parity loop), and `functional_closure_lookup_depth_counterexample` (`28` nested-closure comparisons vs `17` visits on `8` edgeless vertices; `34` vs `22` on `[(6, 7)]`). *Obstructs:* Inferring Turing-machine intractability from explicit truth-table contraction (`ContractionDeriv` / `CountDeriv`) or single-port `FlipWalk` defect alone, or interpreting an abstract functional visit counter as operational lookup cost without an indexed store (`SizedArr`).

**Lean / Rust / Receipt Pointers** [`lean4/Computation/ShortcutsAndQuantitativeErasure.lean`](../../../../../fm/lean/Math/Computation/ShortcutsAndQuantitativeErasure.lean), [`review_bridges_check.py`](../code/review_bridges_check.py), [`computation_shortcuts_and_quantitative_erasure_verification.json`](../../../../../dag/derivations/29_computation/evidence/lean_receipts/computation_shortcuts_and_quantitative_erasure_verification.json).

---

## 14. Sparse Symmetry-Normalized `#P` Compiler, Size/Exponent Arithmetic, and Binary Runtime Accounting (`DER-44991`)

Section 4 (`x_or_y_three_models_unpinned_impossible`) ruled out raw `×1` `#P` parsimony into unpinned monotone NAE, and Section 9 (`finLinWire_unused_flag_doubles_witness`) isolated the `2^U` unused-flag factor and quadratic rectangular occurrence grid of `DER-44986`. In `lean4/Computation/SparseCountingCompiler.lean` (`41` public theorems, `63` receipt-checked declarations, `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`), we construct a **sparse (`U = 0` unused padding flags), linear-size, symmetry-normalized `#P`-parsimonious compiler** and make binary input/verifier/clock bit-length accounting explicit:

- **Zero-unused-flag prefix-OR wire carrier (`SparseWire V f`, `allSparseWires_nodup`, `mem_allSparseWires`, `allSparseWires_length`):** Allocates base variables `.input v`, **one deterministic prefix-OR flag `.flag cIdx s` per literal position `s : Fin (f.get cIdx).length` in every clause `cIdx`** (`U = 0` unused rectangular padding flags), and three reference wires `.ref 0, .ref 1, .ref 2`, with exact wire count `|W| = |V| + Σ_c |c| + 3` (`allSparseWires_length`; e.g., `2 + 2 + 3 = 7` wires on $x \lor y$).
- **Deterministic prefix-OR signed-NAE bijection (`sparseRefEqClauses_iff`, `sparseFlagTarget`, `sparseClauseDetClauses_distinct`, `sparseClauseDetClauses_length`, `sparseClauseDetClauses_iff`, `cnfToSparseDetSigned_distinct`, `cnfToSparseDetSigned_length`, `cnfToSparseDetSigned_iff`):** Four signed NAE-3 clauses lock `.ref 0 = .ref 1 = .ref 2` (`sparseRefEqClauses`), while `sparseClauseDetClauses` chains `detGateClauses` (`relOr3` from `DER-44982`) across all `|c|` literal positions of clause `c` to force `.flag cIdx s = xor p₀ ((c.take (s + 1)).any (val a))` (`sparseFlagTarget`) and adds a final clause requiring the top prefix-OR flag to differ from `.ref 0` (emitting `1` unsatisfiable clause `(.ref 0, .ref 1, .ref 2)` when `|c| = 0` and `3|c| + 1` clauses when `|c| ≥ 1`, for `≤ 4 + |f| + 3 * Σ_c |c|` total distinct-wire clauses in `cnfToSparseDetSigned f`). Every satisfying base assignment `a` and pole `p₀` therefore determine a **unique** `SparseWire` assignment `encodeSparseWire a p₀`, and `0` extensions when `a` falsifies `f`.
- **Linear-size occurrence-indexed monotone compiler (`compileLinearSparse`, `compileLinearSparse_length`, `compileLinearSparse_strictlyLinear`, `cnfToSparseLinearMonotone`):** Instead of allocating a rectangular `|W| × |cs|` chain grid (`Θ((|V| + Σ|c|)²)`), `compileLinearSparse` builds an `ag23TenFin` chain for wire `w` of length equal only to **`(occIndices cs w).length`**, emitting **`31 * cs.length ≤ 31 * (4 + |f| + 3 * Σ_c |c|)`** strictly 3-uniform, strictly linear monotone reports—**linear** `O(|V| + |f| + Σ|c|)` in formula size.
- **Exact symmetry-normalized `#P` parsimony (`sparse_counting_compiler_main`, `or2Formula_sparse_counts`, `local_machine_sparse_counting`):**
  $$\mathrm{pinnedSparseModelCount}(\mathrm{baseVars}, f) = \mathrm{cnfModelCount}(\mathrm{baseVars}, f) \qquad\text{and}\qquad \mathrm{unpinnedSparseModelCount}(\mathrm{baseVars}, f) = 2 \cdot \mathrm{cnfModelCount}(\mathrm{baseVars}, f).$$
  On $x \lor y$, `or2Formula_sparse_counts` verifies `#F = 3`, `pinned = 3`, and `unpinned = 6` (and `review_bridges_check.py` independently compiles $x \lor y$ into its concrete `271`-port, `341`-report hypergraph and enumerates all satisfying `271`-port colourings by raw NAE-3 backtracking, confirming `3` pinned and `6` unpinned models). Chained with `BoundedTableauVar w t`, `local_machine_sparse_counting` establishes exact `×1` pinned (`×2` unpinned) witness-count preservation for every clocked nondeterministic `LocalTableau.Machine`.
- **Elementary size/exponent scaling arithmetic (`eth_linear_vs_quadratic_exponent_transfer`) and explicit binary runtime accounting (`encodeReportBin_length_le`, `encodeHypergraphBin_length_le`, `encodeReportBin_unit_example`, `verifyColoringLinear_spec`, `clock_value_vs_bitlength`):** `eth_linear_vs_quadratic_exponent_transfer` establishes the elementary natural-number arithmetic inequalities `M ≤ C * n → 2 ^ (M / C) ≤ 2 ^ n` alongside `(n * n) / n ≤ n` (illustrating arithmetically why a linear report bound preserves exponential density `M / C` whereas a quadratic blowup `M = n²` reduces `n` to `√M`; the lemma does not quantify algorithms, reductions, or the Exponential Time Hypothesis). Under self-delimiting bit-doubled binary port coding (`encodeNatBin` doubles each bit of `encodePosBin (n + 1)` and appends `[true, false]`), `encodeReportBin_length_le` establishes `(encodeReportBin r).length ≤ 6 * d + 6` whenever `r.anchor + 1 < 2 ^ d`, `r.left + 1 < 2 ^ d`, and `r.right + 1 < 2 ^ d`, lifting to `(encodeHypergraphBin rs).length ≤ m * (6 * d + 6)` across `m` reports (`encodeHypergraphBin_length_le`; for port indices `< N`, choosing $d = \lceil \log_2(N + 1) \rceil$ gives $m \cdot (6 \lceil \log_2(N + 1) \rceil + 6) = O(m \log N)$ bits, verified at `4 + 6 + 6 = 16 ≤ 18` bits on `⟨0, 1, 2⟩` for $N = 3, d = 2$ in `encodeReportBin_unit_example`). Meanwhile, `verifyColoringLinear` checks `AllMixed` in exact `|rs|` report steps (`3` `Array.getD` reads per report, `verifyColoringLinear_spec`), and `clock_value_vs_bitlength` separates unary step budget $t = 2^b$ (`b + 1` binary bits) from input word length $|x|$.

#### WDE-40: Sparse Symmetry-Normalized `#P` Compilation (`sparse_counting_compiler_main`)

**Statement** For every duplicate-free exhaustive variable list `baseVars` and CNF `f`, `cnfToSparseLinearMonotone baseVars f` is strictly 3-uniform and strictly linear of report count `31 * (cnfToSparseDetSigned f).length ≤ 31 * (4 + f.length + 3 * (f.map List.length).sum)` over `|W| = |V| + Σ_c |c| + 3` `SparseWire` wires (`allSparseWires_length`), with `pinnedSparseModelCount baseVars f = cnfModelCount baseVars f` and `unpinnedSparseModelCount baseVars f = 2 * cnfModelCount baseVars f`.

**Holds On (Terms)** `S0_lean_core_host` (`[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`).

**Discharges / Extends** Resolves the counting-upgrade question of `v0.4` on the exact symmetry-normalized target (`pinned = #F`, `unpinned = 2 · #F`) while reducing report complexity from quadratic rectangular padding (`DER-44986`) to linear `O(|V| + |f| + Σ|c|)`.

**Counterexamples / Excluded Scope** *Countermodel:* `or2Formula` / `x_or_y_three_models_unpinned_impossible` (`#F = 3`, ruled out as an unpinned monotone NAE count) and `finLinWire_unused_flag_doubles_witness` (`U = 1` unused rectangular flag doubling `2` models to `4`). *Obstructs:* Claiming raw unpinned `×1` `#P` parsimony on odd-count formulas, claiming parsimony on `FinLinWire` without eliminating unused rectangular flags (`U = 0`), or reading `eth_linear_vs_quadratic_exponent_transfer` as a formalized complexity-theoretic ETH reduction theorem.

**Lean / Rust / Receipt Pointers** [`lean4/Computation/SparseCountingCompiler.lean`](../../../../../fm/lean/Math/Computation/SparseCountingCompiler.lean), [`review_bridges_check.py`](../code/review_bridges_check.py), [`computation_sparse_counting_compiler_verification.json`](../../../../../dag/derivations/29_computation/evidence/lean_receipts/computation_sparse_counting_compiler_verification.json).

---

## 15. Unified Finite Boundary Projection Across Computation Stages (`DER-44992`)

Stepping back across both this package and the companion `from_u0_to_computation` monograph, Boolean witness existence, counting multiplicity, matchgate sign sums, multiway causal-quotient foliations, reversible Landauer sink bounds, and quantum amplitude interference share a common algebraic form—**finite boundary pushforward** along a projection $q : E \to B$ over a **commutative additive monoid** $(S, +, 0)$ (`CommAddMonoid`):
$$(q_* w)(b) := \sum_{e \in \mathrm{carrier},\; q(e) = b} w(e),$$
paired with separate order-preserving witness-list filtering `pathListPushforward carrier q b` when individual witnesses are retained prior to aggregation.

In `lean4/Computation/BoundaryProjectionBridge.lean` (`13` public theorems, `2` zero-axiom `[]`, `17` receipt-checked declarations, mirrored in `FromU0ToComputation.BoundaryProjectionBridge`), we formalize `pushforward M carrier q w` across the four `CommAddMonoid` targets (`boolOrMonoid`, `natAddMonoid`, `intAddMonoid`, `giAddMonoid`) alongside `pathListPushforward`:

1. **Functoriality and homomorphism commutation on `CommAddMonoid` vs. ordered lists (`pushforward_comp`, `pushforward_hom`, `mem_pathListPushforward_iff`, `pathListPushforward_length_eq_nat`, `ordered_list_pushforward_noncomm_counterexample`):** For every `CommAddMonoid M`, `pushforward` composes along $E \xrightarrow{q} B \xrightarrow{f} C$ (`pushforward M carrier (f ∘ q) w c = pushforward M bs f (pushforward M carrier q w) c` whenever `carrier` maps into duplicate-free `bs`, `pushforward_comp`) and commutes with every additive monoid homomorphism $\phi : M_1 \to M_2$ (`pushforward_hom`). By contrast, `pathListPushforward` is an order-preserving filter whose `.length` recovers `natAddMonoid` unit pushforward (`pathListPushforward_length_eq_nat`), while list concatenation `++` is non-commutative and violates grouped composition: on `carrier = [0, 1, 2]` with `q(0) = false, q(1) = true, q(2) = false`, `bs = [false, true]`, and `f _ = ()`, direct filtering along `f ∘ q` retains `[0, 1, 2]` whereas grouping by `q` over `bs` and concatenating yields `[0, 2, 1] ≠ [0, 1, 2]` (`ordered_list_pushforward_noncomm_counterexample`, `0` axioms `[]`, both of cardinality `3`).
2. **Support vs. multiplicity vs. cancellation (`support_pushforward_commutes`, `signed_and_phased_cancellation_break_support`):** Mapping `Nat` multiplicity (`natAddMonoid`) by `sigmaNat` (`0 < n`) yields `Bool` support (`boolOrMonoid`, `support_pushforward_commutes`: a fibre containing a positive-weight witness cannot sum to zero; for unit-weight counting, this reduces to nonempty fibres). Over `Int` (`intAddMonoid`) and Gaussian integers `GI = ℤ[i]` (`giAddMonoid`), nonzero fibre weights `(+1) + (-1) = 0`, `(1, 0) + (-1, 0) = (0, 0)`, and `(0, 1) + (0, -1) = (0, 0)` sum to `0` (`signed_and_phased_cancellation_break_support`), showing where destructive interference departs from `Bool`/`Nat` erasure.
3. **Schedule count vs. causal-quotient class count (`schedule_vs_quotient_class_multiplicity`, `diamond_schedule_vs_class_counts`, `0` axioms `[]`):** Factoring $E \xrightarrow{\pi} Q \xrightarrow{\bar{q}} B$ through `ZeroEquivalence.classOf K` (such as sequential rewrite schedules $E$ modulo Mazurkiewicz/causal equivalence $\pi$ onto causal classes $Q$ before reading endpoint $B$, cf. **Wolfram 2026** on multiway observer-projection comparisons of $\mathsf{P}$ vs. $\mathsf{NP}$) shows that raw schedule multiplicity `((\bar{q} ∘ \pi)_* 1)(b)` weights each causal class $c \in Q$ by its foliation fibre size `(\pi_* 1)(c)`, strictly exceeding unweighted class count `(\bar{q}_* 1)(b)` on any diamond with $\ge 2$ interleavings (`2 ≠ 1` on `swap2Sys` `12012 -> 21021`).
4. **Fibre descent vs. fibre aggregation (`DescendsAlong`, `fibre_descent_vs_fibre_aggregation`):** Every map `w : E → S` over a `CommAddMonoid` has a well-defined pushforward sum `q_* w : B → S` even when `w` fails fibre-constant descent (`DescendsAlong q w : ∃ wBar, ∀ e, wBar (q e) = w e`)—separating authorization/descent obstructions (`DER-189`–`190`, `DER-44983` §7.2) from marginal counting and amplitude summation.

| Stage / Module | Total Space $E$ | Boundary $B$ & Projection $q : E \to B$ | Operation / `CommAddMonoid` Target | Recorded Boundary Quantity |
|---|---|---|---|---|
| 1. Witness erasure (`DER-44977`, `DER-44985`) | Marked pairs / colourings $(x, y)$ | Exposed first end $x$ (`fst`) | Separate filter `pathListPushforward` vs. `boolOrMonoid` (`∨`) | Ordered retained witnesses vs. `NP` existence `∃ y, R(x, y)` |
| 2. Tableau & sparse `#P` (`DER-16200`, `DER-44991`) | Accepting runs / pinned `SparseWire` lifts | Input word $x$ | `boolOrMonoid` (`∨`) vs. `natAddMonoid` (`+`) | Decision (`LocalTableau`) vs. `#P` witness count `#F` (`2 · #F` unpinned) |
| 3. Local replacement (`DER-44984`, `DER-44988`) | Interior assignments on eliminated ports | Live boundary ports `P` | `boolOrMonoid` (`SupportDeriv`) vs. `natAddMonoid` (`ContractionDeriv`) | Support (`true`) vs. exact marginal (`(1,2,2,1)`, Boolean shadow `sigmaNat`) |
| 4. Finite paths (`OmegaPaths`) | Typed trajectories `FinitePath R u v` | Endpoint pairs `(u, v)` | Separate `Type` / `pathListPushforward` vs. `Prop` / `boolOrMonoid` | `historyCategory` vs. propositional truncation `Nonempty` |
| 5. Multiway causal invariance (`MultiwayCausalInvariance`, Wolfram 2026) | Sequential foliations `MPath M s t` | Causal classes $Q = \mathrm{MPath}/{\sim}$ vs. endpoints $B$ | `natAddMonoid` schedule count vs. `natAddMonoid` class count | `2` schedules vs. `1` causal DAG on `12012` (`6` vs. `1` on `12012012`) |
| 6. Reversible / Landauer erasure (`CombinatorAndReversibleBasis`) | Full state `Fin (2^n)` | Retained $(n-k)$-bit output (`dropBits`) | `natAddMonoid` (`+` of unit weights) | Uniform Landauer fibre size $(q_* 1)(b) = 2^k \le s$ |
| 7. Matchgates & sign cancellation (`DER-12901`, `DER-44980`, `DER-44983`) | Internal matchgate / pole-flip states | External boundary pins | `intAddMonoid` (`+`) | Pole-flip signed sum `0` and fermionic `4 -> 1` crossing cancellation |
| 8. Quantum circuits (`BookedPhase`, `QuantumCircuitBridge`, `CyclotomicQFT`) | Computational paths / basis histories | Output basis state $\|b\rangle$ | `giAddMonoid` (`GI = ℤ[i]`) / `ℤ[ζ_8]` (`+`) | Constructive peak vs. destructive zero (`Deutsch–Jozsa`, `Grover`, `QFT`) |

#### WDE-42: Functorial Finite Boundary Pushforward on `CommAddMonoid` (`BoundaryProjectionBridge`)

**Statement** For every `CommAddMonoid M`, `pushforward M carrier q w` satisfies `pushforward_comp`, `pushforward_hom`, `support_pushforward_commutes` (`Bool` shadow of `Nat`), `signed_and_phased_cancellation_break_support` (`Int` and `GI = ℤ[i]`), `schedule_vs_quotient_class_multiplicity` (`diamond_schedule_vs_class_counts`), and `fibre_descent_vs_fibre_aggregation`, while order-preserving `pathListPushforward` satisfies `pathListPushforward_length_eq_nat` and `ordered_list_pushforward_noncomm_counterexample`.

**Holds On (Terms)** `S0_lean_core_host` (`[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`).

**Discharges / Extends** Unifies the commutative-monoid projection semantics shared by `DER-44977`–`DER-44991` and `FromU0ToComputation` (`MultiwayCausalInvariance`, `CombinatorAndReversibleBasis`, `QuantumCircuitBridge`, `CyclotomicQFT`).

**Counterexamples / Excluded Scope** *Countermodel:* `ordered_list_pushforward_noncomm_counterexample` (`[0, 1, 2] ≠ [0, 2, 1]` under grouped ordered concatenation), `diamond_schedule_vs_class_counts` (`2 ≠ 1` between schedule count and causal-class count), and `fibre_descent_vs_fibre_aggregation` (`w = [1, 2]` on a single 2-point fibre has pushforward `3` while `¬ DescendsAlong q w`). *Obstructs:* Extending `CommAddMonoid` grouped-composition laws to ordered `List` concatenation without permutation/multiset quotienting, identifying multiway schedule counts with causal-class counts, or confusing fibrewise descent (`w = wBar ∘ q`) with fibrewise summation (`q_* w`).

**Lean / Rust / Receipt Pointers** [`lean4/Computation/BoundaryProjectionBridge.lean`](../../../../../fm/lean/Math/Computation/BoundaryProjectionBridge.lean), [`FromU0ToComputation/BoundaryProjectionBridge.lean`](../lean4/FromU0ToComputation/BoundaryProjectionBridge.lean), [`multiway_causal_check.py`](../code/multiway_causal_check.py), [`computation_boundary_projection_bridge_verification.json`](../../../../../dag/derivations/29_computation/evidence/lean_receipts/computation_boundary_projection_bridge_verification.json).

---

## 16. Reconciliation of `dag/derivations/29_computation/` and `authorization_an_incompleteness_theory`

An LF-SHA-256 audit of all 42 files in `C:\.ana\authorization_an_incompleteness_theory` against the pinned Omega Codex revision (`evidence/auth_incompleteness_audit.json`) found:

- **All 11 `.lean` files (79 theorems) are already present in Omega Codex:** 10/11 are LF-SHA-256 identical verbatim under `experiments/authorization_incompleteness/` and `dag/derivations/integration/recovered_sources/2026-11-06-authorization-incompleteness/`; the 11th (`formal/primitive_difference_p0_bridge.lean`) differs only by the namespace rename `GrokPdNight20260814` $\to$ `ProjectionFiber`. All 79 theorems are already core-reconstructed in `DER-188` (`DiagonalHalting.lean`), `DER-189` (`AuthorizationBoundary.lean`), and `DER-190` (`AuthorizationMachines.lean`). No theorem was missing or needed re-import.
- **25/42 files** are LF-SHA-256 identical; **13/42** differ only by recovery banners, namespace rename, or directory prefix rename (`projection_obstruction/` $\to$ `002_projection_obstruction/`); **4/42** are non-theorem support logs containing no claims beyond the archived v0.14 ledger.
- **Concrete Rust defect repaired & explicit Lean 4.35.0 formal replay recorded (`code/rust/src/auth_incompleteness/`):** Updating the four Rust files to `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/` and restoring the exact LF `evidence/reconstructed/lean-toolchain` (`leanprover/lean4:v4.32.2\n`, SHA-256 `2bdc48adfa58d0017e538a0ad117c5d73d35deec879978f909406a80c8037273`) restored **32/32 offline tests passing** (`carrier_candidates`: 8/8; `replay_packet`: 24/24). Because `replay_packet.rs:382` returns early if `elan` is absent, we additionally executed `auth_incompleteness_replay --formal-replay` directly with `elan 4.1.2 (58e8d545e 2025-05-26)` and `leanprover/lean4:v4.35.0` and archived the CLI report with `elan_version` and `formal_replay_toolchain` added as run metadata at `evidence/auth_incompleteness_formal_replay.json` (`"verification_status": "verified"`, `"formal_replay": "pass"`, `"terminal": "open"`). Under `validate_derivation_dag` (`validate.rs:860`), `OWE-4264` stays open in the DAG with its Rust repair and explicit formal-replay receipt documented in `dag/derivations/29_computation/owe_4264_auth_incompleteness_replay_audit.md`.

---

## 17. Claim Hygiene Summary, Next Tests Needed, and References

1. **What this work supports:**
   - Core-only Lean 4.33.0 verification (**470 public theorems** [`78` with zero axioms `[]`]; **744 total receipt-checked theorems** including private helpers [`151` zero-axiom `[]`]; `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`) across 16 modules (`DER-44977`–`DER-44992`): the 1-bit witness-erasure threshold (`DER-44977`), pole-flip-invariant boundary relation classification (`DER-44978`), Fano-free linear `AG(2,3)` obstructions + `×1` double-punctured `AG(2,3)` patch + Boolean-support hyperforest 3-boundary transparency (`DER-44979`), global pole-flip doubling, odd-count parity obstruction (`x ∨ y`), and sealed-interior vs breached-interior modular counts (`DER-44980`), abstract `PolyTimeClasses` cost-model independence (`DER-44981`), arbitrary-arity strictly linear `×1` realization on explicit finite carriers `Fin (k + m)` (`LinearParsimoniousFin`, `DER-44982`), Fano dual-interface retraction + planar `k`-fan chord geometry (`2^k -> 2`) + both disjoint-crossing normalizations (`1,562,500` vs `2,500`) + easy-chain affine-cover lower bound (`DER-44983`), `SupportDeriv` vs. `CountDeriv` separation + single-port reversal barriers (`DER-44984`), `0`-axiom second-end erasure equivalence + grammar/charge separation + three-target symmetry with both actions named (`DER-44985`), rectangular linear `LocalTableau` compilation (`DER-44986`), full two-sided Baker–Gill–Solovay relativization (`bgsOracle` + `bgsCollapseOracle`, `DER-44987`), live-port-indexed `ContractionDeriv` exact marginals (`removePort` filtering) + the Boolean Shadow Theorem (`shadowDeriv`) + treewidth and `Int` factor-rank lower bounds (`DER-44988`), infinite constant-degree Reingold–Vadhan–Wigderson zig-zag expanders `expanderG t` (`DER-44989`), `#Models(graphAssembly G) = 2^{c(G)}` expander shortcut + `SizedArr` indexed-array `≤ 2^r (13n + 21m + 7)` partial-erasure solver (`solvePartialErasureArr_spec`, `DER-44990`), sparse (`U = 0` unused padding flags, `|W| = |V| + Σ|c| + 3`) linear-size `O(|V| + |f| + Σ|c|)` symmetry-normalized `#P` compilation (`pinned = #F`, `unpinned = 2 · #F`), elementary size/exponent scaling arithmetic, and `≤ m * (6d + 6)` binary encoding (`DER-44991`), and functorial `CommAddMonoid` finite boundary pushforward `(q_* w)(b)` across `Bool`, `Nat`, `Int`, and `GI = ℤ[i]` alongside separate ordered-list filtering `pathListPushforward` (`DER-44992`).
   - Standalone zero-float Python verification (`erasure_census.py`, end-to-end sparse compilation and raw NAE-3 enumeration in `review_bridges_check.py`, `check_526.py`, `check_gambit.py`), verified 42-file LF-SHA-256 provenance audit of `C:\.ana\authorization_an_incompleteness_theory`, `32/32` offline `tfqm_auth_incompleteness` tests, and explicit Lean 4.35.0 `auth_incompleteness_replay --formal-replay` `PASS` receipt.
2. **What this work does not support:**
   - It does **not** resolve `OWE-51` ($\mathsf{P}$ vs. $\mathsf{NP}$ for deterministic Turing machines), does **not** establish a super-polynomial lower bound on general polynomial-time algorithms or on signed/modular/quantum cancellation proof systems (where `signed_addition_breaks_shadow` shows the Boolean shadow does not apply) or on non-read-once scalar `SupportDeriv` / `CountDeriv` refutations of UNSAT expanders, does **not** mechanize complexity-theoretic ETH reductions (`eth_linear_vs_quadratic_exponent_transfer` is elementary arithmetic), single-tape Turing-machine random-access simulation of `SizedArr`, Erdős–Hajnal high-girth 3-chromatic hypergraphs, or general planar FKT Pfaffian determinant evaluation in Lean, and does **not** assert minimum patch size or optimal expander degree.
3. **Narrowest defensible claim:**
   - For a declared calculus, `PEqualsNP` is equivalent (`0` axioms `[]`) to polynomial-cost preservation under bounded second-end erasure (`DER-44985`), and on `StandardTapeClasses` unbounded-loop oracle Turing machines admit both a computable separating oracle `B` and a computable collapsing oracle `A` (`DER-44987`); erasing `r` witness bits out of `m` difference reports interpolates in `≤ 2^r(13n + 21m + 7)` indexed-array store operations (`solvePartialErasureArr_spec`) from linear-work bipartite parity (`r = 0`, `DER-44977`) to full Monotone NAE-3-SAT (`r = m`, `DER-44990`), into which arbitrary CNF and clocked `LocalTableau.Machine` instances compile sparsely (`|W| = |V| + Σ|c| + 3`, `U = 0`) in linear size `O(|V| + |f| + Σ|c|)` with exact symmetry-normalized witness counts `pinned = #F` and `unpinned = 2 · #F` (`DER-44991`); live-port-indexed read-once `ContractionDeriv` computes exact marginals and requires `≥ 2^{N_t/43}` entries on `expanderG t` (`DER-44988`–`44989`) even though connected-component collapse computes `#Models = 2` on the same instances (`DER-44990`), while every zero-count `CountDeriv` refutation projects via `shadowDeriv` onto an identical-cost `SupportDeriv` refutation (`DER-44988`); and commutative-monoid boundary pushforward `(q_* w)(b) = Σ_{q(e)=b} w(e)` unifies Boolean support, multiplicity, signed cancellation, and $\mathbb{Z}[i]$ phase interference (distinct from order-sensitive `pathListPushforward`, `ordered_list_pushforward_noncomm_counterexample`) while separating schedule counts from causal-class counts and fibre descent from fibre aggregation (`DER-44992`).
4. **Next tests needed:**
   - Test whether **non-read-once** scalar (`ports = []`) `SupportDeriv` (and hence, by `countDeriv_zero_refutation_iff_support_refutation`, nonnegative scalar `CountDeriv`) refutations on UNSAT high-treewidth / expander assemblies admit a Ben-Sasson–Wigderson-style width-to-size super-polynomial lower bound in core Lean, and contrast them against signed (`ℤ`) or `𝔽_2`-linear cancellation refutations.
   - Explore explicit low-degree Ramanujan / Cayley expanders (degree `≤ 6`) and full planar FKT Pfaffian contraction inside core Lean to tighten concrete degree constants and extend matchgate evaluation from 4-terminal fans to arbitrary planar graphs.

### References

- **Baker, T., Gill, J., & Solovay, R. (1975).** Relativizations of the $\mathcal{P} =? \mathcal{NP}$ question. *SIAM Journal on Computing*, 4(4), 431–442.
- **Ben-Sasson, E., & Wigderson, A. (1999 / 2001).** Short proofs are narrow—resolution made simple. *Electronic Colloquium on Computational Complexity (ECCC)*, TR99-022; *Journal of the ACM*, 48(2), 149–169.
- **Erdős, P., & Hajnal, A. (1966).** On chromatic number of graphs and set-systems. *Acta Mathematica Academiae Scientiarum Hungaricae*, 17(1–2), 61–99.
- **Reingold, O., Vadhan, S., & Wigderson, A. (2002).** Entropy waves, the zig-zag graph product, and new constant-degree expanders. *Annals of Mathematics*, 155(1), 157–187.
- **Wolfram, S. (2026).** Ruliological and multiway observer-projection framing of $\mathsf{P}$ versus $\mathsf{NP}$ (compared in §15 against typed finite boundary pushforwards `q_* w` and schedule-vs-causal-class multiplicities).

