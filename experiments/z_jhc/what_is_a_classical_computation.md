# What Is a Classical Computation? (in Omega Codex)

**Status:** Mechanized kernel checked (`Lean 4.33.0`, `import Init` only, `0 sorryAx`, `0 Classical.choice`) + Host-executed Coloured Operad & Thymus PFP campaign (`Waves 1–4`, `vs_6b06e5c94f448191bf41f8880f83ebbf`)  
**AuthorityEffect:** `None` (empirical & formal research artifact; does not unilaterally promote parent repository tracks or rewrite historical ledgers)

---

## Executive Answer

In Omega Codex (`U0 -> Layer 9`), **a classical computation is not an already-named bit tape running on a physical machine**. It is a **4-slot `Terms`-parameterized execution over finite witnessed distinctions** whose defining classical restriction lives at the additive pushforward boundary:

$$\text{Classical Computation} \;\equiv\; \Big(\underbrace{T_1\text{: Licensed Carrier \& Anchor}}_{\text{pre-Boolean } U_0 \to \text{Bit}},\;\underbrace{T_2\text{: Local Rewrites, Causal Interchange \& Priced Supply}}_{\text{grammar } \perp \text{ cost}},\;\underbrace{T_3\text{: Zero-Sum-Free Coefficient Monoid}}_{\text{no cancellation before readout}},\;\underbrace{T_4\text{: Boundary Map \& Observable Convention}}_{\text{endpoint vs history}}\Big)$$

Within this declaration:

1. **Before bits (`T1`):** A bare fixed-point-free involution $p : X \to X$ (`U0` / inscription `<>`) names neither `0` nor `1`, carries no decidable equality, and need not cover $X$. Promoting a raw mark to a Boolean carrier requires explicit `Terms`: carrier $X$, anchor $a : X$, partner involution $p$, and `OrbitCovers(X, a, p)`.
2. **Local rules, causal quotient, and priced resources (`T2`):** Computation proceeds by finite local rewrite rules with declared footprints. Disjoint adjacent steps interchange (`HistoryEqv`); overlapping steps do not. Finite-state rules do not supply an unbounded scratch store; fresh ancillas and reset/erasure retain explicit cost or garbage records, and allowed program grammar is kept independent of step pricing.
3. **What makes it *classical* (`T3`):** Pushing weights $w$ over finite fibres of a boundary map $q : E \to B$, $(q_* w)(b) = \sum_{e:\,q(e)=b} w(e)$, yields classical reachability (`Bool.or` / $\mathrm{NP}$) compatible with counting (`Nat.+` / $\#\mathrm{P}$) and shortest-path (`Tropical Nat min`) semantics **if and only if** the weight monoid is **zero-sum-free**:
   $$\mathrm{ZeroSumFree}(0_S, +) \;\Longleftrightarrow\; \text{existence of a faithful Boolean support homomorphism } s : S \to \mathrm{Bool}$$
   (checked constructively for decidable zero equality in [ClassicalComputationDefinitive.lean](pfp_classical_computation/lean4/ClassicalComputationDefinitive.lean)).
   Crucially, `ZeroSumFree` is an *additive* condition at fibre aggregation; classical local gates such as `F2_XOR` can act locally on bitstrings yet cancel (`true XOR true = false`) if used as a fibre addition monoid.
4. **Where quantum computation branches (`T3 -> QM`):** Quantum computation keeps finite local histories and boundary pushforward while relaxing `T3`'s `ZeroSumFree` term to rings/monoids with nonzero canceling pairs ($1 + (-1) = 0$ in $\mathbb{Z}$, $\mathbb{Z}[i]$, or $\mathbb{Z}[\zeta_{2^n}]$). Interference lives in this loss of zero-sum-freedom prior to boundary readout, without assuming $\mathbb{C}^N$ or continuum amplitudes at `U0`.
5. **What is observed (`T4`):** Endpoint readout and causal-history readout are distinct boundary quotients; an observable on a quotient must respect its identified representatives or aggregate explicitly over fibres.

---

## 1. Why Standard Textbook Definitions Fall Short (7 Smuggled Terms)

Standard textbook and baseline LLM descriptions (audited in [classical_computation_definitions.md](classical_computation_definitions.md) and checked against [textbook_definition_audit.json](pfp_classical_computation/evidence/textbook_definition_audit.json)) silently treat contingent `Terms` as automatic features of nature. On the original textbook sections, `7/7` smuggled-term checks fired (`5/7` remained unresolved even after adding a later `U0` + erasure note).

| # | Smuggled Textbook Term | Implicit Textbook Assumption | Omega Codex Explicit Term & Countermodel |
|---|---|---|---|
| 1 | `BIT_ORIENTATION` | Bits already arrive labeled `0` and `1`, and `NOT` swaps named values. | `T1` requires an explicit anchor $a : X$ and binding (`false ↦ a`, `true ↦ p(a)`). Unanchored free involutions have swapped raw maps `Map.swapped`. |
| 2 | `CARRIER_EQUALITY_AND_COVERAGE` | State equality (`DecidableEq`) and single-orbit coverage come for free with a mark. | In `Fin 4` with `p = [1,0,3,2]` anchored at `0`, the walk hits only `{0, 1}` (`step 6 = 0`, `step 7 = 1`); `OrbitCovers` is `false`. |
| 3 | `LOCAL_RULES_AND_CAUSAL_IDENTITY` | Commutativity of steps reduces either to trivial trace equality or free global interchange. | On `1212`, moves `[0, 2]` and `[2, 0]` yield distinct trace lists (`lists_equal: false`) in one `InterchangeEqv` diamond ending at `2121`; on `1122`, offsets `1` and `2` share position `2` and fail to commute. |
| 4 | `FRESH_STORAGE` | Blank tape cells or fresh circuit wires are free and inexhaustible. | Fixed finite state spaces repeat by the pigeonhole bound; unbounded fresh marks or ancillas require priced supply. On unbounded `BitWord`, finite parity flips cannot implement `everywhereFlip` (all-zero escape length `M + 1`). |
| 5 | `PROGRAM_GRAMMAR_AND_RESOURCE_COST` | complexity verdicts (`P` vs `NP`) depend only on problem hardness, independent of grammar. | In [WitnessedOccurrenceCost.lean](../../lean4/Computation/WitnessedOccurrenceCost.lean), fixing carrier `BitWord`, `tpair`, and output-length charge yields opposite `PEqualsNP` outcomes between `fnModel` and `bqModel` / `oOutLenModel`. |
| 6 | `AGGREGATION_WITHOUT_CANCELLATION` | "Classical determinism or ordinary probability" is physical prose rather than an algebraic condition. | `Bool_OR`, `Nat_Add`, and `Tropical_Nat_Min` (identity $\infty$) satisfy `ZeroSumFree`; `Int_Add` (`1 + (-1) = 0`), `F2_XOR` (`1 XOR 1 = 0`), and `Z_i_Add` (`i + (-i) = 0`) defeat faithful Boolean support on one two-element fibre. |
| 7 | `OBSERVABLE_BOUNDARY` | The "output" is unambiguous without naming the quotient `q` and mode. | A single-site fork `A → B → D` and `A → C → D` yields one endpoint `D` (fibre weight `2`) across two inequivalent causal histories (weight `1` each). |

---

## 2. Formal Four-Slot Specification (`Terms`) and Scope Discipline

The Lean 4.33.0 module [ClassicalComputationDefinitive.lean](pfp_classical_computation/lean4/ClassicalComputationDefinitive.lean) (`import Init` only) formalizes the finite constructive witnesses and checks `38` theorems (`8` zero-axiom `[]`, remaining theorems `[propext]` / `[propext, Quot.sound]`, `0 Classical.choice`, `0 sorryAx`; see [lean_axiom_audit.json](pfp_classical_computation/evidence/lean_axiom_audit.json)).

Following `gpt-6.2-astra`'s vector-store red-team review (`VS_02`, `accepted: true`, [wave4_vector_store_receipt.json](pfp_classical_computation/evidence/wave4_vector_store_receipt.json)), **we separate what `ClassicalComputationTerms.soundness` checks from what the full multiway corpus checks**:

- **`ClassicalComputationTerms`** (`ClassicalComputationDefinitive.lean`) records a licensed `(X, a, p)` with `OrbitCovers`, decidable weight equality, zero-sum-free `(0_S, +)` with `add zero zero = zero`, positive `stepPrice`, and `endpointQuotient : Bool`. Its `classical_computation_terms_soundness` theorem concludes two-point coverage of `X` and `FaithfulSupportHom` preservation on two-input addition.
- **Full `T2` & `T4` multiway machinery** — causal `HistoryEqv`, grammar vs output-length separation, erasure census, and multi-step `q_*` pushforward — resides in the companion corpus files [MultiwayCausalInvariance.lean](../computation/from_u0_to_computation/lean4/FromU0ToComputation/MultiwayCausalInvariance.lean), [WitnessedOccurrenceCost.lean](../../lean4/Computation/WitnessedOccurrenceCost.lean), and [BoundaryProjectionBridge.lean](../../lean4/Computation/BoundaryProjectionBridge.lean).

### 2.1 Zero-Sum-Free Classification Table

| Weight Monoid | Additive Identity | Classical Support (`FaithfulSupportHom`) | Minimal Two-Element Witness / Note | Lean / Host Status |
|---|---|---|---|---|
| `Bool_OR` | `false` | `true` | `false OR false = false`, rest `true` | `bool_or_zero_sum_free` (`[propext]`) |
| `Nat_Add` | `0` | `true` | `x + y = 0 ⇒ x = 0 ∧ y = 0` | `nat_add_zero_sum_free` (`[]`) |
| `Tropical_Nat_Min` | `none` ($\infty$) | `true` | `min(∞, ∞) = ∞`; finite with anything stays finite | `tropMin_zero_sum_free` (`[propext]`) |
| `Int_Add` | `0` | `false` | `1 + (-1) = 0` (`1 ≠ 0`, `-1 ≠ 0`) | `int_add_not_zero_sum_free` (`[]`) |
| `F2_XOR` | `false` | `false` | `true XOR true = false` | `xor_not_zero_sum_free` (`[]`) |
| `Z_i_Add` ($\mathbb{Z}[i]$) | `(0, 0)` | `false` | `(0, 1) + (0, -1) = (0, 0)` (or `(1,0)+(-1,0)`) | `gi_not_zero_sum_free` (`[]`) |
| `Z8_Cyclotomic_Add` ($\mathbb{Z}[\zeta_8]$) | `(0, 0, 0, 0)` | `false` | `(1, 0, 0, 0) + (-1, 0, 0, 0) = 0` | Checked in `VS_01` host oracle & Lean bridge |

Notice Astra's refinement: `ZeroSumFree(0_S, +)` is strictly an **additive** pushforward criterion (`q_* w`). A *unital semiring* homomorphism additionally requires `1_S ≠ 0_S` and zero-divisor freedom (`Nat × Nat` has `(1,0)*(0,1) = (0,0)`). Furthermore, nonzero accepting weight under a classical semiring only certifies reachability (`Bool` support), not a bounded-error complexity class such as `BPP`.

---

## 3. Grade 5 Campaign Solutions (`OWE-05`, `OWE-350`, `OWE-10` — Ranks 19, 20, 22, 24, 25, 27)

All six aligned finite targets from [next_15_targets.md](../grade5_campaign/next_15_targets.md) were constructively formalized in [ClassicalComputationDefinitive.lean](pfp_classical_computation/lean4/ClassicalComputationDefinitive.lean), executable-tested in [oracles.py](pfp_classical_computation/pfp_cc/oracles.py) / [operad_runner.py](pfp_classical_computation/pfp_cc/operad_runner.py), and solved by `gpt-6.2-sol` in Wave 4 (`accepted: true`). Parent `OWE` tracks stay **`OPEN`** because solving these finite obstructions does not supply whole-carrier native completeness or `R7` representation axioms.

| Track & Rank | Target Summary | Constructive Solution / Concrete Witness | Parent Track Status (Astra `VS_02`) |
|---|---|---|---|
| **OWE-05 / Rank 19** (`fin4TwoCycle`) | Orbit walk & `OrbitCovers` necessity | Walk from `0` under `p=[1,0,3,2]` alternates `0, 1, 0, 1...` (`step 6 = 0`, `step 7 = 1`), missing `{2, 3}`; parity classifies walks (`orbitWalk_parity`) without supplying `OrbitCovers` (`fin4TwoCycle_orbit_unreached`). | **OPEN** — missing received-mark whole-$X$ coverage and indexed reading binding. |
| **OWE-05 / Rank 24** (`chart_gluing`) | 2-colorability vs descended partner | **Triangle:** `two_colorable = false`, `partner_descent = false`. **Square:** `two_colorable = true` (`[F,T,F,F]`), `partner_descent = false` (`0F ~ 3F` while partners `0T`, `3T` lie in classes `1` and `3`). **Isolated:** both `true`. | **OPEN** — quotient descent check separates chart compatibility from partner descent. |
| **OWE-350 / Rank 20** (`causal_invariance`) | Local `Swap2` interchange | On `"1212"`, `[0, 2]` and `[2, 0]` end at `"2121"` with distinct intermediate lists (`"2112"` vs `"1221"`, `lists_equal: false`, `interchange_equivalent: true`). On `"1122"`, `[1, 2]` (`"1221"`) lacks legal competing `[2, 1]` (`commutes: false`). | **OPEN** — native `R7` primitive interpretation & encode/decode transport still required. |
| **OWE-350 / Rank 25** (`finite_wire_parity`) | Finite wire support vs `everywhereFlip` | Toggling `["101","01","101","11","01"]` cancels duplicate words modulo `2` to canonical `["11"]`; any finite list with max length $M$ fixes the all-zero word of length $M + 1$ (`M = 3 → "0000"`), whereas `everywhereFlip` flips it (`everywhereFlip_not_finite_wire`). | **OPEN** — same finite/global gap as Rank 20. |
| **OWE-10 / Rank 22** (`fs_generator_scan`) | Finite-state generator divergence | Arbitrary prefix bound (`A` vs `B` diverging at index `15`, no conclusion past `15`) vs bounded product-state scan (`g6` period-6, `g4` period-4: first mismatch at step `3`, product bound `6 × 4 = 24`; pigeonhole forces a state-pair repeat by `n × m`). | **OPEN** — neither finite generator comparison constructs an unrestricted ambient point on $X$. |
| **OWE-10 / Rank 27** (`transcript_obstruction`) | Finite transcript vs twin completion | For queries `[0, 3, 5, 9]`, `max = 9` gives minimal beyond-query twin disagreement index `10` (`no_finite_transcript_realizer`). If outputs remain lazy over the input thread instead of detached finite transcripts, that obstruction ceases to hold. | **OPEN** — ambient completion requires completeness/continuity/shrinking prefix fibres. |

---

## 4. Empirical PFP Workflow Architecture & Multi-Provider Results

The workflow `WF_ZJHC_CLASSICAL_COMPUTATION` ([workflow_classical_computation.yaml](pfp_classical_computation/yaml/workflow_classical_computation.yaml)) implements strict separation between stochastic proposal (`Layer 1`), token/schema formatting (`Layer 2`), host-executed verification (`Layer 3` — Lean `4.33.0`, exact integer/Boolean Python oracles, AST zero-float checks, phantom-citation resolution), and non-authoritative immune selection (`Thymus`, `WF55`, `WF56`):

- **Thymus Negative Selection (`WF55` preflight):** Screened `5` detector candidates against `5` valid self fixtures ([thymus_screening_receipt.json](pfp_classical_computation/evidence/thymus_screening_receipt.json)); `4` remained `SELF_TOLERANT_CANDIDATE` (`AuthorityEffect: None`) and `1` synthetic autoimmune rule (`AB_OVERBROAD_TRUE_BAN_AUTOIMMUNE`) was `RETIRED_AUTOIMMUNE` after flagging valid JSON.
- **Coloured Operad Library (`WF56`):** `10` operations typed over `State`, `Contract`, `Code`, `Proof`, `Audit`, `Receipt`, `Diagram`, `Prompt`, `Corpus`, and `Terms`; planar grafting checked via [planar.py](../pfp/operads/code/pfp_operads/planar.py) (`ill_typed_composition_refused: true`), `6` real bodies `HOST_VERIFIED`, and `coincidental_swap_decoy` `REFUSED` on unseen probe pairs ([operad_catalog_audit.json](pfp_classical_computation/evidence/operad_catalog_audit.json)).

### 4.1 Campaign Results Across Waves 1–4 (`$3.870596 / $4.00` Budget)

| Wave & Run / Slice | Model(s) / Target | Observed Result & Key Finding | Source Receipt |
|---|---|---|---|
| **Wave 1** (Cheap Mining) | `nvidia/nemotron-3.5-bolt-e4b`, `groq:openai/gpt-oss-20b`, `cerebras:qwen-3.8-27b`, `nv_minimax`, `gpt-4o-mini` (`19` runs) | **`8/19` accepted**, `11` rejected. `nv_bolt4b` emitted `{}` on `CAL_01`/`CAL_03`, passed `CAL_02`; `cerebras` returned HTTP error (`0/3`); `9` structured failure signatures chained into [wf55_failure_rule_ledger.jsonl](pfp_classical_computation/evidence/wf55_failure_rule_ledger.jsonl). | [wave1_mining_receipt.json](pfp_classical_computation/evidence/wave1_mining_receipt.json) |
| **Wave 2 — Seam 2** (`logit_bias`) | `gpt-4o-mini` baseline vs `logit_bias` `-100` on banned tokens (`CAL_03_CHART_SQUARE`) | Identical raw output (`sha256:0493c820...e624`, `$0.000174` each); both rejected by Layer-3 Oracle (`partner_descent_exists: true`, invalid `[F,T,F,T]`). Supports that schema + logit constraints do not replace host verification. | [seam2_logit_probe_receipt.json](pfp_classical_computation/evidence/seam2_logit_probe_receipt.json) |
| **Wave 2 — Held-Out G0 vs G2** | `oai_4omini` & `nv_minimax` (`10` paired panels) | `G0 = 3/10` (`oai_4omini` `1/5`, `nv_minimax` `2/5`) vs `G2 = 5/10` (`oai_4omini` `2/5`, `nv_minimax` `3/5`). Because `nv_minimax` regressed on `H2` (`True → False`), `WF55` enforced `REJECTED_BY_TRIAL`. | [wave2_paired_trial_receipt.json](pfp_classical_computation/evidence/wave2_paired_trial_receipt.json) |
| **Wave 3 — Frontier (V1)** | `nv_nemotron120b`, `nv_mistral1t`, `nv_kimi_k3pro`, `fugu-max`, `fugu-ultra-v2.0`, `gpt-6.2-sol`, `gpt-6.2-astra` | `nv_nemotron120b`: `status="length"` (`4096/4096` reasoning tokens). `mistral1t` & `kimi`: timed out at `180s`. `fugu-max` (`266.8s`, `$1.157540`): missed `rank_25` & `rank_22`. `fugu-ultra-v2.0` (`266.3s`, `$0.949035`): missed `rank_24` & `rank_22`. `gpt-6.2-sol` (`198.0s`, `$0.095410`): caught missing V1 `g6`/`g4` spec (`TYPED_REFUSAL`). `gpt-6.2-astra` (`178.3s`, `$0.326120`): **`accepted: true`** (`verdict: "residual"`). `w3_lean_sol62` (`117.8s`, `$0.065444`): emitted standalone Lean `4.33.0` module (`LivePfpCandidate`) compiling cleanly with `0 Classical.choice`, `0 sorryAx`. | [wave3_frontier_receipt.json](pfp_classical_computation/evidence/wave3_frontier_receipt.json) |
| **Wave 4 — Paired `VS_01`** | `gpt-4o-mini` & `gpt-6.2-sol` (`no_vs` vs `vs_6b06e5c94f448191bf41f8880f83ebbf`, `1,076` files / `29.95 MB`) | `4o-mini` hallucinated 4 `.lean` names without VS and cited flattened `.md` filenames (`13` `file_search` calls, `$0.040394`) while failing `11220` swaps with VS. `gpt-6.2-sol` refused without VS (`TYPED_REFUSAL`, `$0.012794`, `5/5` math right) and succeeded with VS (**`accepted: true`**, `6` `file_search` calls, `$0.107758`, exact 4 Lean declarations). | [wave4_vector_store_receipt.json](pfp_classical_computation/evidence/wave4_vector_store_receipt.json) |
| **Wave 4 — V2 Synthesis + VS** | `gpt-6.2-sol` (`V2` + VS) | **`accepted: true`** (`8` `file_search` calls, `154.8s`, `$0.167186`, `0` errors across `T1..T4`, `6` semirings, `7` smuggled terms, and all `6` Grade 5 targets). | [wave4_vector_store_receipt.json](pfp_classical_computation/evidence/wave4_vector_store_receipt.json) |
| **Wave 4 — Corpus Red-Team + VS** | `gpt-6.2-astra` (`VS_02` + VS) | **`accepted: true`** (`18` `file_search` calls, `122.4s`, `$0.876456`, `verdict: "repair"`): checked `10` declarations across `4` Lean files, ruled `four_slot_contradiction_found: false`, gave `5` scope refinements, kept `OWE-05/350/10` `OPEN`. | [wave4_vector_store_receipt.json](pfp_classical_computation/evidence/wave4_vector_store_receipt.json) |
| **Wave 4 — Reasoning Ceiling & Lean** | `nv_nemotron120b` @ `16384` tokens; `w4_lean_sol62_verified` | `nemotron120b` completed cleanly (`status="stop"`, `15,875` output / `13,209` reasoning tokens, `169.5s`), passing 5/6 Grade 5 witnesses and missing only `rank_20` two-step swap strings. `w4_lean_sol62_verified` truncated at `6,144` output tokens (`incomplete`, `$0.067680`). | [wave4_vector_store_receipt.json](pfp_classical_computation/evidence/wave4_vector_store_receipt.json) |

---

## 5. Bridge to the Quantum Version (Next Program Slice)

Within the 4-slot characterization:

- **Fixed from Classical (`T1`, `T2`, `T4`):** Bare `U0` remains pre-Boolean without an anchor license (`T1`); evolutions are finite local multiway rewrites quotiented by causal interchange with explicitly priced fresh marks/ancillas and grammar separate from run charges (`T2`); boundary readout separates endpoints from causal histories (`T4`).
- **Relaxed at `T3`:** Drop `ZeroSumFree(0_S, +)` to admit additive inverses over exact discrete cyclotomic rings such as $\mathbb{Z}[\zeta_{2^n}]$ (or Gaussian integers $\mathbb{Z}[i]$). Phase cancellation appears prior to boundary aggregation while remaining discrete, continuum-free, and exact.

---

## 6. Claim Hygiene Summary

1. **What it supports:** Within Omega Codex's declared finite terms, (a) a bare fixed-point-free involution (`U0`) does not supply Boolean labels, decidable equality, or single-orbit coverage without a licensed `(a, p, OrbitCovers)` carrier; (b) with decidable zero equality and `add zero zero = zero`, finite two-input pushforward commutes with a faithful Boolean support homomorphism iff `ZeroSumFree(0_S, +)` holds (`38` Lean 4.33.0 theorems, `0 sorryAx`, `0 Classical.choice`); (c) across Waves 1–4, combining PFP schema gates, host-executed Python/Lean oracles, Thymus negative selection, coloured operads, and OpenAI Vector Store `file_search` (`vs_6b06e5c94f448191bf41f8880f83ebbf`) separated grounded frontier syntheses (`gpt-6.2-sol`, `gpt-6.2-astra`) from ungrounded or hallucinated outputs (`gpt-4o-mini`, incomplete/truncated/miscalibrated baseline runs).
2. **What it does not support:** It does not resolve the full parent open tracks `OWE-05`, `OWE-350`, or `OWE-10` (native whole-$X$ completeness, `R7` representation transport, or ambient prefix-fibre completion); `ClassicalComputationTerms` itself checks finite two-point coverage and two-input additive zero-sum-freedom rather than encoding full multiway transition relations or bounded-error complexity classes (`BPP`); and empirical provider findings apply to the sampled models, prompts, and dates captured in local runs rather than all possible prompting schemes.
3. **Narrowest defensible claim:** Under declared finite Omega Codex terms (`T1`–`T4`), "classical computation" is constructively distinguished from general discrete phase computation at `T3` by `ZeroSumFree(0_S, +)` on finite additive fibre pushforwards, with explicit separation of carrier license (`T1`), rewrite grammar vs resource supply (`T2`), and endpoint vs history readout (`T4`), backed by Lean 4.33.0 and byte-hashed replay receipts.
4. **Next test needed:** Construct the next PFP workflow targeting **Quantum Computation (`T3 -> Z[zeta_{2^n}]`)** — testing explicit additive phase cancellation, discrete Born-rule quadratic modulus pushforward without continuum Hilbert spaces, and unresolved parent obligations in `OWE-350` (`R7` transport) and `OWE-10` (shrinking prefix-fibre completion).
