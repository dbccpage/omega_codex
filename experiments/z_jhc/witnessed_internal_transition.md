# Witnessed Internal Transition on Fixed Terms from `U0`

**Statement:** On the supplied three-state `UnorderedPair` configuration space, an equal configuration changes to a different configuration under the unique non-injective equivariant update.

**Holds On (Terms):** Lean 4.33.0 core, a canonical `Unnamed.U0` with its free partner and propositional single-orbit coverage, unordered pairs with repetition, computable equality for the data readout, the supplied update, and equal initialization.

**Discharges / Extends:** Extends the standalone classical-computation experiment with a one-step witness and support bridge. The carrier, swap, orbit and unordered occurrence now transport to the repository’s `Unnamed.U0`. The witnessed update acts on two-copy configurations over that carrier.

**Counterexamples / Excluded Scope:** Bare canonical `U0` admits no non-injective equivariant self-map; its unordered occurrence quotient is a subsingleton. L3 and L5 remain open. No performed execution or general programmable-computer claim follows from these static theorems.

**Lean / Rust / Receipt Pointers:** The [canonical bridge](pfp_classical_computation/lean4/CanonicalU0Bridge.lean) contains the transport theorems and prints their axiom dependencies. [Review regressions](pfp_classical_computation/tests/test_pr587_review_regressions.py) check the witness and replay boundaries; [fixture revalidation](pfp_classical_computation/evidence/pr587_fixture_revalidation.json) preserves the earlier fixture records. No new Rust theorem check is registered.

countermodel: An embedded two-pole orbit and a fixed occurrence state can coexist with an unrelated fixed-state transition `c -> d`; the earlier verifier accepted its readout change.

obstructs: Existence of a `U0` embedding alone does not connect an arbitrary finite witness to `U0`. The repaired verifier requires `before` in the embedding image and `after` in the declared occurrence orbit.

**AuthorityEffect:** `None`  
**Formal Modules:** [WitnessedInternalTransition.lean](pfp_classical_computation/lean4/WitnessedInternalTransition.lean), [WitnessedTransitionSupportBridge.lean](pfp_classical_computation/lean4/WitnessedTransitionSupportBridge.lean)  
**Host Verifier & Packet:** [transition_verifier.py](pfp_classical_computation/pfp_cc/transition_verifier.py), [witnessed_internal_transition.yaml](pfp_classical_computation/yaml/packets/witnessed_internal_transition.yaml)  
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

Every candidate verified by `WITNESSED_INTERNAL_TRANSITION_U0_V1` in [transition_verifier.py](pfp_classical_computation/pfp_cc/transition_verifier.py) records its achieved levels independently so failure to reach higher levels never erases verified lower-level results:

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
