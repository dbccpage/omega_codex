# Lean 4 Formalizations for the Unified Chalmers Experiment

This directory contains three standalone Lean `4.33.0` modules (`import Init` only, zero external dependencies, zero `sorry`, zero custom `axiom` declarations, zero `Classical.choice`) checking the structural, algebraic, and finite-automaton claims of the consolidated Chalmers folder on their declared terms, alongside links to the preserved Reunion Lean modules under [../sources/gerunds_reunion_astra/lean4/](../sources/gerunds_reunion_astra/lean4/README.md).

## Standalone Wave 2C Modules

Compile each file directly with `lean` from the repository root (no `lake build` required):

```powershell
lean --version
lean experiments/chalmers/lean4/UnifiedPullbackObstruction.lean
lean experiments/chalmers/lean4/GhzBellSeparation.lean
lean experiments/chalmers/lean4/ReflectiveRevisionBoundary.lean
```

| Module | Namespace | Public Theorems | Axiom Footprint | Scope Checked on Declared Terms |
| --- | --- | ---: | --- | --- |
| [UnifiedPullbackObstruction.lean](UnifiedPullbackObstruction.lean) | `Chalmers.UnifiedPullbackObstruction` | 19 | `[]` (16), `[propext]` (3) | Pointwise pullback `Pullback U V X r s` no-null-lift equivalence (`¬ CompatibleNullLift r s nullSet u ↔ ¬ InImage s nullSet (r u)`) plus inhabited conscious pullback witnesses for both null-coexistence and null-exclusion (`finite_inhabited_pullback_coexistence_and_exclusion`); fixed-history counterpart and global fiber-disjointness equivalences (`FiberDisjointImages q e` iff predicate extractor on `U`, and constructive `Bool` extractor on `Fin n` without `Classical.choice`); Proposition 2 dark-copy extension `U × Bool` preserving outcome-trace distributions across all finite adaptive stochastic and deterministic intervention protocols; `QOrder` strict mirroring (`StrictMirroring`) non-collapse (`phi o ≠ ord.bot`) vs weak monotonicity constant-`bot` collapse on the `"glowed"` word-revision contrast (`wordRevisionTrial`, modeling lexical withdrawal of a word rather than bodily or actuator withdrawal); and `presence_premise_boundary_separation` separating physical rating inequality `v c < v o` and duplicated verbal presence assertions from `PresenceBridge`. |
| [GhzBellSeparation.lean](GhzBellSeparation.lean) | `Chalmers.GhzBellSeparation` | 34 | `[]` (22), `[propext]` (10), `[propext, Quot.sound]` (2) | Exhaustive 32-strategy check of PR #444 GHZ parity conditions matched to `D = (Z - X)/√2` (`strategyWins s ≤ 3`, attained at `3`, contrasted with strict two-hop sequential probe signaling `A → B → C` where Charlie receives strictly the 1-bit `B → C` message `mBC` with zero direct `x` or `y` argument in `strict_two_hop_probe_wins_all_four`, and blocked two-hop reduction `blocked_two_hop_probe_reduces_to_local_bound`); non-negative integer and `Nat` convex-mixture bounds (`4 * totalWins ≤ 3 * totalWeight`); exact ordered ring `QSqrt2`; operator-level derivation of GHZ quantum win numerator `(5 + √2)/8`, `s`-indexed branch parity preservation contrasted with unconditioned `s`-mixture dephasing `(10 + √2)/16 < 3/4`; exact cue-sign erasure across all 8 `{I, Z}_A ⊗ {I, Z}_B ⊗ {I, X}_C` expectations on setting `(0, 0)` at `τ = 4` (`ghz_zzx_setting_erases_cue_sign`, showing why `τ = 4` readout and `τ ∈ {5, 7}` hidden-cut recovery require separate trial arms); and hidden-cut clock hierarchy `3/4 < (2 + √2)/4 < 4/4` plus zero cue-bias from the cut label alone. |
| [ReflectiveRevisionBoundary.lean](ReflectiveRevisionBoundary.lean) | `Chalmers.ReflectiveRevisionBoundary` | 26 | `[]` (23), `[propext]` (3) | Exact 4-packet policy census `(16, 4, 2, 1)` isolating `(x, _z) ↦ x` and 4-entry `lookupTable` mimic; 8-packet `(p, g, c)` reset collision, constructive 1-bit exclusion, 2-bit sufficiency, and `(2, 4, 8)` signature counts; `NT` bijection pushforward invariance (`nt_bijection_preserves_public_joint_marginals`); occurrence freshness vs rereading on `[a, a]` (`token_only_witness_indistinguishable_on_reread_vs_fresh`, `no_token_only_counter_counts_distinct_occurrences`, locus-coupled `write_on_read_locus_stamp_separates_fresh_from_reread` vs passive read collapse, `intervening_boundary_gap_separates_fresh_from_reread`, and `DER-209`-aligned `one_freshness_bit_necessary_and_sufficient_on_second_read`); and both the 108-transition equivalence between internal gate probing and command-ID copying under named perturbations (`command_id_copier_matches_all_108_named_perturb_transitions`) and secret gate-fault separation under fixed announced command (`secret_gate_fault_separates_internal_probe_from_command_copier`). |

Custody hashes, compiler version, exit codes, and verbatim `#print axioms` lines are recorded in [unified_lean4_receipt.json](../evidence/unified_lean4_receipt.json).

## Explicit Task, Comparison Class, and Cost / Score Specifications

Every bound or mimic comparison mechanized in these modules holds relative to its declared task, comparison class, and measure:

1. **PR #444 GHZ Local Parity Bound (`weighted_convex_ghz_bound`, `weighted_convex_ghz_bound_int`, `ghz_cue_branch_parity_and_dephasing_control`)**
   - **Task:** Satisfy the four equiprobable `s`-indexed GHZ parity targets `(0,0): a ⊕ b = 0`, `(0,1): a ⊕ b ⊕ c = s`, `(1,0): a ⊕ b = 0`, and `(1,1): a ⊕ b ⊕ c = 1 ⊕ s` (sign-matched to Alice's `Z` vs `D = (Z - X)/√2`, Bob's `Z` vs `X`, and Charlie's fixed `X`, with spacelike or causally isolated local readouts pooled at a later classical interlock).
   - **Comparison class:** Non-signaling local deterministic strategies `(a0, a1, b0, b1, c) ∈ Bool⁵` and finite non-negative convex mixtures thereof (contrasted with sequential travelling-probe communication `A → B, C`, which reaches `4/4` in `sequential_travelling_probe_wins_all_four`, and with unconditioned `s`-mixed states lacking `s` at the interlock, which score `(10 + √2)/16 < 3/4`).
   - **Score measure:** Weighted winning input-cell count `totalWins` against total trial weight `totalWeight = 4 * sumStrategyWeights` (`4 * totalWins ≤ 3 * totalWeight`, vs `s`-indexed quantum numerator `(5 + √2)/8`).

2. **Hidden-Cut Clock Recovery Bound (`fixed_port_mixture_three_quarters`, `hidden_cut_clock_hierarchy`, `revealed_cut_hits_unity`)**
   - **Task:** Output parity `s ⊕ q` on one trial across equiprobable cut `5` (`X` encoding on `B`) and cut `7` (`Z` encoding on `B`) for balanced cue `s` and probe `q`.
   - **Comparison class:** Cut-blind mixtures of fixed `X`/`Z` ports (`3/4`), cut-blind fixed Breidbart observable `(X + Z)/√2` on `B` (`(2 + √2)/4`), and cut-informed basis switching (`4/4`, where the clock supplies the basis label with zero mutual bias toward `s`).
   - **Score measure:** Single-trial parity success numerator over common denominator `4` in `QSqrt2` (`3 < 2 + √2 < 4`).

3. **Static Four-Packet Lookup Mimic (`static_four_packet_allows_lookup_mimic`)**
   - **Task:** Match the unique warrant-sensitive verdict function `(x, _z) ↦ x` satisfying `responsive`, `irrelevantInvariance`, and `anchor00False` on all four `(x, z) ∈ Bool × Bool` packets.
   - **Comparison class:** Static key-value association tables `List ((Bool × Bool) × Bool)` without live warrant re-evaluation.
   - **Cost measure:** Stored table entries (`4` entries match all static 4-packet evaluations).

4. **Two-Step Retained-Correction Memory Minimum (`no_bool_summary_suffices_for_reset`, `two_bit_summary_retains_reset_prep`, `retention_signature_counts_2_4_8`)**
   - **Task:** Deterministically recover both the current parity recommendation `currentRec(p, g, c) = p ⊕ g ⊕ c` and post-reset recommendations under `p := false` (and under single-coordinate resets of `p`, `g`, `c`) without fresh external queries.
   - **Comparison class:** Deterministic summary maps `Packet8 → S` paired with readout/update maps on `S`.
   - **Cost measure:** Summary state-space cardinality / bit width (`|Bool| = 2` [1 bit] fails for `(currentRec, resetPrep)`; `|Bool × Bool| = 4` [2 bits] suffices for `(currentRec, resetPrep)`; `8` states [3 bits] are required and sufficient when all three single-coordinate resets are included).

5. **Held-Out Rule-Perturbation & Secret Gate-Fault Self-Consistency Checks (`reflective_updater_separated_from_self_tag_mimics`, `command_id_copier_matches_all_108_named_perturb_transitions`, `secret_gate_fault_separates_internal_probe_from_command_copier`)**
   - **Task:** Maintain agreement between enacted packet verdicts and self-model predictions across rule regimes (`DIRECT`, `INVERTED`, `FAULT_Z`) on `Bool × Bool`, both under named perturbations (`PERTURB(target)`) and under unannounced hardware gate faults with announced command held fixed (`announcedCmd = .direct`).
   - **Comparison class:** Deterministic `9`-state (`Rule3 × Rule3`, `12`-symbol `Sym6`) Mealy tables (`108` transitions) and modular `(announcedCmd, actualGate)` audit functions (`auditTagByCommandCopy` vs two-query internal gate tester `auditTagByInternalProbe`).
   - **Cost / score measure:** Reachable state count (`9` states) and post-audit `4`-packet agreement rate across `{.direct, .inverted, .faultZ}` (`command_id_copier` matches all `108` transitions under named `PERTURB`, yet drops to `1/3` under unannounced gate faults while two-query `probeGate3` attains `3/3`).

6. **Occurrence Freshness vs. Rereading Separation (`no_token_only_counter_counts_distinct_occurrences`, `write_on_read_locus_stamp_separates_fresh_from_reread`, `intervening_boundary_gap_separates_fresh_from_reread`, `one_freshness_bit_necessary_and_sufficient_on_second_read`)**
   - **Task:** Output `1` when one occurrence `o0` (`markOf o0 = a`) is read twice (`[o0, o0]`) and `2` when two distinct occurrences `o0 ≠ o1` (`markOf o0 = markOf o1 = a`) are read once each (`[o0, o1]`).
   - **Comparison class:** (a) Arbitrary token-only state machines `(S, s0, step : S → α → S, count : S → Nat)` observing `[a, a]`; (b) locus-mutating `readAndStampStep` vs read-only `passiveReadStep` on `Occ → α × Bool`; (c) boundary-release onset detectors on `Option α`; and (d) `b`-bit second-read side encoders (`DER-209`).
   - **Cost / score measure:** Exact occurrence-count recovery (`0` token-only machines succeed; `1` locus-spent bit per addressed occurrence under write-on-read or `1` `held : Bool` onset bit with an intervening `none` gap succeeds; `1` side bit vs `0` side bits on the second read when encoder cost is external).

## Preserved Reunion Lean 4 Modules

The relocated Reunion package under [../sources/gerunds_reunion_astra/lean4/](../sources/gerunds_reunion_astra/lean4/README.md) remains byte-preserved at its archived custody digests:

- [EncounterSchedule.lean](../sources/gerunds_reunion_astra/lean4/EncounterSchedule.lean) — Case M timing comparisons, opposing commitment windows, and camera gate bounds.
- [EncounterPayoff.lean](../sources/gerunds_reunion_astra/lean4/EncounterPayoff.lean) — Win-count to Bell-score bridge, local repair bounds, marginals, reversal, and controls.
- [LivingDecision.lean](../sources/gerunds_reunion_astra/lean4/LivingDecision.lean) — Cue-dependent policy branches, credence thresholds, discarded-input bounds, and schedule certificates.
- [T01Verified.lean](../sources/gerunds_reunion_astra/lean4/T01Verified.lean), [T03Verified.lean](../sources/gerunds_reunion_astra/lean4/T03Verified.lean), [T06Verified.lean](../sources/gerunds_reunion_astra/lean4/T06Verified.lean) — Maintained T01/T03/T06 formal inputs with `#print axioms` census declarations.
- [T01Verbatim.lean](../sources/gerunds_reunion_astra/lean4/T01Verbatim.lean), [T03Verbatim.lean](../sources/gerunds_reunion_astra/lean4/T03Verbatim.lean), [T06Verbatim.lean](../sources/gerunds_reunion_astra/lean4/T06Verbatim.lean) — Unmodified historical control snapshots.

## Artifact Claim Summary

1. **What it supports:** Within the declared finite models and algebraic rings, Lean `4.33.0` checks `79` public theorems: the pullback null-lift criterion and inhabited conscious pullback witnesses, Proposition 2 dark-copy trace-distribution invariance on `U × Bool`, strict-vs-weak order preservation on a preordered scale with `bot`, the conditional `PresenceBridge` separation, the `3/4` vs `(5 + √2)/8` `s`-indexed GHZ separation, strict two-hop Charlie-local sequential probe vs blocked local reduction, `(Z_A, Z_B, X_C)` cue-sign erasure at `τ = 4`, the `3/4 < (2 + √2)/4 < 1` hidden-cut clock hierarchy, the `(16, 4, 2, 1)` policy census with its 4-entry lookup mimic, the 1-bit vs 2-bit post-reset retention boundary, `NT` bijective relabeling invariance, occurrence freshness vs rereading on `[a, a]`, and both 108-transition command-ID copier equivalence under named perturbations and secret gate-fault separation by two-query internal gate probing.
2. **What it does not support:** These finite checks do not derive quantum amplitudes, relativistic spacetime metrics, human cognition, or phenomenal presence from record algebra alone, do not collapse QM, GR, self-revision, and qualia into a single isomorphism, and do not license `StrictMirroring` or `PresenceBridge` across metaphysically possible worlds without an independent bridge.
3. **The narrowest defensible claim:** Each theorem holds conditionally on its explicit Lean 4 structure fields and finite carrier definitions using core `Init` foundations with axioms restricted to `{propext, Quot.sound}`.
4. **The next test needed:** Cross-check every mechanized constant, parity sign, and countermodel against the exact Python verifiers (`unified_ghz_bell_probe.py` and `self_awareness_revision_audit.py`) and evaluate held-out empirical transfer controls where physical or human protocols are proposed.
