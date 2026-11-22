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
| [GhzBellSeparation.lean](GhzBellSeparation.lean) | `Chalmers.GhzBellSeparation` | 31 | `[]` (19), `[propext]` (10), `[propext, Quot.sound]` (2) | Exhaustive 32-strategy check of PR #444 GHZ parity conditions matched to `D = (Z - X)/√2` (`strategyWins s ≤ 3`, attained at `3`, contrasted with sequential travelling-probe signaling `A → B, C` attaining `4/4`); non-negative integer and `Nat` convex-mixture bounds (`4 * totalWins ≤ 3 * totalWeight`); exact ordered ring `QSqrt2` (`a + b√2` with sign-and-square non-negativity predicate `isNonNeg`); operator-level derivation of GHZ quantum win numerator `5 + √2` over `8` satisfying `(5 + √2) * 4 > 3 * 8` (`20 + 4√2 > 24`, reducing to `√2 > 1`), `s`-indexed branch parity preservation for both `s ∈ {false, true}` contrasted with unconditioned `s`-mixture dephasing `(10 + √2)/16 < 3/4` (`ghz_cue_branch_parity_and_dephasing_control`); and hidden-cut clock hierarchy `3/4 < (2 + √2)/4 < 4/4` plus zero cue-bias from the cut label alone. |
| [ReflectiveRevisionBoundary.lean](ReflectiveRevisionBoundary.lean) | `Chalmers.ReflectiveRevisionBoundary` | 19 | `[]` (18), `[propext]` (1) | Exact 4-packet policy census `(16, 4, 2, 1)` isolating `(x, _z) ↦ x`; explicit 4-entry `lookupTable` matching all 4 static input-output pairs; 8-packet `(p, g, c)` collision after `p := false` (`(false,false,false)` vs `(true,true,false)`), constructive check that no 1-bit `Packet8 → Bool` summary recovers both `currentRec` and `currentRec ∘ resetPrep`, constructive 2-bit summary sufficiency, and `(2, 4, 8)` signature counts; `NT` bijection pushforward invariance (`nt_bijection_preserves_public_joint_marginals`) across finite multi-step intervention-report traces (kept distinct from Proposition 2 dark-copy extension); and finite held-out rule-perturbation separation of `selfRevisionRuleUpdater` from `fixedSelfTagCopier` and `verbalTagOnlyMimic`. |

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

5. **Held-Out Rule-Perturbation Self-Consistency Check (`reflective_updater_separated_from_self_tag_mimics`)**
   - **Task:** Maintain agreement between enacted packet verdicts `enactedVerdict s p` and self-model predictions `selfPredictedVerdict s p` across both `keepBaseline` and `switchToCorroborated` rule regimes on `Bool × Bool`.
   - **Comparison class:** Finite 2-field state maps `RulePerturbation → ReflectiveState` over `RevisionRuleMode × RevisionRuleMode` (`4` composite states / `2` bits), comparing `selfRevisionRuleUpdater` (updates both active rule and self-tag, `2` reachable states) against `fixedSelfTagCopier` (updates active rule while holding a `1`-state fixed self-tag) and `verbalTagOnlyMimic` (updates self-tag while holding a `1`-state fixed active rule).
   - **Cost measure:** Reachable `(activeRule, selfModelTag)` state pairs (`1`-tag or `1`-rule fixed mimics fail at `(true, false)` under `switchToCorroborated`; the `2`-state coupled updater passes this finite check without certifying lived enactment or open-ended agency).

## Preserved Reunion Lean 4 Modules

The relocated Reunion package under [../sources/gerunds_reunion_astra/lean4/](../sources/gerunds_reunion_astra/lean4/README.md) remains byte-preserved at its archived custody digests:

- [EncounterSchedule.lean](../sources/gerunds_reunion_astra/lean4/EncounterSchedule.lean) — Case M timing comparisons, opposing commitment windows, and camera gate bounds.
- [EncounterPayoff.lean](../sources/gerunds_reunion_astra/lean4/EncounterPayoff.lean) — Win-count to Bell-score bridge, local repair bounds, marginals, reversal, and controls.
- [LivingDecision.lean](../sources/gerunds_reunion_astra/lean4/LivingDecision.lean) — Cue-dependent policy branches, credence thresholds, discarded-input bounds, and schedule certificates.
- [T01Verified.lean](../sources/gerunds_reunion_astra/lean4/T01Verified.lean), [T03Verified.lean](../sources/gerunds_reunion_astra/lean4/T03Verified.lean), [T06Verified.lean](../sources/gerunds_reunion_astra/lean4/T06Verified.lean) — Maintained T01/T03/T06 formal inputs with `#print axioms` census declarations.
- [T01Verbatim.lean](../sources/gerunds_reunion_astra/lean4/T01Verbatim.lean), [T03Verbatim.lean](../sources/gerunds_reunion_astra/lean4/T03Verbatim.lean), [T06Verbatim.lean](../sources/gerunds_reunion_astra/lean4/T06Verbatim.lean) — Unmodified historical control snapshots.

## Artifact Claim Summary

1. **What it supports:** Within the declared finite models and algebraic rings, Lean `4.33.0` checks the pullback null-lift criterion and inhabited conscious pullback witnesses, Proposition 2 dark-copy trace-distribution invariance on `U × Bool`, strict-vs-weak order preservation on a preordered scale with `bot`, the conditional `PresenceBridge` separation, the `3/4` vs `(5 + √2)/8` `s`-indexed GHZ separation (and `(10 + √2)/16 < 3/4` unconditioned `s`-mixture control) in `QSqrt2`, the `3/4 < (2 + √2)/4 < 1` hidden-cut clock hierarchy, the `(16, 4, 2, 1)` policy census with its 4-entry lookup mimic, the 1-bit vs 2-bit post-reset retention boundary, `NT` bijective relabeling invariance of public joint marginals, and held-out perturbation separation of a 2-state self-revision rule updater from 1-tag/1-rule mimics.
2. **What it does not support:** These finite checks do not derive quantum amplitudes, relativistic spacetime metrics, human cognition, or phenomenal presence from record algebra alone, do not collapse QM, GR, self-revision, and qualia into a single isomorphism, and do not license `StrictMirroring` or `PresenceBridge` across metaphysically possible worlds without an independent bridge.
3. **The narrowest defensible claim:** Each theorem holds conditionally on its explicit Lean 4 structure fields and finite carrier definitions using core `Init` foundations with axioms restricted to `{propext, Quot.sound}`.
4. **The next test needed:** Cross-check every mechanized constant, parity sign, and countermodel against the exact Python verifiers (`unified_ghz_bell_probe.py` and `self_awareness_revision_audit.py`) and evaluate held-out empirical transfer controls where physical or human protocols are proposed.
