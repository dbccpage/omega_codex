# B3 survey: PFP, operads, EIS, PCIV, qm_reasoner

**AuthorityEffect:** None.  
**authorized_by:** None.  
**Seat:** B3 prosecutor. This note is an inspection Receipt. It is not a compiled Lean check and not a pytest run.

**Terms:**

- `holds_on`: lines opened in this pass under `code/rust/protocol/epistemic_immune_system/pfp_turn_loop.rs`, `code/rust/protocol/epistemic_immune_system/regulation.rs`, `code/rust/protocol/pfp_immune/main.rs`, `code/rust/protocol/operads/skill_garden.rs`, `code/rust/math/operad_theory/geometric/little_disks.rs`, `experiments/pfp/pfp/domain/immune/danger_gate.py`, `experiments/pfp/eis/domain/danger_gate.py`, `experiments/pfp/eis/domain/treg.py`, `experiments/pfp/eis/antiskills/admitted/registry.json`, `experiments/pfp/eis/antiskills/admitted/truth_boundary_v2/verified-registry.json`, `experiments/pfp/operads/skill_operad/yaml/op_inventory.yaml`, `experiments/pfp/operads/domain/anti_skills/research_papers.py`, `experiments/pfp/operads/domain/operad/treg.py`, `experiments/pfp/pfp_core/immunity.py`, `experiments/pfp/pciv/use_cases/lamarckian_loop.py`, `experiments/pfp/pfp/infrastructure/yaml/prompts/templates/template_operad_compressed.yaml`, `experiments/anomalon/003_oeeis/00_index.md`, `experiments/anomalon/002_oeop/levels/level_05_regulatory_treg_supervision_and_antibody_synthesis.md`, and the `experiments/qm_reasoner/` files named below. `experiments/anomalon/MASTER_FILE_LIST.tsv` was searched before these paths were cited. Rows present there for the immune, registry, operad-yaml, PCIV loop, and `immunity.py` paths are tagged `prompt_referenced_readonly`.
- `supplies_terms`: ten losing items, `B3-L01` through `B3-L10`. `finding_count` is 10.
- Paths named by older notes and absent on this checkout: `.agents/antibodies/` and `.agents/antiskills/` (`list_dir` reported both missing). The historical count of 51 antibody entries is not re-counted here.

No git ref was moved. `code/rust/` and `experiments/pfp/` were not written.

## Losing items

### B3-L01 — Signal-2-alone lockdown

- **Category:** ArchitecturalConflict
- **Sources:** `code/rust/protocol/epistemic_immune_system/pfp_turn_loop.rs:1-11` and `:138-152`; `experiments/pfp/pfp/domain/immune/danger_gate.py:1-6` and `:244-261`.
- **Mechanism:** Both copies state that they are not the OEEIS gate. On zero Signal-1 matches and `defect_count > 0`, severity `HIGH` or `CRITICAL` selects `DEFENSIVE_LOCKDOWN`, `is_refusal` true, and disposition `REFUSE`. Neither copy calls an independence check.
- **Witness:** A single `Signal2` / `Signal2DangerState` with `defect_count >= 1`, severity `HIGH` or `CRITICAL`, and an empty Signal-1 list. The match arm is `(false, Some(_))` in the Rust gate and case 2 in the Python gate.
- **Contrast on disk:** `experiments/pfp/eis/domain/danger_gate.py:1-16` and `:142-156` keep Signal 2 alone at `DIAGNOSTIC_ONLY` with `is_suppressed` false, for every severity. `:183-204` refuses a derived Signal 2 before `evaluate`.
- **Does not support:** That the legacy functions are unreachable, or that `MAX_HILL_COEFFICIENT = 1024` at `pfp_turn_loop.rs:26` was re-executed here.
- **Winning cut:** Keep the OEEIS branch (Signal 2 alone stays diagnostic; suppression needs both signals). Quarantine of the two legacy copies is still an open edit, not done in this note.

### B3-L02 — `handle_decide` holds on a scalar danger score (`CHAL-12`)

- **Category:** ArchitecturalConflict
- **Sources:** `code/rust/protocol/pfp_immune/main.rs:80-87` and `:295-343`; `experiments/pfp/pfp_core/immunity.py:7-18`.
- **Mechanism:** `DecideInput` has only `signal1_matches`, `danger_score`, and `threshold`. `danger_present` is `danger_score > threshold`. The arm `(false, true)` returns status and disposition `HOLD_OR_REPAIR`. There is no observer field and no `TWO_SIGNAL_COLLAPSE` arm in this function. The Python table in `immunity.py` uses the same label for host danger with no rule match, and it also documents an independence check this Rust wire does not carry.
- **Witness:** `signal1_matches: []`, `danger_score` `1/1`, `threshold` `1/2`. The source match selects `HOLD_OR_REPAIR`. That input was not executed in this pass.
- **Does not support:** A claim that `immunity.py` and `handle_decide` agree on independence. Only the disposition label for danger-without-match is the shared row.
- **Winning cut:** The Python OEEIS gate in `B3-L01` is the conjunction rule. A `DecideInput` that carries observer identity and a collapse refusal is `PROPOSED_NEW_ARTIFACT`. `LEXICAL` wording is not involved here.

### B3-L03 — Disconnected anti-skill and anti-op stores

- **Category:** ArchitecturalConflict
- **Sources:**
  - `experiments/pfp/operads/domain/anti_skills/research_papers.py:5-6` says 86 active anti-skills. The tuple at `:31` runs through item number 87 at `:634-640` (`ANTI-MD004-ASTERISK-LIST-STYLE`). A search for `AntiSkillDefinition(` in that file returned 87 matches.
  - `experiments/pfp/eis/antiskills/admitted/registry.json:1-5` has `"specs": []`.
  - `experiments/pfp/eis/antiskills/admitted/truth_boundary_v2/verified-registry.json` (one JSON line) has a nonempty `specs` array, each with `"status":"PROPOSED"` and `"runtime_enforcement":false`.
  - `experiments/pfp/operads/skill_operad/yaml/op_inventory.yaml` lists eight `anti_ops` and one empty list: `glossa.refuse_missing_claim_envelope` (`:60`), `sfh.refuse_bare_except` (`:100`), `sfh.refuse_pass_handler` (`:107`), `sfh.refuse_rust_unwrap` (`:114`), `gti.refuse_sys_path_hack` (`:156`), `gti.refuse_duplicate_test_basename` (`:163`), `ara.refuse_unrecomputed_hash` (`:207`), `ara.refuse_undeclared_omission` (`:214`), and `anti_ops: []` on `meta-no-comments` (`:249`).
  - `experiments/anomalon/003_oeeis/00_index.md:6-11` still names `.agents/antibodies/` (51 entries) and `.agents/antiskills/admitted/registry.json`. Both directories are absent here.
  - `experiments/pfp/eis/antibodies/` is a separate tree (`ab_*.json`, `anti_*.yaml`, `pharmacy_catalog.json`, plus `candidates/`, `definitions/`, `specs/`, and one further subfolder). It was listed, not joined to the 87-tuple.
- **Witness:** Four live paths (87-tuple, empty `specs`, eight YAML anti-ops, antibody directory) plus one sibling verified-registry file, and two syllabus paths that are not on disk. The module docstring count (86) does not match the last number (87).
- **Does not support:** The syllabus sentence that only the YAML anti-ops are read by a resolver. `resolver.py` was not opened in this pass.
- **Winning cut:** One anti-op type owned by one store is `PROPOSED_NEW_ARTIFACT`.

### B3-L04 — Treg threshold drift against FDP at most `1/10`

- **Category:** ArchitecturalConflict
- **Sources:**
  - `code/rust/protocol/epistemic_immune_system/regulation.rs:1-6` and `:21-31`: `TregSupervisor::default` sets `Ratio::new(1, 10)` and `min_samples_for_evaluation: 10`. `:67-86` suspends only when `anti_skill_id` matches, status is `Admitted`, `TP + FP >= min_samples`, and `FP * q > (TP + FP) * p` on `BigUint`. The comment states this is `FP/(TP+FP)`, not `FP/(FP+TN)`.
  - `experiments/pfp/operads/domain/operad/treg.py:1-9` and `:93-108`: default `Fraction(2, 5)` and `min_suppressions` 3. `:149-154` downgrades when `toxicity > tau` after that floor. Toxicity at `:152` is false-positive count over suppressed count.
  - `experiments/pfp/eis/domain/treg.py:101` and `:194`: default `Fraction(1, 5)`. `:256-263` synthesizes a regulatory record when `toxicity_index >= tau`. `:221-222` sets that index to signal-1-only count over trigger count.
  - `experiments/anomalon/003_oeeis/00_index.md:31` still labels Level 08 with threshold `40%`. `experiments/anomalon/002_oeop/levels/level_05_regulatory_treg_supervision_and_antibody_synthesis.md:49-54` sets `tau = 2/5` and sample floor 3.
- **Witness:** Three predicates. Rust: `FP/(TP+FP) > 1/10` after 10 samples, then `suspend`. Operad Python: false-positive/suppressed `> 2/5` after 3 suppressions, then `DIAGNOSTIC_ONLY`. EIS Python: signal-1-only/triggers `>= 1/5`, with no sample floor in `synthesize_treg`. A ratio of `1/10` can pass the Python cuts and fail the Rust cut, and the converse also holds for other fractions (for example `2/5` fails Rust and passes the operad strict test only when the count exceeds `2/5`).
- **Does not support:** That any one of these ratios is an error rate with true negatives. The Rust file states that TN is not supplied.
- **Winning cut:** One FDP policy, `1/10`, minimum 10 samples, `FP/(TP+FP)` only, as in `regulation.rs`. The other two defaults and the Level 08 `40%` line stay losing curriculum/code drift.

### B3-L05 — `14.30x` empty-output lexical pass

- **Category:** ScopeOverclaim
- **Source:** `experiments/pfp/pfp/infrastructure/yaml/prompts/templates/template_operad_compressed.yaml:23-64`.
- **Mechanism:** Stored totals are baseline `18162` and compressed `1270` input tokens over denominator 7. The file stores the display string `18162/1270 = 14.3007874016x` and `compressed_stored_lexical_pass_count: 7`. The scope text says the historical lexical classifier can accept empty text and that `pilot_008` records a zero-output seed arm with `passed=true`. `fresh_provider_replay` is false and `general_efficacy_established` is false.
- **Witness:** The same YAML block. The seven pilot JSON paths are cited inside the YAML; those JSON files were not opened here. A search under `code/rust` (`*.rs`) and `experiments/pfp` (`*.py`) found no symbol `LEXICAL_COMPRESSION_NOT_VERIFICATION`.
- **Does not support:** Semantic correctness, provider identity, or a grade computed from the decimal display. The exact stored ratio is the pair of integers `18162` and `1270`.
- **Winning cut:** Refuse promotion arguments that use this ratio or the `7/7` lexical flags as semantic verification. That refusal gate is `PROPOSED_NEW_ARTIFACT`.

### B3-L06 — `UNMEASURED_CURVATURE`

- **Category:** ScopeOverclaim
- **Source:** `experiments/pfp/pciv/use_cases/lamarckian_loop.py:93-117` and `:248-284`.
- **Mechanism:** `extract_cochain_from_ast` is typed `NoReturn`. It builds a dependency complex, calls `PROMPT_COCHAIN_COMPLEX_PROFILE.admit` on integer boundaries `d0` and `d1`, then raises `UnmeasuredCurvatureRefusal` with code `UNMEASURED_CURVATURE`. The exception sets `gamma2` and `xi` to `None` and `published` to false. It does not construct `CochainResidualV1`.
- **Witness:** Any `sources` dict that reaches the `raise`. A caller that needs `gamma2` and `xi` does not get them from this method.
- **Does not support:** A curvature triple, a phi1 publication, or a Lamarckian weight derived from AST text alone. `execute_loop` (`:140-154`) still requires the caller to pass a `CochainResidualV1`; that is a different input.
- **Winning cut:** Keep the refusal. An exact `gamma2`/`xi` solver Receipt wired into this method is `PROPOSED_NEW_ARTIFACT`. Filling those fields with `0/1` from the AST alone would be a separate losing shortcut and is not present in the lines opened.

### B3-L07 — Uncompiled Mathlib sketch

- **Category:** UncompiledOrFloatDefect
- **Sources:** `experiments/qm_reasoner/docs/quantum_reasoning_mathlib_sketch.lean:1-12`; `experiments/qm_reasoner/lean4/QuantumReasoning.lean:1-11`; `experiments/qm_reasoner/docs/README.md:12`; `experiments/qm_reasoner/evidence/qm_reasoner_verification_receipt.json:3-15`.
- **Mechanism:** Both Lean files `import Mathlib` (`PosDef`, `Spectrum`, `Trace`, `UnitaryGroup`, `Log.Basic`). Each header says the file has not been compiled. `QuantumReasoning.lean` says it is not a Lake target. A search of `experiments/qm_reasoner` found no `lakefile` and no `lean-toolchain`. The Receipt’s Lean command is only `QuantumReasoningCore.lean` under `leanprover/lean4:v4.33.0` with `-DwarningAsError=true`.
- **Witness:** The Receipt `lean.module` field names only `QuantumReasoningCore.lean`. The two Mathlib files are outside that command.
- **Does not support:** Density, entropy, fidelity, POVM, or Majorana statements written in those Mathlib files. `qr_finite.py:1-14` is a separate rational checker and does not compile the sketch.
- **Winning cut:** Keep `QuantumReasoningCore.lean` (`import Init`) as the compiled algebraic core. Do not cite the Mathlib files as a Lean Receipt.

### B3-L08 — `v_Q = 2` gate is a default parameter

- **Category:** ScopeOverclaim
- **Source:** `experiments/qm_reasoner/lean4/QuantumReasoning.lean:79-92` (same default in `docs/quantum_reasoning_mathlib_sketch.lean`, same structure; the opened copy of the guard is the `lean4` file).
- **Mechanism:** `TrajectoryTelemetry.criticalVelocity` defaults to the real literal `2.0`. `evaluateTrajectoryGuard` returns `triggerSocraticElenchus` when `qfiVelocity > criticalVelocity`, otherwise `nominal`. No derivation of the constant `2` appears in that definition. The identifier in source is `criticalVelocity`, not `v_Q`.
- **Witness:** The default field and the `if` in `evaluateTrajectoryGuard`. Changing the field changes the branch. The file is the uncompiled sketch in `B3-L07`.
- **Does not support:** A geometric speed, a Bures factor, or an authority effect. `qr_finite.py` has no this comparison.
- **Winning cut:** If a threshold remains, store it as an exact rational parameter on the Receipt, not as a derived constant. A compiled `import Init` form of this guard is `PROPOSED_NEW_ARTIFACT`.

### B3-L09 — Tautological `.none` theorem

- **Category:** TautologicalOrVacuousGate
- **Sources:** `experiments/qm_reasoner/lean4/QuantumReasoning.lean:290-317`; `experiments/qm_reasoner/docs/quantum_reasoning_mathlib_sketch.lean:310-317`; `experiments/qm_reasoner/lean4/QuantumReasoningCore.lean:190-210`; Receipt `:43` (`authority_two_constructor_boundary` axiom list `[]`).
- **Mechanism:** `executeSwarmBout` is typed to return `SwarmEnvelope _ .none`. `swarm_never_mints_authority` takes `hSwarm : eff = .none` and an unused `_out`, then rewrites and `decide`s `eff ≠ .kernelCertified`. The header at `QuantumReasoning.lean:4` says that hypothesis is the claim. `QuantumReasoningCore.lean` defines both `boutEnvelope` at `.none` and `certifiedEnvelope` at `.kernelCertified`, and `authority_two_constructor_boundary` records that the two tags differ while each payload is returned.
- **Witness:** The hypothesis `eff = .none` is the content of the inequality. `certifiedEnvelope` shows a second constructor at `.kernelCertified` in the Core file.
- **Does not support:** A firewall over every constructor that could be written. The Mathlib theorem was not in the Receipt’s Lean command (`B3-L07`).
- **Winning cut:** The two-constructor statement in `QuantumReasoningCore.lean`, not `swarm_never_mints_authority`.

### B3-L10 — `f64` leaks

- **Category:** UncompiledOrFloatDefect
- **Sources:**
  - `code/rust/protocol/operads/skill_garden.rs:18` (`max_candidate_fraction: f64`), `:61-66` (finite check on `0.0..=1.0`), `:159` (`span_us as f64 / DAY_US as f64`), `:171` (compare to `minimum_ledger_days as f64`), `:202-204` (`candidates.len() as f64 / roster.len() as f64` against the `f64` ceiling).
  - `code/rust/math/operad_theory/geometric/little_disks.rs:7-49`: `center: Vec<f64>`, `radius: f64`, `sqrt` of summed squares, and a `1e-9` slack in containment and disjointness.
  - `experiments/qm_reasoner/epic_oe_woland_rust_005_quantum_deliberation_and_density_geometry_plan.md:51-57`: planned `von_neumann_entropy -> f64`, `fidelity -> f64`, and `Complex<f64>`. That file is a plan. `qr_finite.py` uses `fractions.Fraction` and did not match `float` or `f64`.
- **Witness:** Nomination and disk geometry in the two Rust files compare binary floats. Those values are not `Fraction` and not integer microseconds. A non-finite `max_candidate_fraction` is refused, which does not make a finite `f64` ratio an exact grade.
- **Does not support:** Using `span_days`, the candidate fraction, disk `1e-9` slack, or the planned entropy/fidelity `f64` methods as hashes, prices, ranks, or grades.
- **Winning cut:** Integer microseconds and exact rational cross-multiplication for the skill-garden gate are not in the lines opened (`PROPOSED_NEW_ARTIFACT` relative to `skill_garden.rs`). Little-disk `f64` stays off canonical grading. The qm plan’s `f64` methods stay out of the finite checker.

## Claim hygiene

1. **What this supports:** On the opened lines, the legacy Signal-2 lockdown, the `handle_decide` scalar hold, the split anti-skill stores, the three Treg predicates, the stored `18162`/`1270` lexical summary with an empty-output pass note, the `UNMEASURED_CURVATURE` raise, the uncompiled Mathlib files, the default `criticalVelocity` `2.0`, the tautological `.none` theorem, and the `f64` uses above are on disk. `QuantumReasoningCore.lean` is the module named by the qm Receipt.
2. **What it does not support:** That any losing branch was executed in this pass, that a resolver ignores anti-ops, that the absent `.agents/antibodies/` tree still has 51 entries, that `18162/1270` is a semantic score, or that this note changes authority. `AuthorityEffect` stays `None`.
3. **Narrowest defensible claim:** These ten items lose as architecture or scope conflicts against the OEEIS conjunction gate, `TregSupervisor` FDP `1/10`, exact integer token counts, the curvature refusal, and the compiled Core Lean two-constructor boundary.
4. **Next test:** A zero-mock check that Signal 2 alone stays diagnostic, that `DecideInput` cannot hold on a score without an independence witness, that one registry is read by both screen and compose, that Treg compares `FP/(TP+FP)` with `1/10` after 10 samples, and that skill-garden nomination rejects an `f64` ratio. Those checks are not in this file.

`PROPOSED_NEW_ARTIFACT` marks a cut that was not found as landed code in the lines opened: a decide wire with observer identity, one anti-skill store, a lexical-compression refusal symbol, an AST-to-curvature solver, a compiled `criticalVelocity` guard, and an exact skill-garden fraction.
