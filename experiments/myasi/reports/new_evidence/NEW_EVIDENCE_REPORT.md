# New Evidence, Adaptive Indistinguishability, and Experimental Apartness

`AuthorityEffect: None`. Standalone experimental formalization under `experiments/myasi/reports/new_evidence/`. Nothing in this folder has landed in `dag/`, root `lean4/`, or `code/rust/`.

- **Lean 4.33.0 formalization (Init-only, zero `sorry`, zero `admit`):** [`NewEvidence.lean`](NewEvidence.lean)
- **Lean compile & `#print axioms` receipt:** [`new_evidence_lean_compile.txt`](new_evidence_lean_compile.txt)
- **Independent finite deterministic checker:** [`bisim_checker.py`](bisim_checker.py) · [`test_bisim_checker.py`](test_bisim_checker.py) · [`bisim_checker_results.json`](bisim_checker_results.json)
- **Apartness reference inspected:** `fm/lean/Apartness.lean` (maintained counterpart of `fm/lean/U1/19L57G1/Derivation/Apartness.lean`).

---

## 1. What fixed-evidence postprocessing establishes — and where it stops

Given `E : C -> R` and `E x = E y`, every function `p : R -> O` satisfies `p (E x) = p (E y)` (`fixed_evidence_postprocessing`, 0 axioms). Class R (`id`) and every fixed instance of Class Q (`fun e => g q e`) are special cases of Class P (`classR_is_classP`, `classQ_fixed_is_classP`, 0 axioms).

That theorem says **only** that postprocessing a fixed report cannot separate candidates that share that report. It does **not** show that an actor who interacts with the encountered situation cannot obtain separating evidence. Defining "permitted intervention" to mean "observation is already a function of `E`" excludes experimental interaction by definition.

## 2. Separating action selection from experimental response

In [`NewEvidence.lean`](NewEvidence.lean) Section 2, `LampConfig` has two fields: `wired : Bool` (the task target) and `paint : Bool` (irrelevant candidate variation).

- All four configurations yield the same initial report `lampInit c = ()` (`lamp_equal_initial_reports`).
- Any evidence-dependent policy `lampPolicy : Unit -> LampAction` chooses the exact same action (`pressButton`) on all four configurations (`lamp_same_policy_action`).
- The experimental response `lampObs c .pressButton = c.wired` depends on the encountered configuration, so wired and unwired lamps produce unequal observations (`lamp_different_observations`, 0 axioms).
- The target `wired` is unrecoverable from `lampInit` alone (`lamp_target_unrecoverable_initially`, 0 axioms), becomes constructively recoverable from the retained report `(lampInit c, lampObs c (lampPolicy (lampInit c)))` (`lamp_target_recoverable_after_press`, 0 axioms), while distinct configurations `{wired := true, paint := false}` and `{wired := true, paint := true}` keep identical retained reports (`lamp_identity_still_unresolved`, 0 axioms).

## 3. Evidence refinement and target recovery

For a report map `E : C -> R` and target `f : C -> A`, let `FibreConstant E f := ∀ x y, E x = E y → f x = f y`.

Three decoder formulations expose the exact logical dependencies:

1. **Quotient decoder (`quotient_decoder_iff`, `quotient_decoder_unique`):** Constructive existence (`Quot.sound` only, no `Classical.choice`) and uniqueness (0 axioms) on `FibreQuot E := Quot (fun x y => E x = E y)`.
2. **Section-backed realized-report decoder (`section_backed_decoder_iff`):** Zero axioms when an explicit preimage witness `sec : (r : R) → (∃ c, E c = r) → C` is supplied.
3. **Total decoder on all of `R` (`total_decoder_iff`):** Explicitly requires `[Inhabited A]` (default value on unrealized reports) and uses `[propext, Classical.choice, Quot.sound]` to choose a preimage from `∃ c, E c = r`.

For the retained report `retain E q c := (E c, q c)`:

- `retain E q x = retain E q y → E x = E y` (`retain_eq_implies_base_eq`, 0 axioms).
- On any `E`-unresolved pair (`E x = E y`), `retain E q x ≠ retain E q y ↔ q x ≠ q y` (`retain_separates_unresolved_iff`, 0 axioms).
- `FibreConstant (retain E q) f ↔ ∀ x y, E x = E y → q x = q y → f x = f y` (`retain_recovery_constructive_iff`, 0 axioms), and with `[DecidableEq A]`, `↔ ∀ x y, E x = E y → f x ≠ f y → q x ≠ q y` (`retain_recovery_iff`, 0 axioms).
- `refinement_resolves_one_leaves_another` (0 axioms) witnesses that adjoining `q` can resolve one target while leaving a second target obstructed.
- `target_change_does_not_solve_original` (0 axioms) witnesses that making a different target `g` recoverable from `E` does not resolve `f`.

## 4. The exact surviving limitation: adaptive invariant preservation

When an actor interacts adaptively with a deterministic transition system `AdaptiveSystem S A O I` (`init`, `avail`, `obs`, `step`) — including state-changing actions such as building an instrument or recruiting a witness — what survives from fixed-evidence invariance is **bisimulation-style invariant preservation**, not a blanket ban on new evidence.

Let `R : S → S → Prop` satisfy `InvariantRel sys R`:

1. `init_eq`: `R s t → sys.init s = sys.init t`
2. `avail_iff`: `R s t → (sys.avail s a ↔ sys.avail t a)`
3. `obs_eq`: `R s t → sys.avail s a → sys.obs s a = sys.obs t a`
4. `step_pres`: `R s t → sys.avail s a → R (sys.step s a) (sys.step t a)`

Then for any adaptive policy `π : I → Transcript A O → A` (choosing each action purely from initial evidence and retained history) and any finite bookkeeping step count `n : Nat` (proof bookkeeping for finite transcripts, not a claim of a global universe clock):

- **`adaptive_transcript_invariance` (0 axioms):** If `R s t` and `π` is admissible from `s` for `n` steps, then `π` is admissible from `t` for `n` steps, `runTranscript sys π s n = runTranscript sys π t n`, and `R (runState sys π s n) (runState sys π t n)`.
- **`adaptive_target_unrecoverable` (0 axioms):** If in addition `target s ≠ target t`, no transcript-based decoder can recover `target` on both `s` and `t` after any admissible finite adaptive interaction.
- **`symmetry_gives_invariant` (0 axioms):** Any configuration symmetry `σ : S → S` commuting with `init`, `avail`, `obs`, and `step` induces an `InvariantRel` via `t = σ s`.

Importantly, an informative experiment is **not** declared impermissible solely because it separates candidates; instead, if a real available action separates `R`-related states, it **refutes** `InvariantRel sys R`.

## 5. Nonseparating new evidence with instrument building — and its breaking extension

In `probeSystem` on `ProbeState := (b : Bool, r : Bool, hasMeter : Bool)`:

- Initial evidence is constant (`probe_init_constant`).
- `buildMeter` sets `hasMeter := true` and unlocks `readR`, which returns `some s.r`.
- `readR` is **not** a function of initial evidence (`probe_readR_not_function_of_init`, 0 axioms).
- The 2-step adaptive policy `[buildMeter, readR]` recovers `r` on every state (`probe_recovers_r_adaptively`, `[propext]`).
- Yet `flipB (b, r, m) := (!b, r, m)` is a verified `SystemSymmetry` (`flipB_is_symmetry`, `flipB_invariant`, 0 axioms), so the target bit `b` remains unrecoverable under every admissible adaptive policy of any finite length (`probe_b_unrecoverable_adaptively`, `[propext]`).

Adding one coupled action `coupleMeter` (returning `some (xor s.b s.r)` once `hasMeter = true`) breaks the `obs_eq` hypothesis of `InvariantRel` (`coupleMeter_breaks_obs_eq`, 0 axioms), and the 3-step policy `[buildMeter, readR, coupleMeter]` recovers `b` on every state (`coupled_recovers_b_adaptively`, `[propext]`).

The independent finite checker [`bisim_checker.py`](bisim_checker.py) reproduces all four cases via BFS pair exploration and independent invariant/symmetry auditing (`bisim_checker_results.json`, 5/5 tests pass in `test_bisim_checker.py`).

## 6. Connection to `fm/lean/Apartness.lean`

`fm/lean/Apartness.lean` defines `IsApart r` (irreflexive, symmetric, cotransitive) and `Indist r x y := ¬ r x y`. Treating that file as a candidate formalization rather than an oracle for interpretation, [`NewEvidence.lean`](NewEvidence.lean) Section 6 establishes:

1. **`IsApart` alone does not supply a positive witness:** `empty_isApart` (0 axioms) shows `fun _ _ => False` satisfies all three laws on any carrier.
2. **Experimental apartness earns `IsApart` from total tests with decidable output equality:** For `Exp : I → X → Y` with `[DecidableEq Y]`, `ExpApart Exp x y := ∃ i, Exp i x ≠ Exp i y` satisfies `IsApart` constructively by reusing the separating experiment `i` on the third point `z` (`expApart_isApart`, 0 axioms). Here `Indist (ExpApart Exp) x y` is equivalent to `∀ i, Exp i x = Exp i y` (`expIndist_iff_all_equal`, 0 axioms) — proved non-apartness across the specified family `Exp`, distinct from candidate identity `x = y` and distinct from "no witness yet recorded."
3. **Incomplete witness ledgers break cotransitivity:** For `partialTest : Fin 3 → Option Bool` returning `some false`, `some true`, `none`, recorded separation `RecordedApart` is irreflexive and symmetric, yet `RecordedApart 0 1` holds while neither `RecordedApart 0 2` nor `RecordedApart 2 1` holds (`recordedApart_not_cotrans`, `recordedIndist_not_trans`, `[propext]`). Thus `Indist` on an incomplete witness ledger is not transitive.
4. **Rigid oriented-witness uniqueness does not generalize beyond `Bool`:** `Apartness.oriented_preserver_unique` holds on `Bool` only because `Bool` has no elements outside `{false, true}`. On `Fin 4` with oriented witness `D4 0 1`, swapping `2` and `3` preserves `D4 0 1` while differing from `id` (`oriented_preserver_not_unique_on_fin4`, `[propext]`).

## 7. Summary of claim boundaries

- **Supports:** Conditional invariance of finite adaptive transcripts under any relation satisfying the four `InvariantRel` obligations; exact separation between postprocessing invariance, experimental separation, nonseparating new evidence, and experimental vs. partial-ledger apartness.
- **Does not support:** Any universal claim that real physical or institutional actors cannot build a coupling instrument, nor any claim that `NewEvidence.lean` has landed in `dag/` or `fm/lean/`.
- **Narrowest defensible claim:** Under deterministic transitions and policies depending only on initial evidence and retained transcript, an `InvariantRel`-related pair produces equal finite transcripts; breaking `obs_eq` (or `avail_iff` / `init_eq`) is necessary to separate them.
- **Next test needed:** Extending the adaptive model to stochastic/nondeterministic channels or bounded-memory transcripts if later slices require them.
