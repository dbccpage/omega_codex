# Omega First-Principles Review: Mathematical Core

> [!NOTE]
> **2026-07-16 path note:** this review is dated. References to the old
> `9999_Q` published path should be resolved against the current
> `general_theory_of_obstruction_calculus/papers/coda_q/` anchor before reuse.

## Executive Verdict

The repo contains a defensible finite mathematical kernel:

`difference -> zero relation -> quotient/residual -> invariant factorization -> Phi/Gamma classifier -> terminal status -> authority firewall`.

That kernel is real in Lean/Rust at finite scope. The project becomes unsupported when it promotes this kernel to broad claims about physics, general AI, self-improving problem solving, or continuum regimes without a declared packet, verifier, replay, and terminalizer.

## Claim Inventory

| ID | Claim | Type | Source file | Evidence | Required witness | Current status |
|---|---|---|---|---|---|---|
| MATH-001 | Primitive difference can be represented by `delta`, `Zero`, and zero-equivalence laws. | definition | `omega_engine/lean4/002_finite_obstruction_calculus/000_primitive_axiomatics/OmegaCosmology/Primitives/PrimitiveDifference.lean` | `structure PrimitiveDifference` has `delta`, `Zero`, reflexive/symmetric/transitive laws at lines 13-18. | Lean build of `PrimitiveAxiomatics`. | SUPPORTED |
| MATH-002 | Zero-related objects form a quotient/residual type. | theorem/definition | `omega_engine/lean4/002_finite_obstruction_calculus/000_primitive_axiomatics/OmegaCosmology/Primitives/PrimitiveDifference.lean` | `ZeroRel`, `zeroSetoid`, `ResidualQuotient`, `classOf` at lines 24-53. | Lean build and axiom print if publishing. | SUPPORTED |
| MATH-003 | A readout factors through the residual quotient iff it is invariant on zero-related inputs. | theorem | `omega_engine/lean4/002_finite_obstruction_calculus/000_primitive_axiomatics/OmegaCosmology/Primitives/PrimitiveDifference.lean` | `invariantFactor_exists_iff_invariantCongruent` at lines 341-351. | Lean build. | SUPPORTED |
| MATH-004 | If zero-related inputs have different readouts, no quotient factorization exists. | theorem | `omega_engine/lean4/002_finite_obstruction_calculus/000_primitive_axiomatics/OmegaCosmology/Primitives/PrimitiveDifference.lean` | `invariantFactor_no_factor_of_zeroRel_ne` at lines 361-365. | Lean build. | SUPPORTED |
| MATH-005 | Raw `Phi`/`Gamma` invariants descend only when congruent. | theorem/definition | `omega_engine/lean4/006_ai_evaluation/006_local_green_global_red_iii_epk_generalized/OmegaCosmology/Primitives/PrimitiveObstructionPipeline.lean` | `phiQuot`, `gammaQuot`, and noncongruence blockers at lines 18-32 and 140-168. | Lean build. | SUPPORTED |
| MATH-006 | Finite terminalization has three core classes: exact repair, stabilized survivor, open obstruction. | theorem/implementation claim | `omega_engine/lean4/006_ai_evaluation/006_local_green_global_red_iii_epk_generalized/OmegaCosmology/Primitives/PrimitiveObstructionPipeline.lean`, `omega_engine/crates/omega_functional/src/trichotomy.rs` | Lean exact/stabilized/open iff theorems at lines 78-138; Rust enum at `omega_engine/crates/omega_functional/src/trichotomy.rs:14-22`. | Lean build plus Rust tests. | IMPLEMENTED |
| MATH-007 | Exact finite trichotomy must use exact rational evidence; floating values are diagnostic-only. | implementation claim | `omega_engine/crates/omega_functional/src/trichotomy.rs` | File comment and `classify_exact` at lines 1-5 and 60-81. | Rust tests. | IMPLEMENTED |
| MATH-008 | Authority is not created by naming a terminal; it requires terminal, descent witness, replay hash, and `IsAuth`. | theorem/implementation claim | `omega_engine/crates/omega_types/src/authority.rs` | Authority firewall docs at lines 1-33; sealed witness and authority at lines 75-126 and 159-193; F13 bridge at 517-540. | Rust tests plus verifier-soundness evidence outside `omega_types`. | PARTIALLY_IMPLEMENTED |
| MATH-009 | EPK residual ledgers are diagnostic and never authority. | implementation claim | `omega_engine/crates/omega_epk/src/ledger.rs` | Always `AuthorityEffect::None` and `Outcome::Refused(Residual)` at lines 75-88; tests at 155-175. | Rust tests. | IMPLEMENTED |
| MATH-010 | Local validator success does not imply global composed success. | theorem/application claim | `omega_engine/research/published/004_local_green_global_red_i_evaluated_path_kernels_for_composed_agent_reliability/004_local_green_global_red_i_evaluated_path_kernels_for_composed_agent_reliability.md`, `omega_engine/research/published/004_local_green_global_red_i_evaluated_path_kernels_for_composed_agent_reliability/004_local_green_global_red_i_evaluated_path_kernels_claim_ledger.md` | Main claim at paper lines 10-20; claim ledger A1 at lines 26-27; Rust pointer at paper lines 1071-1073. | Lean/Rust EPK tests and benchmark traces for empirical claims. | CONDITIONALLY_SUPPORTED |
| MATH-011 | Self-revising discovery should target local terminalization, not global convergence. | theorem/application claim | `omega_engine/research/published/003_regime_convergence_in_self_revising_discovery_systems_a_finite_obstruction_calculus_formulation/003_regime_convergence_in_self_revising_discovery_systems_a_finite_obstruction_calculus_formulation.md` | Nonclaim at lines 15-20; local terminalization target at lines 47-53; theorem caveat at lines 115-120. | Finite rational carrier, total terminalizer, bounded budget, positive operation cost. | CONDITIONALLY_SUPPORTED |
| MATH-012 | A gate/verifier signal alone is not a terminal status certificate. | theorem/application claim | `omega_engine/research/published/003_regime_convergence_in_self_revising_discovery_systems_a_finite_obstruction_calculus_formulation/003_regime_convergence_claim_ledger.md` | C12/C13 at lines 50-53; D6 at lines 93-95. | Lean build of referenced modules. | SUPPORTED / NEEDS_CURRENT_BUILD |
| MATH-013 | Q/frontier statuses are not authority terminals. | theorem/scope fence | `omega_engine/lean4/Paper_Q/StatusFirewall.lean`, `omega_engine/research/published/9999_Q/v1.0_preprint.md` | Lean disjoint constructors at lines 3-13 and 44-70; Q preprint says no authority constructor at lines 21-45 and 171-195. | Lean build of `Paper_Q`. | SUPPORTED |
| MATH-014 | Continuum existence does not create authority. | scope theorem / positioning | `omega_engine/research/published/006_shadows_of_infinity_and_large_language_models/006_shadows_of_infinity_and_large_language_models.md` | Finite shadows carry authority, continuum existence does not at lines 31-35; authority requires finite descent at lines 218-237. | Declared finite-shadow packet system and build of PaperAF006. | CONDITIONALLY_SUPPORTED |
| MATH-015 | Q-continuum is a quarantine/frontier protocol, not a solved higher-continuum regime. | definition/scope fence | `omega_engine/research/published/9999_Q/v1.0_preprint.md` | `claim_discipline` and status at lines 13-21; Q may generate probes/residuals but not authority at lines 171-195. | None beyond respecting scope. | SUPPORTED AS SCOPE / SPECULATIVE AS REGIME |
| MATH-016 | A finite Meron/FSP scaffold proves a general fermion sign problem solution. | theorem claim | `omega_engine/research/published/005_the_problem_of_the_fermion_sign/unified_fsp_prompt.md` | Prompt and docs repeatedly forbid solved claims without terminalization; FSP prompt says do not claim solved unless terminalized at lines 863-871. | Parameterized theorem or exact no-go terminalizer. | UNSUPPORTED |
| MATH-017 | Product sweep `Certificate` is mathematical authority. | product claim | `omega_engine/crates/omega_sweep_kernel/src/terminalize.rs` | The file explicitly says the stamp is product-internal evidence-only, not an Omega Certificate artifact at lines 19-20. | Would require authority bridge with `CertifiedAuthority`. | REFUTED |
| MATH-018 | General self-improving problem solving is implemented. | product/theory claim | whole repo | Pieces exist, but no evidence of an end-to-end ledger retrieval -> improved policy -> replayed improvement theorem. | Controlled experiments and replayable improvement metric. | UNSUPPORTED |

## The Minimal Viable Mathematical Kernel

### Types

- `Carrier` or relata type `A`.
- `Difference` codomain `D`.
- `Zero : D -> Prop`.
- `ResidualQuotient = A / ZeroRel`.
- `Invariant : A -> R`, where `R` is a finite or declared codomain.
- `ObstructionStatus = ExactRepair | StabilizedSurvivor | OpenObstruction`.
- `Witness`, including exact numeric witnesses, dual witnesses, replay witnesses, and authority witnesses.
- `TerminalStatus`, separated into diagnostic terminals, refusal terminals, and authority terminals.
- `LedgerRow`, carrying claim, packet, evidence, terminal, residual, and authority ceiling.

### Operations

- `delta(x,y)`.
- `zeroRel(x,y) := Zero(delta(x,y))`.
- `classOf(x)`.
- `factor(phi)` only under invariant congruence.
- `phiQuot`, `gammaQuot`.
- `terminalize(Phi, Gamma)`.
- `writeLedger(row)`.
- `certify(outcome, witness, isAuth)`.

### Laws

- Zero relation is reflexive, symmetric, transitive.
- Quotient factorization exists iff readout is invariant on zero-related inputs.
- Non-invariance blocks quotient descent.
- `Phi = 0` implies exact repair in the finite trichotomy.
- `Phi > 0, Gamma = 0` implies closed/stabilized survivor.
- `Phi > 0, Gamma > 0` implies open obstruction.
- Diagnostics and residuals do not create authority.
- Authority requires a terminal path plus replay/witness/admissibility evidence.

### Invariants

- `classOf` respects `ZeroRel`.
- Raw invariants must be congruent before descent.
- Terminal status cannot be upgraded by naming or copying a label.
- Product-level stamps must not be confused with authority terminals.
- Generated registries are evidence only when current and tied to their generator.

### Descent Rules

1. Declare carrier and zero relation.
2. Extract structured difference.
3. Test quotient congruence.
4. Compute finite residual class.
5. Compute exact or declared `Phi/Gamma`.
6. Terminalize.
7. Refuse or ledger gaps when evidence is missing.
8. Certify only through the authority firewall.

### Obstruction Classes

- Non-invariant readout.
- Missing carrier/zero relation.
- Missing repair image.
- Nonzero residual.
- Closure failure.
- Missing terminalizer.
- Replay mismatch.
- Numeric undecidability.
- Authority-laundering attempt.
- Continuum promotion without finite-shadow packet.

### Terminal Statuses

Core mathematical:

- `ExactRepair`
- `StabilizedSurvivor`
- `OpenObstruction`

Product/pipeline:

- `Refusal`
- `OracleNeeded`
- `ProofObligation`
- `Killed`
- `SurvivedWithinDeclaredScope`

Authority:

- `ExactRuleDerived`
- `UniqueOutputDerived`

Q/frontier:

- `toy_descent`
- `partial_descent`
- `representation_only`
- `obstruction_found`
- `no_known_lift`
- `survivor`
- `refuted`
- `do_not_publish_as_claim`

## Smallest Formal Kernel Needed For The Whole Project To Work

The project can be coherent if the following small kernel is treated as central and everything else is an application:

```text
PrimitiveDifference(A,D)
  -> ZeroRel equivalence
  -> ResidualQuotient
  -> Invariant factorization gate
  -> finite Phi/Gamma or declared terminalizer
  -> typed terminal status
  -> ledger row
  -> optional authority bridge, only with replay witness and IsAuth
```

The kernel does not need quantum mechanics, continuum ontology, or general AI. Those can be application layers only after they supply declared packets.

## Mathematical Gaps

1. Carrier-free primitive difference is not achieved; current Lean still starts from a type of relata.
2. The finite kernel is strong, but domain instantiations require separate carrier/repair/terminalizer packets.
3. Norms and metrics are not primitive; they require declared observer/gauge choices.
4. Self-improvement is not a theorem until a future-run improvement metric and ledger-reuse algorithm are formalized.
5. Q-continuum is coherent as quarantine, not as an authority-producing continuum theory.
6. Product certificate vocabulary can accidentally violate the authority firewall.
