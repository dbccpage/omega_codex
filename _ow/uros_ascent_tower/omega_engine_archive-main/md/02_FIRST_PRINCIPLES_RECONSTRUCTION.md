# Omega First-Principles Reconstruction

> [!NOTE]
> **2026-07-16 path note:** this review is dated. References to the old
> `9999_Q` published path should be resolved against the current
> `general_theory_of_obstruction_calculus/papers/coda_q/` anchor before reuse.

Goal: start only from primitive difference and reconstruct the weakest coherent mathematical and computational system supported by this repository.

## 1. Primitive: Difference

Intuitive definition: a difference is a witnessed failure of identity, indistinguishability, or compatibility between two presentations.

Formal-ish definition: choose a type of relata `A`, a type of differences `D`, a map `delta : A -> A -> D`, and a predicate `Zero : D -> Prop` saying when a difference is treated as null.

Computational representation: Lean has exactly this shape in `PrimitiveDifference`: `delta`, `Zero`, and reflexive/symmetric/transitive laws for zero-difference (`omega_engine/lean4/002_finite_obstruction_calculus/000_primitive_axiomatics/OmegaCosmology/Primitives/PrimitiveDifference.lean:13-18`).

Evidence: `ZeroRel`, `zeroSetoid`, `ResidualQuotient`, and `classOf` are defined at `PrimitiveDifference.lean:24-53`.

Gap: this is not literally carrier-free. The Lean primitive still quantifies over a type `A`; it removes graph incidence and rich structure, not all presupposed relata.

## 2. Minimal Objects Needed

Intuitive definition: objects are the things between which differences are observed.

Formal-ish definition: an object is an element of the chosen carrier type `A`, not yet a graph, geometry, physical state, or ontology.

Computational representation: `PrimitiveDifference (alpha) (beta)` is parameterized over the relata type `alpha` (`PrimitiveDifference.lean:13`).

Evidence: `classOf` maps an object into its residual class (`PrimitiveDifference.lean:52-53`).

Gap: if the project claims origin-level ontology, it must explain why the chosen type `A` is available before structure. Current code supports "carrier-reduced", not "carrier-free".

## 3. Minimal Relations Needed

Intuitive definition: the first relation is "zero difference".

Formal-ish definition: `x ~ y` iff `Zero(delta x y)`. The laws required are equivalence laws.

Computational representation: `ZeroRel`, `zeroRel_refl`, `zeroRel_symm`, `zeroRel_trans`, and `zeroSetoid` (`PrimitiveDifference.lean:24-47`).

Evidence: this relation gives the quotient used everywhere else.

Gap: domain-specific equivalence choices are not automatic. Every application must declare the `Zero` predicate honestly.

## 4. Claim As Structured Difference

Intuitive definition: a claim is not a sentence alone; it is a proposed identification or transition whose differences must be made explicit.

Formal-ish definition: a claim becomes a tuple `(carrier, delta, zero relation, evidence fields, terminalizer)` or a packet row.

Computational representation: prompt packets hash raw input into shape IDs (`omega_engine/crates/omega_prompt_packets/src/core.rs:52-80`), and the business-plan analyzer builds an obstruction packet with carrier, C0, C1, Q1, Gamma_2, Phi_1, and terminal rows (`omega_engine/crates/omega_business_plan_analyzer/src/lib.rs:7-15`).

Evidence: Paper 000's ledger defines the Primitive Difference Contract as typed local comparison under declared carrier, orientation/comparison, codomain/stalk, repair class, closure witness, observer gauge, and terminalizer boundary (`000_primitive_axiomatics_claim_ledger.md:37-39`).

Gap: the code does not yet provide a universal semantic parser from arbitrary claims to the full mathematical tuple. It has packet shapes and domain analyzers.

## 5. Witness As Difference-Reducer

Intuitive definition: a witness is evidence that a difference vanishes, survives, obstructs, or is refused under declared rules.

Formal-ish definition: a witness is data accepted by a verifier for a terminal statement, such as `Phi_1 = 0`, a dual separator, a replay hash, or a valid `IsAuth` token.

Computational representation: Rust `DescentWitness` binds an authority terminal, descent reference, and nonempty replay hash (`omega_engine/crates/omega_types/src/authority.rs:75-126`). Exact trichotomy uses verified exact `Phi_1` and `Gamma_2` evidence (`omega_engine/crates/omega_functional/src/trichotomy.rs:60-81`).

Evidence: `CertifiedAuthority` requires both `DescentWitness` and `IsAuth` (`authority.rs:159-193`).

Gap: `omega_types` explicitly does not prove the replay hash corresponds to genuine recomputation (`authority.rs:25-33`). That semantic burden belongs to replay/verification callers.

## 6. Obstruction As Failed Descent

Intuitive definition: an obstruction is the reason a difference cannot be erased by allowed repair or cannot descend through a quotient.

Formal-ish definition: obstruction appears when a readout is not invariant on zero-related inputs, or when residual class remains nonzero under allowed repair.

Computational representation: `invariantFactor_no_factor_of_zeroRel_ne` proves no quotient factor exists when zero-related inputs have different readouts (`PrimitiveDifference.lean:361-365`). The trichotomy statuses are `ExactRepair`, `StabilizedSurvivor`, `OpenObstruction` (`trichotomy.rs:14-22`).

Evidence: `PrimitiveObstructionPipeline` terminalizes exact/stabilized/open cases by `phiRaw` and `gammaRaw` values (`PrimitiveObstructionPipeline.lean:78-138`).

Gap: not every error is an obstruction in the mathematical sense. Parser failures, product copy issues, and missing tests are engineering defects unless bound to the formal pipeline.

## 7. Residual As Typed Unresolved Difference

Intuitive definition: a residual is the remaining difference after allowed zeroing or repair.

Formal-ish definition: residuals inhabit `A / ZeroRel`, or a downstream quotient such as `Q^1 = C^1 / im(d0)`.

Computational representation: Lean `ResidualQuotient` is `Quotient (zeroSetoid P)` (`PrimitiveDifference.lean:49-53`). EPK has `EpkResidualLedger` with residual risk fields and obstruction status (`omega_engine/crates/omega_epk/src/ledger.rs:38-55`).

Evidence: EPK residuals always map to `Outcome::Refused(Residual)`, not authority (`ledger.rs:81-88`).

Gap: multiple residual meanings coexist: primitive quotient residual, homological `Q^1`, EPK kernel residual, product residual. The repo often handles this with comments, but public docs must avoid collapsing them.

## 8. Finite Descent As Bounded Obstruction Reduction

Intuitive definition: finite descent is a bounded attempt to reduce a claim to checkable finite evidence.

Formal-ish definition: a descent path is a finite sequence of transformations or verifications ending in a terminal status, refusal, or residual.

Computational representation: exact Rust trichotomy consumes finite rational evidence (`trichotomy.rs:1-5`, `60-81`). `omega_sweep_kernel` terminalizes a row by strict validation, gate verdict, witness presence, and host-level author/gate separation (`terminalize.rs:8-15`, `128-236`).

Evidence: Paper 000 fences the finite degree-1 core and says no authority comes from `Phi_1/Gamma_2/R_cl` alone (`000_primitive_axiomatics_claim_ledger.md:32-39`).

Gap: broad "general problem solving" finite descent is not implemented. Domain-specific finite descents exist.

## 9. Terminalization As End-State Classification

Intuitive definition: terminalization classifies what the declared evidence supports at the end of descent.

Formal-ish definition: a terminalizer maps evidence into a finite status set, such as exact repair, stabilized survivor, open obstruction, refusal, proof obligation, or product-specific certificate.

Computational representation: Lean `terminalizeRawClass` maps raw invariants to `ObstructionStatus` (`PrimitiveObstructionPipeline.lean:45-54`). Rust `classify_exact` maps verified exact `Phi_1/Gamma_2` to `ObstructionStatus` (`trichotomy.rs:64-81`). Sweep terminalization maps gated rows to product lanes (`terminalize.rs:227-236`).

Evidence: Q statuses are explicitly not authority terminals (`omega_engine/lean4/Paper_Q/StatusFirewall.lean:3-13`, `44-70`).

Gap: terminal status vocabularies are plural. A product-internal `Certificate` is not identical to mathematical authority.

## 10. Ledger As Memory Of Descent

Intuitive definition: a ledger records claim, evidence, obstruction, terminal status, and remaining obligation.

Formal-ish definition: a ledger row is an appendable/replayable record of a descent episode with enough provenance to audit later.

Computational representation: encyclopedia generated ledgers are canonical paper views (`omega_engine/research/encyclopedia/readme.md:105-119`). EPK residual ledgers store residual risk and obstruction status (`ledger.rs:38-55`).

Evidence: the encyclopedia charter treats generated per-paper ledgers as views of ENC entries, not independent authorities (`readme.md:105-119`).

Gap: ledger persistence does not by itself imply learning. The self-improvement loop must show retrieval, policy change, and measured improvement.

## 11. Repair As Transformation Of Obstruction State

Intuitive definition: repair is an admissible transformation that moves a residual toward zero, a stable survivor, or a narrower typed refusal.

Formal-ish definition: repair is a map or witness whose image lies in the allowed repair image; exact repair means obstruction mass vanishes under declared conditions.

Computational representation: exact repair is one status in the Lean/Rust trichotomy (`PrimitiveObstructionPipeline.lean:78-95`; `trichotomy.rs:16-22`). Product analyzers have Meta repair candidates, but describe them as diagnostic/product packet classifiers (`omega_business_plan_analyzer/src/lib.rs:17-29`).

Evidence: `omega_certifiers` and `omega_functional` enforce that only exact rational evidence can support exact trichotomy, while floating values are diagnostic-only (`trichotomy.rs:1-5`).

Gap: repair synthesis is domain-specific and incomplete. The system can classify and propose; it does not generally synthesize a valid repair theorem.

## 12. Authority As Verified Terminalization Path

Intuitive definition: authority is not confidence, narrative strength, or a clean local reading. It is a certified terminal path under declared rules.

Formal-ish definition: authority requires an authority terminal, finite descent witness, replay hash, and `IsAuth` predicate.

Computational representation: Rust `CertifiedAuthority` is sealed and only constructed via `certify` (`authority.rs:159-193`). `authority_from_outcome_f13` returns authority only for terminal outcomes with witness and `IsAuth` (`authority.rs:517-540`).

Evidence: EPK explicitly constructs no authority even for clean readings (`omega_epk/src/ledger.rs:13-22`, `75-88`).

Gap: verifier soundness is external. The system locates the trust base; it does not eliminate it.

## 13. Self-Improvement As Reuse Of Obstruction Ledgers

Intuitive definition: self-improvement means future attempts perform better because previous obstruction ledgers changed decomposition, retrieval, repair selection, or terminalization policy.

Formal-ish definition: let run `n+1` use ledger entries from runs `<= n`; improvement requires a metric such as fewer false terminals, fewer unresolved obligations, lower replay mismatch, or more exact repairs under the same task distribution.

Computational representation: pieces exist: ledgers, prompt packet IDs, EPK residuals, sweep terminalization, business-plan packets.

Evidence: `omega_prompt_packets` creates stable IDs without raw text (`core.rs:1-8`, `52-80`); EPK records residual risk (`ledger.rs:38-55`).

Gap: I found no implemented closed loop proving that stored ledgers improve future solving. This is currently PARTIALLY_IMPLEMENTED at best, and UNSUPPORTED as a general self-improving problem solver.

## 14. Speculative Extension Toward Q-Continuum

Intuitive definition: Q is a quarantine wrapper for frontier questions whose finite shadows are incomplete.

Formal-ish definition: a Q-box is a large frontier question; a q-probe is a bounded finite descent attempt with q-status, q-obstruction, q-residual, and authority boundary.

Computational representation: Lean separates Q statuses from authority terminals (`Paper_Q/StatusFirewall.lean:3-13`, `27-70`).

Evidence: the Q preprint states Level Q is a frontier-probe discipline with no new authority constructor (`omega_engine/research/published/9999_Q/v1.0_preprint.md:21-45`) and says Level Q may generate questions, packets, obstructions, residuals, and next probes, but not authority (`v1.0_preprint.md:171-195`).

Gap: "Q-continuum" is not a solved continuum regime. It is coherent as quarantine and speculative as an operational higher-continuum framework.

## 15. Minimal Axioms

The smallest kernel supported by the repo needs:

1. A carrier type `A`.
2. A difference codomain `D`.
3. A difference map `delta : A -> A -> D`.
4. A zero predicate `Zero : D -> Prop`.
5. Equivalence laws for `ZeroRel`.
6. A residual quotient by zero relation.
7. Declared raw invariants, such as `Phi` and `Gamma`, that are invariant on zero classes.
8. A finite terminalizer over those invariants.
9. Witness rules for replay/evidence.
10. Authority rules that prohibit proposals, residuals, and local diagnostics from minting authority.

Evidence: items 1-6 are in `PrimitiveDifference.lean:13-53`; items 7-8 in `PrimitiveObstructionPipeline.lean:18-54`; item 9 in `authority.rs:75-126`; item 10 in `authority.rs:517-540` and `omega_epk/src/ledger.rs:75-88`.

## 16. Non-Axioms: Things Not Yet Justified

These are not justified as primitive axioms by the current evidence:

- Quantum mechanics is derived. UNSUPPORTED. QM papers repeatedly fence this; e.g. QM claim ledgers say no authority is minted and QM is a realization spine.
- Physics is solved. UNSUPPORTED.
- General relativity is derived. UNSUPPORTED; GR notes quarantine continuum imports.
- General problem solving is solved. UNSUPPORTED.
- Self-improvement is implemented end-to-end. PARTIALLY_IMPLEMENTED / UNSUPPORTED at broad scope.
- Q-continuum is an authority layer. REFUTED by Q preprint and Lean status firewall.
- Product `Certificate` equals mathematical authority. REFUTED by `omega_sweep_kernel/src/terminalize.rs:19-20`.
- A clean diagnostic residual ledger is authority. REFUTED by `omega_epk/src/ledger.rs:75-88`.
- A finite toy certificate solves Meron/FSP generally. UNSUPPORTED; Meron/FSP docs explicitly route broad claims through future terminalizers and authority boundaries.
