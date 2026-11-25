# PFP Operads v0.0 — Lean 4.33.0 Formal Kernel

- **AuthorityEffect:** `None`
- **GenesisEffect:** `None`
- **Toolchain:** Lean `v4.33.0` (`leanprover/lean4:v4.33.0`, core `Init` only; zero Mathlib, zero external imports)
- **Standalone verification command (no `lake build` required):**

```powershell
lean --version
lean experiments/pfp/operads/lean4/PfpOperads.lean
```

## Module Overview

[PfpOperads.lean](PfpOperads.lean) is a single self-contained Lean 4 module (`import Init` only) defining the v0.0 PFP Operads formal kernel and printing the exact axiom dependency of every public theorem via `#print axioms`.

### Formalized Sections & Audited Public Theorems (52 `#print axioms` entries)

1. **Closed Colour Universe `C_10` & Typed Operation Signatures**
   - `Colour` (closed 10-variant inductive: `audit`, `code`, `contract`, `diagram`, `ledger`, `paper`, `post`, `proof`, `receipt`, `state`)
   - `Polarity` (`plus | minus`), `ResidualEffect` (`unknown | contractive | neutral | dilative`), `SwarmWing` (`techne | panepistimion | ooutwire | thanatos`), `Terms` (`holdsOn`), `OperadOp` (with explicit structural `isIdentity : Bool`), `OpWellFormed`, `identityOp`
   - Audited theorems: `allColours_length`, `colour_mem_allColours`, `allSwarmWings_length`, `swarmWing_mem_all`, `opWellFormedBool_iff`, `identityOp_arity`, `identityOp_output`, `identityOp_wellFormed`, `identity_not_spoofed_by_name`

2. **Genuine Planar Operad Syntax, Grafting, Normalization & Algebraic Laws**
   - `PlanarTree`, decidable `DecidableEq PlanarTree`, `identityTree`, `treeOutput`, `leaves`, `WellTyped` / `wellTypedBool`, `graftAt` / `graftChildren`, `normalize` / `normalizeList`, `RefusalCode`, `composeAt`
   - Audited theorems:
     - Type & boundary preservation: `wellTypedBool_iff`, `identityTree_wellTyped`, `graftAt_output`, `graftAt_wellTyped`, `graftAt_leaves`, `graftAt_leaves_length`, `graftAt_some_of_valid`, `graftAt_wellTyped_and_boundary`, `composeAt_ok_sound`
     - Fail-closed refusals: `graftAt_none_of_oob`, `graftAt_none_of_mismatch`
     - Unit laws (leaves & `identityTree` under `normalize`): `graftAt_leaf_left`, `graftAt_leaf_right`, `normalize_left_unit`, `normalize_graftAt_left_unit`, `normalize_graftAt_right_unit`, `normalize_preserves_wellTyped`, `normalize_idempotent`
     - Associativity laws (structural induction on arbitrary planar trees, including nullary subtrees): `graftAt_seq_assoc_bind`, `graftAt_seq_assoc`, `graftAt_par_assoc`

3. **Polarized Operad `(O^+, O^-)` & Fail-Closed Refusal Monotonicity**
   - `GateOutcome` (`cleared | refused RefusalCode`), `NodeAntiOp`, `treeOps`, `evaluateAntiOps`, `screenTree`
   - Audited theorems: `mem_treeOps_graftAt`, `antiOp_subject_preservation` (Law 1), `antiOp_findings_monotone` (Law 8), `screenTree_fail_closed`, `graftAt_refusal_monotone_inner`, `graftAt_refusal_monotone_outer`

4. **Capability Slice Confinement (`AgentSlice`) & Swarm Wings**
   - `AgentSlice`, `OpInSlice`, `TreeInSlice`, `TreeInWings`
   - Audited theorems: `graftAt_preserves_slice`, `graftAt_preserves_wings`

5. **Exact Residual Contractivity & Treg Supervision (Zero Floats)**
   - `ExactRat` (`num : Int`, `den : Nat`, `denPos : 0 < den`), `somaticDecay`, `treeDeltaPhi`, `TregAuthorityLevel` (`blockingGate | diagnosticOnly`), `tregSupervise` (`τ = 2/5` via `5 * fp > 2 * total`, sample floor `N ≥ 3`)
   - Audited theorems: `ExactRat.add_nonpos`, `somaticDecay_le_self`, `treeDeltaPhi_graftAt`, `graftAt_preserves_contractive`, `treeDeltaPhi_nonpos_of_ops`, `treg_downgrades_above_threshold`, `treg_sample_floor_guard`, `treg_exact_boundary_no_downgrade`, `treg_protected_gate_immune`, `treg_boundary_witnesses`

6. **Sovereign Non-Authority Receipts & Term Aggregation**
   - `AuthorityEffect.none`, `treeTerms`, `DeliberationReceipt`, `emitOpReceipt`, `emitTreeReceipt`, `TregReceipt`, `emitTregReceipt`
   - Audited theorems: `emitOpReceipt_non_authority`, `emitTreeReceipt_non_authority`, `grafted_tree_receipt_non_authority`, `emitTregReceipt_non_authority`

## Claim Boundaries

- **What this kernel supports:** Mechanical verification in Lean 4.33.0 (using only `{}` / `{propext}` / `{propext, Quot.sound}` — zero `Classical.choice`, zero custom axioms, zero incomplete proof terms) of the 52 theorem statements above over the closed planar syntax and exact rational/integer model in `PfpOperads.lean`.
- **What this kernel does not support:** Symmetric operad actions or equivariance, execution semantics of external tools/LLMs, cryptographic SHA-256 collision resistance, or promotion into `dag/derivation_dag.json`.
- **Narrowest defensible claim:** Under the declared terms and types in `PfpOperads.lean`, planar tree grafting satisfies left/right unit laws, sequential and parallel associativity, type and slice confinement, refusal monotonicity, single-count residual additivity, exact cleared-denominator Treg bounds, and `AuthorityEffect.none` receipt preservation.
- **Next test needed:** Cross-language runtime parity checks in Python (`unittest`) and Rust (`cargo test --offline`) against shared `parity_vectors.json` fixtures.
