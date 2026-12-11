# Majorana edition history

**AuthorityEffect** · None.

The 10 December 2026 [consolidated manuscript](paper.md) draws on the
[Majorana monograph](the_majorana_problem.md) and the
[Microsoft Majorana paper](microsoft_majorana_problem.md). The
[claim ledger](paper_claim_ledger.md) maps their claim IDs to the consolidated
statements and evidence. [10 December source revision](https://github.com/dbccpage/omega_codex/commit/2b98078079fd336adcab74856a84841947f87361)

The 11 December 2026 update packages the finite Rust readout witnesses alongside
the manuscript. The paper crate uses the engine's PolyForm Noncommercial 1.0.0
license and the [Python engine](code/python/omega_engine_majorana/LICENSE) uses
Apache 2.0. The Rust guide records the source paths, hashes and replay commands.
The [original readout program](https://github.com/dbccpage/omega_codex/blob/fed4c097dd5d305e382ce0534662259d4cc45c0d/atlas/papers/006_quantum_mechanics_and_gravity/005_majorana/finite_readout_program.md)
and [YAML claim ledger](https://github.com/dbccpage/omega_codex/blob/fed4c097dd5d305e382ce0534662259d4cc45c0d/atlas/papers/006_quantum_mechanics_and_gravity/005_majorana/claim_ledger.yaml)
are available at their previous revision. [Rust evidence guide](code/rust/README.md)

The 11 December review passed all 60 tests in the paper Rust crate and built the
Core Lean `MajoranaPaper` target. The independent Python and Rust integer
replays agreed on all twelve shared fields. [Lean evidence guide](lean4/README.md)

## QM-212 source history

The source edition recorded these changes before consolidation.

| Date | Version | Change |
|---|---|---|
| 2026-08-01 | v0.1.0 | Initial estate draft under `003_quantum_foundations`. Rewrites archive paper 023 v003 (*Majorana Topological QC*) into the Microsoft Majorana Problem framing with hard non-claims (no FOC identity, no vendor endorsement, no generic FSP, no full Ising MTC). Adds multi-plaquette surface-code CODE_DEMO anchors in `omega_majorana` (`surface_grid_2x2_planar`, `surface_grid_2x2_torus`). Claim ledger + this change log created. AuthorityEffect: None. |
| 2026-08-05 | v0.2.0 | Adds §2.3 tetron-array carriers: measured $\dim H^1=0,1,2$ for disk/cylinder/torus (checked against $(2\ \text{if closed else}\ 1)-\chi$), code distances, per-class minimum weights on a $3\times4$ torus ($3$, $4$, $7$), and the cost statement ($\Phi_1$ over GF(2) = minimum-weight coset representative = syndrome decoding, NP-hard; capped search yields an upper bound and degrades `TypedHarmonic` to `ClosedResidual`). Records a **self-correction**: the previous `tetron_carrier.py` had $\dim H^1=0$ at every size, so every closed residual on it was `Exact` by construction and it could not exhibit a logical class. Renumbers the duplicated `### 2.2` dictionary section to `### 2.3`/`### 2.4`. Adds non-claims N7-N11 (no $\ell^1$-vs-$\ell^2$ separation over GF(2); no syndrome decoding; no capability comparison; no physical tetron; no assertion that any Microsoft result is wrong). Adds claims C12-C17. AuthorityEffect: None. |
| 2026-12-08 | v0.3.0 | Discharges erratum `MAJ-ISING-BRAID-CHECK` (`QM_212-C7`/`TFQ-1171`) with exact $\mathbb{Q}(\zeta_{16})$ cyclotomic arithmetic in Python, Rust, and cleared-denominator $\mathbb{Z}[\zeta_{16}]$ Core Lean 4.33.0 proofs; implements `MAJ-OPEN-LP-DUAL-CERTIFIED-CEILING` (`TFQ-1181`) via exact rational odd-parity-cut LP dual witnesses over $\ker_{\mathbb{F}_2}(d_0^\top)$ plus generally quantified Core Lean weak duality; implements executable `MAJ-OPEN-EVIDENCE-ADEQUACY` (`TFQ-1182`) kernel and Kitaev-twist audits across Python, Rust, and Lean; adds `code/tests/` and standalone `lean4/lakefile.toml`; verifies Mathlib-dependent `fm/lean/Sciences/Physics/Quantum/MajoranaEvaluatorControls.lean` (10 theorems, standard axioms only) under `fm/lean/Math/MUB` (`Lean v4.36.0` + in-repo Mathlib); keeps `QM_212-C1` and external continuum bounds scoped as open Terms. AuthorityEffect: None. |
