# Majorana edition history

**AuthorityEffect** · None.

On 15 December 2026 `_ow/FermionicLean-main` was removed. The library copy remains at [lean4/FermionicLean](lean4/FermionicLean). The lecture notes remain at [docs/lecture-notes](docs/lecture-notes), with the Apache-2.0 `LICENSE` and `NOTICE` beside them. The `verify/` and `checks/` files left with the snapshot. The sentences below that name `_ow/FermionicLean-main` record the 14 and 15 December runs and the copy.

On 15 December 2026 the FermionicLean library was copied, unmodified, from `_ow/FermionicLean-main` to [lean4/FermionicLean](lean4/FermionicLean). `MajoranaPaper` does not import it. The Apache-2.0 `LICENSE` and `NOTICE` travel with the copy. The 14 December build receipt remains the run from `_ow/FermionicLean-main`. The sealed comparator files stay in that snapshot.

On 15 December 2026 the FermionicLean lecture notes moved from `_ow/FermionicLean-main/docs/lecture-notes` to [docs/lecture-notes](docs/lecture-notes). The Apache-2.0 `LICENSE` and `NOTICE` remain with the rest of that snapshot.

On 15 December 2026 the separate claim ledgers were absorbed into [paper_claim_ledger.md](paper_claim_ledger.md) and removed. The manuscripts `the_majorana_problem.md` and `microsoft_majorana_problem.md` stay. The removed ledgers are `the_majorana_problem_claim_ledger.md`, `qm_212_microsoft_majorana_problem_claim_ledger.md`, the 5 August tetron ledger, and the 29 July terminalization ledger. Their identifiers remain in the claim ledger. A source `[VERIFIED]` label is not restated as the current disposition where the 21 October audit is lower.

On 14 December 2026 the manuscript gained §8. The new Python checks recompute one- and two-mode anticommutators, the vacuum covariance \(-\Omega_1\), a two-state covariance collision, one contraction identity, a singular refusal, the block/interleaved form of \(\Omega_2\), and a Bell-state split between contraction and partial trace. Erickson Tjoa's FermionicLean proofs were not replayed and he is not a coauthor. §7 does not carry the Lindblad derivation.

The same day's review corrected the \(2\times 2\) principal-minor test so that both diagonal entries are required, refused admissibility on any matrix that is not \(2\times 2\), and stopped calling the partners \(0\) and \(\Omega\) a bond. `det_r`, `same_r`, and `same_c` were removed. `zeros_r` is square. Tjoa's four check scripts were run from `_ow/FermionicLean-main` and each exited 0: `checks/bond_state_and_three_site.py`, `checks/three_site_exact.py` (it printed \(\det(1-D\beta_3)=92416/15625=(304/125)^2\)), `checks/kitaev_block_modes.py`, and `checks/normalization_overlap.py` (138 pairs). `verify/comparator.json` lists 79 names from `Sealed.admissible_def` through `Sealed.kitaev_gap`. Those statements are `UPSTREAM_FORMALIZED` and were not imported. The untagged remarks `rem:overlap` and `rem:kitaev-block` were first labeled `PAPER_ONLY`. The Lake commands on pin `leanprover/lean4:v4.35.0-rc3`, without `elan default`, are recorded in the next paragraph.

From `_ow/FermionicLean-main`, Lake read `lean-toolchain` (`leanprover/lean4:v4.35.0-rc3`). `elan default` and `elan self update` were not run. `lake exe cache get` exited 0. It installed that toolchain at `C:\Users\a343o\source\repos\.elan\toolchains\leanprover--lean4---v4.35.0-rc3`, checked out Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`, and decompressed 8943 cache files. `lake build FermionicLean` exited 0 and printed `Build completed successfully (3507 jobs).` Upstream style warnings (long lines, unused simp arguments, flexible `simp`) did not fail the build. `_ow/FermionicLean-main` was not edited. `lake comparator --config verify/comparator.json --paranoid` exited 2 with `error: lake comparator sandboxes the code it checks with bwrap, which needs Linux namespaces.` Lake's help assigns exit 2 to a comparator that could not start. `--inadvisably-no-sandbox` was not used. The 79 sealed statements stay `UPSTREAM_FORMALIZED` and are not `REPLAYED_UPSTREAM`.

A later pass the same day attributes Bravyi Section 4 and Kraus Section II only to `contraction.tex`, Bravyi Section 2 to the purity sentence in `majorana-covariance.tex`, and Bravyi and Kitaev to the CAR sentence in `FermionicLean.tex`. Holds On lists the one-mode pair and the two-mode Kronecker products, and checks three modes only through the CAR relation. FL-CHK-BOND and FL-CHK-NORM are `NUMERICAL_CHECK`. FL-CHK-THREE and FL-CHK-KITAEV stay `EXACT_FINITE_CHECK`, and \((304/125)^2\) stays on FL-CHK-THREE. FL-NOTE-01 is `CONJECTURE` for the unproved sentences in `rem:overlap` and `rem:kitaev-block`. The sealed row stays `UPSTREAM_FORMALIZED`.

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
