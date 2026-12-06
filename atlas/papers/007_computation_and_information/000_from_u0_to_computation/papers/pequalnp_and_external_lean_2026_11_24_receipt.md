# Live External Inspection Receipt (`2026-11-24`): `pequalnp.com`, `brilliant-hq/pequalnp-proofs`, and Wild Lean 4 / Rust Sources

- **AuthorityEffect:** None.
- **Inspection Window:** `2026-11-24` (`07:15Z`–`07:26Z`, with commit-SHA & license verification at `08:56Z`)
- **Methods:** Direct browser inspection of `https://pequalnp.com` (host-verified origin) and direct read-only GitHub API metadata, license, commit, and file reads across external Lean 4 and Rust repositories.
- **Relationship to Historical Receipt:** Companion to the unchanged historical [`perplexity_p_np_2026_11_23_receipt.md`](perplexity_p_np_2026_11_23_receipt.md) (`10,635` bytes, `57` lines, SHA-256 `6916ced23725c8362666da8b5c05679bf2f08eb9d40d96c563fb7120c57a2985`, preserved verbatim per `SHA256_MANIFEST.json`).
- **Target Obligation:** `OWE-51` (`COMP-P-VERSUS-NP-OPEN` — remains `OPEN`)

---

## 1. Live `pequalnp.com` & `brilliant-hq/pequalnp-proofs` Findings

- **Live dashboard observation (`https://pequalnp.com`, `2026-11-24T07:15Z`):**
  - Reported hour `19` of day `2` (launched `2026-11-22`): `1,477` of `2,676` lemmas checked (`275` in `library`, `949` in `meta_complexity`, `144` in `gct`, `80` in `proof_complexity`, `29` in `circuit_lower_bounds`, `0` public in `p_eq_np_search`), `10` refuted counterexamples in `/graveyard`, and **`P vs NP` still open** (all headline program targets remain open conjectures).
  - The `/how` documentation explicitly notes that kernel verification checks internal Lean consistency on project-defined types and does not establish equivalence to textbook informal definitions.
- **Companion GitHub repository (`https://github.com/brilliant-hq/pequalnp-proofs`):**
  - **License:** `Apache-2.0` (`LICENSE` at repository root).
  - **Toolchain & Mathlib:** `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577`.
  - **Pinned blueprint commit inspected (`QueryEvasion.lean`):** `2b6fa22c84152fa166864e3063b738dc25911ed9` (`2026-11-22T23:21:45Z`).
  - **Observed modules (`lean/PEqualNP/`):** `Defs/` (`Classes`, `Oracle`, `AffinePlane`, `HeptadCover`, `Expanders`, `Peelable`, `ProofComplexity*`, `Search{CP,RUP,SoS}`, `Gct`, `SyntacticMultilinear`, `ReadK`, `Pebble`), `Library` (`120` files: Cook–Levin `L-lib-031`, 3-SAT `L-lib-032`, Ladner `L-lib-019`, Algebrization query evasion `L-lib-063`–`077`, Natural Proofs `L-lib-035`/`074`/`086`/`087`), `ProofComplexity` (`73`), `Gct` (`102`), `MetaComplexity` (`120`), and `CircuitLowerBounds` (`29`).
  - **Direct source findings:** `PEqualNP/Defs/Oracle.lean` wraps Mathlib `Turing.FinTM2` with `open Classical in noncomputable def OracleTM2.step`, and `PEqualNP/Library/Helpers/QueryEvasion.lean` (`L-lib-063`, Aaronson–Wigderson 2009 Lemma 4.3) uses Mathlib `Field`, `MvPolynomial`, `Module.finrank`, and `classical`.
  - **Omega Codex core reconstruction:** Inspired by `L-lib-063` (`2b6fa22c8415`, `Apache-2.0`), `FromU0ToComputation.AlgebrizationQueryEvasion` reconstructs Aaronson–Wigderson Lemma 4.3 independently in zero-Mathlib, choice-free Lean `4.33.0` (`[propext, Quot.sound]`, zero `Classical.choice`).

---

## 2. Wild Lean 4 & Rust Source Radar (`atlas/external_lean_sources.md`)

Direct read-only GitHub API inspection on `2026-11-24` verified URLs, SPDX licenses, toolchains, and module trees across external Lean 4 and Rust repositories relevant to Omega Codex, cataloged in full at [`atlas/external_lean_sources.md`](../../../../atlas/external_lean_sources.md):

- **Lean 4 libraries:** `brilliant-hq/pequalnp-proofs` (`Apache-2.0`), `cslib-community/cslib-frontier` (`Apache-2.0`, superseding `complexitylib`), `leanprover/cslib` (`Apache-2.0`), `leanprover-community/physlib` (`Apache-2.0`, absorbing `Timeroot/Lean-QuantumInfo` `MIT`), `google-deepmind/formal-quantum-computation` (`Apache-2.0`, commit `489edc7039aa4cdded53724b39ea90e33d2c88b4`), `inQWIRE/LeanQuantum` (`MIT`), `anthropics/formal-math` (`Apache-2.0`, Palomar layout; `eth/` and `vp-vnp/` kept `REPORTED / UNCHECKED`), `teorth/pfr` (`Apache-2.0`), `google-deepmind/formal-conjectures` (`Apache-2.0`), and `leanprover-community/{mathlib4,aesop,duper}` (`Apache-2.0`).
- **Rust crates:** `egraphs-good/{egglog,egg}` (`MIT`), `pulseengine/ordeal` (`Apache-2.0`), `chrjabs/rustsat` (`MIT`), `c-cube/batsat` (`MIT`, verified in `src/batsat/Cargo.toml`), `cmpute/dashu` & `rust-num/num-rational` (`Apache-2.0`), `rust-or/good_lp` (`MIT`; default `coin_cbc` requires native CBC, pure-Rust requires `--no-default-features --features microlp`), `petgraph/petgraph`, `sparsemat/sprs`, `sarah-quinones/faer-rs`, `dimforge/nalgebra`, `tomchaplin/lophat` (`MIT`), `tensor4all/tensor4all-rs` (`MIT`), `qevedo/qevedo-simulator` (`MIT`), `circlefin/malachite` (`Apache-2.0`), with `mhogrefe/malachite` (`LGPL-3.0`) and `symbolica-dev/symbolica` (`NOASSERTION`) flagged under license review.

---

## 3. Claim Hygiene Summary

1. **What this receipt supports:** Direct browser inspection of `https://pequalnp.com` and direct GitHub API reads on `2026-11-24` confirm the repository URLs, licenses, toolchains, pinned commits (`2b6fa22c8415`, `489edc7039aa`), and module layouts recorded above and in [`atlas/external_lean_sources.md`](../../../../atlas/external_lean_sources.md), while leaving the historical `2026-11-23` receipt byte-identical.
2. **What this receipt does not support:** It does not audit individual theorem bodies outside the inspected files (`Classes.lean`, `Oracle.lean`, `Peelable.lean`, `L035.lean`, `L063.lean`, `QueryEvasion.lean`, `L074.lean`, and DeepMind `QFT/{States,Operators,QFT,Verification}.lean`), does not independently recover transient dashboard counters after the inspection window, and does not resolve `OWE-51`.
3. **Narrowest defensible claim:** As of `2026-11-24`, `brilliant-hq/pequalnp-proofs` (`Apache-2.0`) and the wider Lean 4 / Rust repositories cataloged in `atlas/external_lean_sources.md` expose concrete, permissively licensed blueprints usable via zero-Mathlib core reconstruction or quarantined `ExternalHosts` bridges.
4. **Next tests needed:** Reconstruct a finite cyclotomic `QFT` slice (inspired by `google-deepmind/formal-quantum-computation` `489edc7039aa` `Algorithms/QFT/`) and a finite Natural Proofs / Sumcheck core in zero-Mathlib Lean `4.33.0`.
