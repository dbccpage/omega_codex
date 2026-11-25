# prose bundle for atlas/archive/070_pea/180_the_anomalon_boundary

Part 1. Unique sources: 19.

## `atlas/archive/070_pea/180_the_anomalon_boundary/MANIFEST.sha256`

- original: `atlas/archive/070_pea/180_the_anomalon_boundary/MANIFEST.sha256`
- sha256: `9ee1b06b1df234fa1c90bf05b284ca451e464473c3479120e24c28333b932ef2`
- words: 68

```text
9e5f1b3c610b9c2da5c313bf81d577a7d1acec686bdb0384edefa6df0f90cd94  LICENSE
fdc1b580085fb2812b93559cd3d5568149dc027d2616b6c636eaee6126a82bb4  LICENSE-CODE
f95204f90d8e73e20d0b6adcb36cb3dfd6b635f7139d9c42ebc445f971117297  README.md
37c4f3b5da608d38bffd5315ef73a79e066d2fd96b219325e818941e1b3dac62  code/deposit_paths.py
de8a5324801d2e8fec558c37d4a8644ede24dfe2e55c2f92b3d8917509eb8cf0  code/mod_anomalon_boundary_core.py
46f0b5e55e0bac98c15dc8139efbe38cc8065bf695c370f3d165e28c6bbacc48  code/tests/test_anomalon_boundary.py
ca1f723d609b1c0c508514f3143f75a16c57fd1d25f874db83e7facd9157d9d4  docs/descriptions.md
80f0ea8675f23725eb74cf6abb8c868b8e4940b6986c45742c9637e8edc0c39c  docs/equation_locations.json
776e6dcbe165cac7184486d5726dfc7aa6a1aa2eb5451a9a7f7e93825b96d705  docs/references.md
0ff4d172da719f7a653e007461f4add46e3871a3eed860bc1c63d98935417869  docs/render_receipt.json
378c74c0a0b82b69c7753b435eb8f4dcbba3a6fe86cdcdf3991d40ed19b5e542  docs/rendered_text.txt
d7c3674a947f00819439f2ff50ee9813b8acc9bc414968d08e55b096077f8635  lean4/Census.lean
e551549e69bbf2609b8ab7f764792adfccf980e94b12959874bb0d2b1ac61911  lean4/FiniteBoundary.lean
1758a99dfa72fba91d01d0dfa5fc4fa5aced126b77ab906cd01118b497793533  lean4/OntologyBasic.lean
c9fd96146dd7d59ecfee792498b9653a4c8a7443b62230bacfcf29d59227060f  lean4/axiom_report.txt
0ac2955ac6733c407c5f377efb18050c6037d637e6087b3220548b447969cfcc  lean4/lake-manifest.json
aa8f5a8bf5c9c2c8afdcc3f30d8fca8d779c00058eacd4fd1930251b23b3171d  lean4/lakefile.lean
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean4/lean-toolchain
9ce343f9cda4d0f93ede88b9bf28d5b36100174e967ec0443dbaf4dbf31573ec  pyproject.toml
91e390fcd15c1617e7940c744ed37e10b817a243a25daf75ab86e208c2e49c27  scripts/build_pdf.py
6a84cb5c9b615b71fbb657a6abdffe030db34bafeef389460560351282e7794d  scripts/obstruction-preamble.tex
d3928c3be21b8b92439a3070a7346ea8916e16dbd15966022249776c9d37f33f  scripts/paper_spine.py
2ec060492be0f7af01f4bf2b719da5076af7e3a0858182282c274fbaefb0731f  scripts/regen_sha256sums.py
8141276b9559266ba58748d22e8554699b5c844c6b240a9e732ecfce4ad3c93b  the_anomalon_boundary_change_log.md
52306b4a0f8bc0ff5c288bcf52fe41d624ed3dc9c16e61634ca72f74d13c0c8e  the_anomalon_boundary_claim_ledger.md
0b22c034ddcf99186c7d90e314b08b86a4b0e64bca016f98d7f95f4558d10592  the_anomalon_boundary_math_spine.json
9128c1d1e8a544859e655b16d303fc919134bd7fa436fef80351317cbed33611  the_anomalon_boundary_math_spine.md
671290551d67c60338b10d2c4df58b0a821b38c7be0798ff39564473ff7b81f4  the_anomalon_boundary_monograph.md
1687569f471ccfebcdd62aa959115d1545f24149e2d0ec42246fa4d1ac1e0c07  the_anomalon_boundary_monograph.pdf
53b3187070243743e7223cda4625214371c416c30fab186a112d845e106b158c  the_anomalon_boundary_monograph.tex
395be1a9efac1fac02f5cdecf81977fdef67a59df72e067a85f83d1768352909  the_anomalon_boundary_monograph.txt
564e80cb1e693826d48bec7c0568b3bad7bb2b8c3546d3f20f34c5404e6b4771  tools/rebuild_release.py
2b5b9e38535e212a72c70998df22c95c83c31ff6b48b62e169279c42f0f6c522  verify_deposit.py
81e7fc05ee31d5311a6d4fab7ae9b9b69fbe9335a3fa392faf743b909214d6a5  zenodo_metadata.json

```

## `atlas/archive/070_pea/180_the_anomalon_boundary/pyproject.toml`

- original: `atlas/archive/070_pea/180_the_anomalon_boundary/pyproject.toml`
- sha256: `9ce343f9cda4d0f93ede88b9bf28d5b36100174e967ec0443dbaf4dbf31573ec`
- words: 82

```text
[build-system]
requires = ["setuptools>=61.0"]
build-backend = "setuptools.build_meta"

[project]
name = "the-anomalon-boundary"
version = "2.1.1"
description = "The Anomalon Boundary: Primitive Difference, Structure, and the Authority Boundary of Meaning"
readme = "the_anomalon_boundary_monograph.md"
requires-python = ">=3.10"
dependencies = []

[project.optional-dependencies]
dev = [
    "pytest>=7.0.0",
    "pytest-cov>=4.0.0",
]

[tool.setuptools]
package-dir = {"" = "code"}

[tool.pytest.ini_options]
testpaths = ["code/tests"]
pythonpath = ["code", "."]
addopts = "-p no:debugging"

[tool.ruff]
line-length = 100
target-version = "py312"

[tool.mypy]
mypy_path = ["code"]
warn_unused_configs = true
warn_redundant_casts = true
warn_unused_ignores = true

```

## `atlas/archive/070_pea/180_the_anomalon_boundary/README.md`

- original: `atlas/archive/070_pea/180_the_anomalon_boundary/README.md`
- sha256: `f95204f90d8e73e20d0b6adcb36cb3dfd6b635f7139d9c42ebc445f971117297`
- words: 587

```markdown
# The Anomalon Boundary: Primitive Difference, Structure, and the Authority Boundary of Meaning

Prepared republication edition 2.1.1 · 2026-10-23. No new public deposit or DOI is asserted.

PDF regeneration: `py -3.12 scripts/build_pdf.py`. This uses the canonical math-spine renderer and requires Pandoc, XeLaTeX, PyMuPDF, and the Times New Roman, Cascadia Mono, Cambria Math and Latin Modern Math fonts. The shipped PDF is already rendered. The standalone proofs remain pinned to Lean 4.35.0.

**Surviving Primitive Differences, Minimal Knowability Closures, and Restart Boundaries**

Author: Jeremy H. Carroll  
Series: `001_finite_obstruction_calculus`  
Paper Key: `001_finite_obstruction_calculus/029_the_anomalon_boundary`  
Version: 2.1.1 (2026-10-23)  
License: Creative Commons Attribution 4.0 International (CC-BY-4.0) / Apache-2.0 (Code)  

---

## Nonclaims and Scope

This monograph assigns no authorization and changes no jurisdiction. It carries no operational authority or institutional standing. All computational claims are demonstrated over finite discrete complexes with exact rational arithmetic. No claim of metaphysical cosmology, total repair, or continuum physics is asserted.

---

## Overview

This research package formalizes the root authority boundary of finite obstruction systems:
1. **Root Authority Boundary**: Every authoritative claim must descend to Primitive Difference, Structure, or a typed refusal: $\text{Real}_0 = \text{Primitive Difference} \cup \text{Structure}$.
2. **Surviving Primitive Difference**: Cohomological trichotomy classifying 1-cochain discrepancies $h$ over an explicit finite boundary complex with verified $d^1 d^0 = 0$:
   - Exact ($h \in \text{im}(d^0)$): Vanishes as gauge ($[h] = 0$ in $H^1$).
   - Unclosed ($d^1 h \neq 0$): Active closure failure ($\Gamma_2 > 0$).
   - Closed non-exact ($d^1 h = 0$ and $h \notin \text{im}(d^0)$): Survives local-to-global descent as stable structure ($[h] \neq 0$ in $H^1$, $\Gamma_2 = 0$).
3. **The Anomalon Boundary**: Defined strictly as a recursion and restart boundary produced when a finite system exhausts admitted repairs with strictly positive residual obstruction. Permits only three lawful continuations: typed refusal, lift request, or restart seed.
4. **Anomalon Non-Promotion & Active Restart Firewall**: An Anomalon seed provides restart permission; it does not grant authority. A lift request is distinguished from an authorized lift, which requires an explicit `LiftPreservationWitness` with strictly positive preservation metric $\Delta_\Lambda > 0$.
5. **Minimal Knowable System (MKS)**: Proposed ten-role interface specification (carrier, state, gauge, coboundary, comparison, quotient residual, closure defect, observer norm, terminal rule, continuation rule) required for any system to be terminalizable under this calculus.

---

## Directory Structure

``​`text
.
├── README.md                                          # Package overview
├── LICENSE                                            # Creative Commons Attribution 4.0
├── LICENSE-CODE                                       # Apache 2.0 / MIT
├── MANIFEST.sha256                                    # Release checksum manifest
├── SHA256SUMS                                         # Full tree cryptographic checksums
├── pyproject.toml                                     # Python configuration
├── zenodo_metadata.json                               # Zenodo deposit metadata
├── verify_deposit.py                                  # Deterministic verification runner
├── the_anomalon_boundary_monograph.md                 # Canonical monograph
├── the_anomalon_boundary_change_log.md                # Revision history
├── the_anomalon_boundary_claim_ledger.md              # Claim registry
├── code/
│   ├── deposit_paths.py                               # Safe path traversal
│   ├── mod_anomalon_boundary_core.py                  # Core exact rational model and evaluator
│   └── tests/
│       └── test_anomalon_boundary.py                  # Pytest test suite (8 unit tests)
├── lean4/
│   ├── Census.lean                                    # Axiom dependency census
│   ├── lakefile.lean                                  # Lake package configuration
│   ├── lean-toolchain                                 # Lean 4 toolchain specification
│   ├── OntologyBasic.lean                             # Authority-boundary policy
│   └── FiniteBoundary.lean                            # Finite trichotomy, cycle, and firewall proofs
├── docs/
│   ├── descriptions.md                                # Single-Version Unicode Word documentation
│   └── references.md                                  # Bibliography & citation register
├── scripts/
│   └── regen_sha256sums.py                            # Checksum generator
└── tools/
    └── rebuild_release.py                             # Deterministic zip builder
``​`

---

## Verification

To verify this package locally:

``​`bash
# 1. Run unit test suite
py -3.12 -m pytest code/tests/test_anomalon_boundary.py

# 2. Run deposit verifier (including Lean 4 axiom audit and unit tests)
py -3.12 verify_deposit.py --lean --test code/tests/test_anomalon_boundary.py
``​`

```

## `atlas/archive/070_pea/180_the_anomalon_boundary/SHA256SUMS`

- original: `atlas/archive/070_pea/180_the_anomalon_boundary/SHA256SUMS`
- sha256: `13689724e473734ff326c55e4c7b9d45f0271d947ed6fff045afe4c6f6d06243`
- words: 70

```text
9e5f1b3c610b9c2da5c313bf81d577a7d1acec686bdb0384edefa6df0f90cd94  LICENSE
fdc1b580085fb2812b93559cd3d5568149dc027d2616b6c636eaee6126a82bb4  LICENSE-CODE
9ee1b06b1df234fa1c90bf05b284ca451e464473c3479120e24c28333b932ef2  MANIFEST.sha256
f95204f90d8e73e20d0b6adcb36cb3dfd6b635f7139d9c42ebc445f971117297  README.md
37c4f3b5da608d38bffd5315ef73a79e066d2fd96b219325e818941e1b3dac62  code/deposit_paths.py
de8a5324801d2e8fec558c37d4a8644ede24dfe2e55c2f92b3d8917509eb8cf0  code/mod_anomalon_boundary_core.py
46f0b5e55e0bac98c15dc8139efbe38cc8065bf695c370f3d165e28c6bbacc48  code/tests/test_anomalon_boundary.py
ca1f723d609b1c0c508514f3143f75a16c57fd1d25f874db83e7facd9157d9d4  docs/descriptions.md
80f0ea8675f23725eb74cf6abb8c868b8e4940b6986c45742c9637e8edc0c39c  docs/equation_locations.json
776e6dcbe165cac7184486d5726dfc7aa6a1aa2eb5451a9a7f7e93825b96d705  docs/references.md
0ff4d172da719f7a653e007461f4add46e3871a3eed860bc1c63d98935417869  docs/render_receipt.json
378c74c0a0b82b69c7753b435eb8f4dcbba3a6fe86cdcdf3991d40ed19b5e542  docs/rendered_text.txt
d7c3674a947f00819439f2ff50ee9813b8acc9bc414968d08e55b096077f8635  lean4/Census.lean
e551549e69bbf2609b8ab7f764792adfccf980e94b12959874bb0d2b1ac61911  lean4/FiniteBoundary.lean
1758a99dfa72fba91d01d0dfa5fc4fa5aced126b77ab906cd01118b497793533  lean4/OntologyBasic.lean
c9fd96146dd7d59ecfee792498b9653a4c8a7443b62230bacfcf29d59227060f  lean4/axiom_report.txt
0ac2955ac6733c407c5f377efb18050c6037d637e6087b3220548b447969cfcc  lean4/lake-manifest.json
aa8f5a8bf5c9c2c8afdcc3f30d8fca8d779c00058eacd4fd1930251b23b3171d  lean4/lakefile.lean
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean4/lean-toolchain
9ce343f9cda4d0f93ede88b9bf28d5b36100174e967ec0443dbaf4dbf31573ec  pyproject.toml
91e390fcd15c1617e7940c744ed37e10b817a243a25daf75ab86e208c2e49c27  scripts/build_pdf.py
6a84cb5c9b615b71fbb657a6abdffe030db34bafeef389460560351282e7794d  scripts/obstruction-preamble.tex
d3928c3be21b8b92439a3070a7346ea8916e16dbd15966022249776c9d37f33f  scripts/paper_spine.py
2ec060492be0f7af01f4bf2b719da5076af7e3a0858182282c274fbaefb0731f  scripts/regen_sha256sums.py
8141276b9559266ba58748d22e8554699b5c844c6b240a9e732ecfce4ad3c93b  the_anomalon_boundary_change_log.md
52306b4a0f8bc0ff5c288bcf52fe41d624ed3dc9c16e61634ca72f74d13c0c8e  the_anomalon_boundary_claim_ledger.md
0b22c034ddcf99186c7d90e314b08b86a4b0e64bca016f98d7f95f4558d10592  the_anomalon_boundary_math_spine.json
9128c1d1e8a544859e655b16d303fc919134bd7fa436fef80351317cbed33611  the_anomalon_boundary_math_spine.md
671290551d67c60338b10d2c4df58b0a821b38c7be0798ff39564473ff7b81f4  the_anomalon_boundary_monograph.md
1687569f471ccfebcdd62aa959115d1545f24149e2d0ec42246fa4d1ac1e0c07  the_anomalon_boundary_monograph.pdf
53b3187070243743e7223cda4625214371c416c30fab186a112d845e106b158c  the_anomalon_boundary_monograph.tex
395be1a9efac1fac02f5cdecf81977fdef67a59df72e067a85f83d1768352909  the_anomalon_boundary_monograph.txt
564e80cb1e693826d48bec7c0568b3bad7bb2b8c3546d3f20f34c5404e6b4771  tools/rebuild_release.py
2b5b9e38535e212a72c70998df22c95c83c31ff6b48b62e169279c42f0f6c522  verify_deposit.py
81e7fc05ee31d5311a6d4fab7ae9b9b69fbe9335a3fa392faf743b909214d6a5  zenodo_metadata.json

```

## `atlas/archive/070_pea/180_the_anomalon_boundary/the_anomalon_boundary_change_log.md`

- original: `atlas/archive/070_pea/180_the_anomalon_boundary/the_anomalon_boundary_change_log.md`
- sha256: `8141276b9559266ba58748d22e8554699b5c844c6b240a9e732ecfce4ad3c93b`
- words: 564

```markdown
# Change Log: The Anomalon Boundary (Paper 029)

## Version 2.1.1 — 2026-10-23

- Prepared republication metadata and reader-facing artifacts for this date.
- Retained mathematical claims, proof scope and the Lean 4.35.0 pin.
- Preserved the pre-preparation package outside the new deposit. No upload or new DOI is asserted.

All notable changes to this research package are documented in this file.

The format is based on Keep a Changelog, and this project adheres to Semantic Versioning.

## Repair record (2026-10-09)

Marked the finite trichotomy, the integer cycle and filled-triangle calculations, the continuation statuses, the positive-metric lift gate, the non-promotion flag, and the ten-role completeness check `[PROVED]` in `lean4/FiniteBoundary.lean`. The Python tests call `mod_anomalon_boundary_core.py` on those cases. Marked C4, C5, C6, C13, and C14 `[NEGATIVE BOUNDARY]`: the cited `Ontology.Anomalon`, `FOC.RedTeamDischarge`, `AddressabilityThreshold`, and `SurvivingPrimitiveDifference` names are not in this deposit. C2 stays a policy rule because `no_authority_without_descent` is the first conjunct of `HasAuthority`. Version 2.1.0 and publication date 2026-10-08 are unchanged.

## [2.1.0] - 2026-10-08

### Added
- Bundled self-contained Lean 4 package `lean4/` containing `lakefile.lean`, `lean-toolchain`, `OntologyBasic.lean`, and `Census.lean`.
- `ValidatedClaimPacket` in Lean 4 formalization, restricting quantifiers in `AnomalonAxiomSet` and exhibiting a concrete verified inhabitant `defaultAnomalonAxioms`.
- Explicit finite `CochainComplex` in Python reference implementation verifying coboundary composition $d^1 d^0 = 0$ over $\mathbb{Q}$ and classifying cochain discrepancies via exact Gaussian elimination.
- `LiftPreservationWitness` dataclass gating lift transitions (`authorize_lift`) with strictly positive preservation metric $\Delta_\Lambda > 0$.
- Comprehensive unit tests covering explicit boundary matrix classification, fail-closed input validation, and rejection of mathematically inconsistent cochain defects.

### Changed
- Relabeled `no_authority_without_descent` as a policy invariant by construction (definitional from `HasAuthority`), reserving "verified descent" for executed certificate checks against concrete packet data.
- Upgraded `AnomalonBoundary.request_continuation` to an active firewall that validates inputs fail-closed and distinguishes requested lifts (`LIFT_REQUESTED`) from authorized lifts (`LIFT_AUTHORIZED`).
- Replaced boolean `is_closed` and `is_exact` assumptions in `CochainDefect` with mathematical consistency checks, rejecting exact discrepancies with non-zero curvature or negative norms.
- Updated Zenodo release metadata: removed pending DOI, corrected parenthetical equating exact discrepancies with $H^1 = 0$ to quotient residual $[h] = 0$ in $H^1$, and set version to 2.1.0.
- Synchronized companion file references across `the_anomalon_boundary_claim_ledger.md` and clarified MKS scope fences in `the_anomalon_boundary_monograph.md`.

## [2.0.1] - 2026-10-07

### Changed
- `verify_deposit.py` no longer requires a `*_claim_ledger.md` (aligned with the paper template); `scripts/regen_sha256sums.py` is the template version and shares the deposit walker and exclusion sets with `verify_deposit.py` and `tools/rebuild_release.py`; `tools/rebuild_release.py` registers `deposit_paths` in `sys.modules` before executing it.
- Import blocks sorted and unused imports removed (ruff F401/F841/I).

## [2.0.0] - 2026-10-07

### Added
- Standardized academic research package layout conforming to local local-first verification standards.
- Sovereign reference implementation `code/mod_anomalon_boundary_core.py` modeling surviving primitive differences, the Anomalon restart boundary, continuation laws, and Minimal Knowable System (MKS) role completeness in exact rational arithmetic.
- Unit test suite `code/tests/test_anomalon_boundary.py` validating defect trichotomy, continuation routing, Anomalon non-promotion, and MKS role checking.
- Comprehensive 8-section Unicode documentation standard `docs/descriptions.md`.
- Formatted bibliography in `docs/references.md`.
- Automated manifest generator `scripts/regen_sha256sums.py`, release builder `tools/rebuild_release.py`, and fail-closed deposit verifier `verify_deposit.py`.

### Changed
- Promoted manuscript to publication-grade monograph `the_anomalon_boundary_monograph.md`.
- Purged internal house slang and informal prose while establishing "Anomalon" strictly as the formal concept name for an unresolvable terminal residual.
- Enforced strict claim hygiene (`RULE[user_global]`).

## [1.0.0] - 2026-07-24

### Added
- Initial pre-print registration and Lean 4 kernel verification for surviving primitive differences and minimal knowable systems.

```

## `atlas/archive/070_pea/180_the_anomalon_boundary/the_anomalon_boundary_claim_ledger.md`

- original: `atlas/archive/070_pea/180_the_anomalon_boundary/the_anomalon_boundary_claim_ledger.md`
- sha256: `e6ea3ff314ed30f8cf8330f499f7152d6f45ccb334d260f549f8650572f8d1c1`
- words: 1265

```markdown
000c — The Anomalon Boundary — Claim Ledger
===========================================

**Paper Key:** `001_finite_obstruction_calculus/029_the_anomalon_boundary`  
**Retired Paper Identity:** `FOC-002`  <!-- Retired 2026-08-18. Stamped from lean_identity_map.yaml, which describes the pre-rename tree, and restamped to the Paper Key above. Kept so an old citation to this code meets an explanation rather than nothing. -->

Per-paper claim ledger (Part B/C of `paper_hygiene_standard.md`). Companion to
`the_anomalon_boundary_monograph.md`.
Prepared edition: 2.1.1, 2026-10-23. Earlier review judgments remain historical; current replay checks the bundled finite statements only.

Part B — Typed Claims
---------------------

| # | Claim (where) | Type | Support / note |
|---|---|---|---|
| C1 | `Real_0 = Primitive Difference ⊔ Structure` is the root boundary, a typed coproduct of two independently posited channels (§0, §2.1). | `[DEFINITION]` | `OmegaCosmology.Ontology.Real0` in [OntologyBasic](lean4/OntologyBasic.lean). `Ontology.Anomalon.Real0Strat` is not in this deposit |
| C2 | NoAuthorityWithoutDescent: `HasAuthority` implies `DescendsToReal0` (§6). | `[POLICY RULE]` | `OmegaCosmology.Ontology.no_authority_without_descent` is the first conjunct of the definition of `HasAuthority`. It is not an executed certificate check. The Python suite does not evaluate `ClaimPacket` |
| C3 | "Structure" stratifies into carrier-Structure and residual-Structure (§2.1). | `[DEFINITION]` + `[NEGATIVE BOUNDARY]` | The prose distinction is in §2.1. `Ontology.Anomalon` (`CarrierStructure`, `PrimitiveDifferenceOver`, `ResidualStructure`, `DescentLadder`) is not in this deposit |
| C4 | Represented difference is carrier-typed (§2.1, §2.2, §9). | `[NEGATIVE BOUNDARY]` | `Ontology.Anomalon.PrimitiveDifferenceOver` and `FOC.RedTeamDischarge.carrierOfDifference` are not in this deposit |
| C5 | The boundary mints no authority: `Q¹ ≠ 0 ⇏ Auth`, channel-membership `⇏ Auth` (§2.1, §10). | `[NEGATIVE BOUNDARY]` | `Ontology.Anomalon.channel_membership_is_not_authority` is not in this deposit |
| C6 | Red-team Tests 3 and 4 are discharged carrier-first (§9). | `[NEGATIVE BOUNDARY]` | `FOC.RedTeamDischarge` is not in this deposit. The difference-first route stays OPEN (C7) |
| C7 | Working hypothesis: "Structure is residual from failed, stabilized, or transformed obstruction removal" — equivalently, Primitive Difference is ontologically prior (§9). | `[CONJECTURE / OPEN]` | PL-000c-1. Explicitly not promoted to a theorem; must be earned carrier-first. |
| C8 | Compact axiom set, Axioms 0–4 (§3); carried as explicit Lean data, not kernel axioms; quantifiers restricted to ValidatedClaimPacket with exhibited default inhabitant. | `[DEFINITION]` | `OmegaCosmology.Ontology.AnomalonAxiomSet` and `defaultAnomalonAxioms` in [OntologyBasic](lean4/OntologyBasic.lean). The census reports no axiom dependencies for that definition |
| C9 | Derived vocabulary (time, space, object, identity, truth, meaning, …) of §4 are audit hooks, not derivations. | `[DEFINITION]` | Paper §4 explicitly states they are audit hooks, not licenses. |
| C10 | Terminal statuses (certified/repaired/lifted/stabilized/refused/noRule/budgetUnknown); positive statuses authority-bearing only when descent is witnessed (§5). | `[DEFINITION]` | `OmegaCosmology.Ontology.TerminalStatus` in [OntologyBasic](lean4/OntologyBasic.lean) |
| C11 | Intelligence / AGI / ASI definitions (§8); the potato descent example. | `[INTERPRETIVE]` + `[WORKED EXAMPLE]` | Reading laid over the math; the potato example is the worked instance. |
| C12 | Finite descent is an access discipline, not root ontology (§7). | `[INTERPRETIVE / SCOPE FENCE]` | Consistent with the corpus's finite-window doctrine. |
| C13 | Carrier is not yet root/fundamental (§2.2). | `[NEGATIVE BOUNDARY]` | `Ontology.Anomalon.CarrierOriginStatus` and the cited origin lemmas are not in this deposit |
| C14 | Functional and binary addressability collapse into a carrier skeleton; unary markability remains open (§2.3). | `[NEGATIVE BOUNDARY]` + `[OPEN]` | `Ontology.AddressabilityThreshold` is not in this deposit. PL-SPK-COSMO-003-4 stays open |
| C15 | A boundary continuation is refusal, lift request, or restart; a lift is authorized only for a positive metric; the boundary flag does not promote to authority (§2.4). | `[PROVED]` + `[SCOPE FENCE]` | Lean `request_refusal`, `request_lift`, `request_restart`, `authorize_positive`, `authorize_zero`, `anomalon_does_not_promote`. Python `AnomalonBoundary.request_continuation`, `authorize_lift`, and `assert_no_authority_promotion` in `test_anomalon_boundary.py`. `Ontology.Anomalon.AnomalonSeed` is not in this deposit. A preservation identity beyond the sign of the metric stays open |
| C16 | Ten Boolean roles are jointly complete exactly when each role flag is true (§2.5). | `[PROVED]` + `[SCOPE FENCE]` | Lean `full_roles_complete`, `broken_roles_incomplete`. Python `MinimalKnowableSystem.check_completeness` in `test_minimal_knowable_system_completeness`. This is not a theorem of metaphysical necessity. The `no_*_blocks_*` names are not in this deposit. PL-000c-9 stays open |
| C17 | On the declared flags, exact-and-closed vanishes, unclosed is active, and closed non-exact survives. On the integer cycle, `d1 = 0` composes to zero, `(-2,1,1)` is `d0(2,0,1)`, and `(1,1,1)` is closed and not a coboundary. On the filled triangle, `d1 d0 = 0` and `d1(1,0,0) = 1` (§2.6). | `[PROVED]` | Lean `exact_closed_vanishes`, `unclosed_is_active`, `closed_nonexact_survives`, `c3_zero_coboundary`, `c3_exact_witness`, `c3_cycle_closed`, `c3_cycle_not_exact`, `filled_triangle_comp`, `filled_triangle_curvature`, `bad_square_not_complex`. Python `CochainDefect.classify` and `CochainComplex.analyze_defect` in `test_defect_classification_trichotomy` and `test_cochain_complex_explicit_matrix_computation`. `Ontology.SurvivingPrimitiveDifference` is not in this deposit. This is not a general theorem that `H¹ = 0`. PL-000c-11 stays open |

Part C — Support Ledger (upgrade engine)
----------------------------------------

Candidate results that would upgrade a conditional/conjecture:

1. **SL-1 (would upgrade C7 toward [PROVEN] or [REFUTED]).** *Statement:* every Structure
   in the corpus's instantiated domains is exhibited as residual-Structure of some
   prior primitive difference (no carrier-Structure that is not itself the residual of
   an earlier difference). *Strengthens:* removes the OPEN tag on the §9 hypothesis /
   the PD-priority reading. *Difficulty:* looks hard — its closing edge is red-team
   Test 3, currently resolved only carrier-first; a counterexample hunt (a carrier
   that is demonstrably not a residual) should run first. *Checkable:* Lean + prose.

2. **SL-2 (would close the dual-`Real₀` gap, hardening C1/C3).** *Statement:* a
   refinement map `Real0Strat → Real0` exhibiting `carrierStructure` and
   `residualStructure` as the `Structure` channel and `primitiveDifference` as the
   `PrimitiveDifference` channel, with the canonical descent lemmas preserved.
   *Strengthens:* makes the stratified and canonical roots provably one object.
   *Difficulty:* looks standard. *Checkable:* Lean. (PL-000c-3.)

3. **SL-3 (historical note, 2026-06-19; not a build of this deposit).** An earlier
   draft recorded that `OmegaCosmology` would import the FOC layer and
   `Ontology.Anomalon`. Those modules are not in this deposit, and
   `lake build OmegaCosmology` is not a target here. (PL-000c-4 stays a note, not a
   theorem of this package.)

4. **SL-4 (new carrier-origin audit).** Audit whether Support, Boundary, Address,
   Orientation, Comparison, Multiplicity, Persistence, Witnessability, Zero/nonzero,
   Inside/outside, Mark/trace, and Repeatability derive from Primitive Difference +
   Structure, must be named candidate primitives, or remain unknown Matryoshka layers.
   *Strengthens:* C13 and the §2.2 carrier-origin boundary. *Checkable:* prose +
   Lean status ledger (`PreCarrierAuditQuestion`).

5. **SL-5 (new unary/non-binary markability audit).** Test whether `UnaryAddressability` or any modal operator that does not expose an `Address → Mark → Prop` relation can support represented difference without reconstructing a carrier skeleton. *Strengthens:* C14 and §2.3. *Checkable:* Lean + prose. (PL-SPK-COSMO-003-4.)
6. **SL-6 (new Anomalon lift-preservation audit).** Specify the preservation witness required before a terminal residual can license an actual lift rather than only a lift request. *Strengthens:* C15 and §2.4. *Checkable:* Lean + prose. (PL-000c-7.)
7. **SL-7 (new MKS translation audit).** Exhibit equivalent translations into `MinimalKnowableSystem` for concrete Omega packets/domains, or identify which role fails. *Strengthens:* C16 and §2.5. *Checkable:* Lean + Rust/prose fixtures. (PL-000c-9.)
8. **SL-8 (new quantitative survivor bridge).** Connect `SurvivesLocalGlobalDescent` to the concrete finite diagnostics `Φ₁ > 0` and `Γ₂ = 0` in the active finite-window certificate layer. *Strengthens:* C17 and §2.6. *Checkable:* Lean + finite certificate fixtures. (PL-000c-11.)

Lineage
-------

- v0.1 (June 2026) initial pre-print → v0.1.1 (2026-06-19) hygiene pass → v0.1.2 (2026-06-19) carrier-origin boundary pass → v0.1.3 (2026-06-20) addressability threshold + Anomalon restart-boundary pass → v0.1.4 (2026-06-20) Minimal Knowable System pass → v0.1.5 (2026-06-20) Surviving Primitive Difference pass. Header
  `status` is canonical; the §Changelog records the lineage.

<!-- claim-id-body-only-sync:begin -->

Body-only ID sync (packaging)
-----------------------------

**AuthorityEffect:** None. Packaging hygiene; no OPEN→PROVED.

| ID | Claim | Type | Status |
|---|---|---|---|
| COSMO-002 | Body claim-shaped ID registered for bijection packaging only; OPEN; not upgraded | OPEN | packaging |

<!-- claim-id-body-only-sync:end -->

## Named regression entry points

These checks exercise the bundled finite models; they do not close the ledger's OPEN or external obligations.

- `code/tests/test_anomalon_boundary.py::test_minimal_knowable_system_completeness`
- `code/tests/test_anomalon_boundary.py::test_cochain_complex_explicit_matrix_computation`

```

## `atlas/archive/070_pea/180_the_anomalon_boundary/the_anomalon_boundary_math_spine.json`

- original: `atlas/archive/070_pea/180_the_anomalon_boundary/the_anomalon_boundary_math_spine.json`
- sha256: `0b22c034ddcf99186c7d90e314b08b86a4b0e64bca016f98d7f95f4558d10592`
- words: 1

```json
{"manuscript":"the_anomalon_boundary_monograph.md","occurrences":[{"ast_path":"/blocks/77/c/85","equation_key":"E0001","math_type":"InlineMath"},{"ast_path":"/blocks/104/c/74","equation_key":"E0002","math_type":"InlineMath"},{"ast_path":"/blocks/105/c/10","equation_key":"E0003","math_type":"InlineMath"}],"paper_id":"f27e0879-92f4-4c20-933c-78e93f1c4d82","schema":"omega.math-spine.v1","truth_status":"not_assessed_by_conversion"}

```

## `atlas/archive/070_pea/180_the_anomalon_boundary/the_anomalon_boundary_math_spine.md`

- original: `atlas/archive/070_pea/180_the_anomalon_boundary/the_anomalon_boundary_math_spine.md`
- sha256: `9128c1d1e8a544859e655b16d303fc919134bd7fa436fef80351317cbed33611`
- words: 116

```markdown
# Canonical math spine

The Anomalon Boundary: Primitive Difference, Structure, and the Authority Boundary of Meaning

Each entry is an expression, not a standalone truth assertion. Domains, assumptions, and quantified statements belong to its linked manuscript context and claim ledger. The build requires every occurrence to agree with this spine before conversion. Equation IDs persist when an entry is edited; content hashes and edition bindings change.

Formalization status: not inferred from LaTeX. Existing Lean results cover only the statements identified in the manuscript and claim ledger. No generated proof is asserted.

## E0001 {#90031bbe-ef3d-5e3a-8028-12bf8ac21eb7}

$$
\Delta_\Lambda > 0
$$

## E0002 {#022bdb9b-9117-5a4c-81a3-bdaf8fb1abc5}

$$
d^1 d^0 = 0
$$

## E0003 {#a4bb4b37-6e75-5fd5-b4f2-61f9c68d28a4}

$$
h \in C^1
$$


```

## `atlas/archive/070_pea/180_the_anomalon_boundary/the_anomalon_boundary_monograph.md`

- original: `atlas/archive/070_pea/180_the_anomalon_boundary/the_anomalon_boundary_monograph.md`
- sha256: `671290551d67c60338b10d2c4df58b0a821b38c7be0798ff39564473ff7b81f4`
- words: 4963

```markdown
<div align="center"># The Anomalon Boundary: Primitive Difference, Structure, and the Authority Boundary of Meaning</div>
<div align="center">Jeremy H. Carroll</div>
<div align="center">2026-10-23</div>
<div align="center">Version 2.1.1</div>

## Abstract

This note states the root authority boundary used by the the finite obstruction framework in its most cautious form. It does not claim that ordinary language, computation, repeatable-engagement protocols, probability, geometry, or infinity are root primitives. It claims that every authoritative claim must descend to primitive difference, structure, or typed refusal.

The proposed root boundary is:

``​`text
Real_0 = Primitive Difference union Structure
``​`

where primitive difference is obstruction itself, and structure is what persists, composes, stabilizes, records, or results from obstruction.

## Context

**Relation to PaperFOC000:** PaperFOC000c states the root boundary. PaperFOC000 supplies the finite obstruction calculus that operates once a bounded carrier/window and observer discipline have been declared.

0. Program Statement

This paper is not an attempt to add another theory of everything to the existing catalog. A theory of everything typically begins inside inherited representation layers — space, time, object, coordinate, computation, probability, continuum, Hilbert space — and then tries to make those layers total.

The Anomalon program begins earlier.

It asks which claims have authority before any inherited representation layer is allowed to speak as root. Its proposed answer is deliberately small:

``​`text
Real_0 = Primitive Difference union Structure
``​`

Primitive Difference is obstruction itself. Structure is what persists, composes, stabilizes, records, or results from obstruction.

Everything else is downstream. Time, space, coordinate, computation, probability, geometry, finiteness, infinity, and Hilbert space may become useful typed structures, observers, interfaces, lifts, or residual packets. None has authority solely because a tradition, notation, or institution can represent it.

The purpose of the the finite obstruction framework is therefore not to generate persuasive explanations. It is to compose representation-layer marks or traces into packets, descend those packets to primitive differences, test for structure, and terminalize the result as certified, repaired, lifted, stabilized, refused, no-rule, budget-unknown, or unresolvable residual.

This is a calculus of meaning, truth, and real possibility. It is also a firewall against unverified assertion: claims made without licensed descent, witness, or empirical ground.

PaperFOC000 supplies the finite degree-1 descent window. PaperFOC000a shows that lawful observer geometry need not be scalar. PaperFOC000b defines the observer object relative to which a defect is measured and terminalized. PaperFOC000c states the root authority boundary that makes those papers part of one program.

0.1 Anti-TOE Boundary

This is not a theory of everything. It is an authority calculus for deciding what any theory, model, representation, fantasy, computation, measurement, or cosmology must provide before it can claim truth. It establishes the boundary of what must be shown under descent before representation-layer structures can assert authority.

0.2 Why This Matters

Mean-field reasoning, fluent language models, and persuasive theories share one failure mode: they let a representation assert authority without a witnessed descent. Anyone building a verifier, an evaluator, or a safety gate needs a precise line between *a claim that has earned terminal authority* and *a claim that has only been represented well*. This note states that line in its most cautious form, so downstream papers and code can cite one checkable boundary instead of re-deriving it.

0.3 Related Work and Positioning

The nearest neighbors are internal: PaperFOC000 (finite obstruction calculus), PaperFOC000a (non-scalar observer geometry), and PaperFOC000b (the observer object) supply the machinery this note sits beneath; Papers 024 (the Authority Firewall), 027 (Finite Authority and Non-Terminal Computation), and 031 (the Authority Gap) develop the evidence-versus-authority separation this boundary formalizes. Mathematically the lineage is obstruction theory read computationally and finitely, alongside the sheaf-theoretic account of contextuality (Abramsky & Brandenburger, *The Sheaf-Theoretic Structure of Non-Locality and Contextuality*, New J. Phys. **13** (2011), arXiv:1102.0264), where contextuality is exactly an obstruction to a global section; the contribution here is not new homology but an explicit *authority* discipline laid over it. The note does not compete with theories of everything — it states what any such theory must show under descent before it can claim truth.

1. What Is Real? What Is Truth? What Are You? Who Are You?

A representation is not real solely because it can be named, counted, drawn, predicted, or used. A mark becomes authority-bearing only after it descends to Primitive Difference, Structure, or typed refusal.

A Shannon bit is therefore not root-real. It is a representation-layer counting unit over a declared distinction protocol. It may be useful after a packet declares what is being distinguished, who is observing, how the distinction descends, and what structure persists. Without that descent, the bit is only a mark in a coding scheme.

The void is not root-real either. Absence-language can be useful as refusal, boundary, missing support, or zero residual, but the word `void` does not name a primitive thing. If a supposed void makes a difference, the difference is what enters the calculus. If it leaves no primitive difference and no structure, it carries no positive authority.

The phrase `quantum field` is not a root object in this ontology. It can appear only inside a representation-layer packet, and the phrase itself has no root authority. A packet that uses such notation must still declare its carrier, observer, primitive differences, witnesses, residuals, repeatable-engagement conditions, and terminal status.

Truth is terminalized structure under declared witness conditions. It is not fluency, consensus, institutional permission, prediction success by itself, or the ability to write a symbol. Truth is what remains after a claim packet has been forced through descent and has received a licensed terminal status.

What are you? At this boundary, you are not a primitive essence. You are a stabilized structure that receives representation-layer marks or traces, composes claim packets, tests primitive differences, records witnesses, and terminalizes what can be terminalized.

Who are you? You are an identity only where certified non-difference preserves a structure across the relevant comparisons. Identity is not assumed. It is witnessed.

2. Boundary Statement

The root vocabulary is deliberately small:

``​`text
PrimitiveDifference
Structure
Obstruction
Carrier
Observer
Witness
Residual
TerminalStatus
``​`

Terms such as time, space, coordinate, Hilbert space, computation, probability, triangle, infinity, and finiteness are not root primitives. They may enter as typed structures, interfaces, lifts, observers, or residual packets. They have no authority solely because they can be represented.

This distinction matters because language can promote representation into authority without a witness. The Anomalon boundary forbids that promotion.

2.1 Stratified Boundary: Carrier-Structure and Residual-Structure

The union in `Real_0 = Primitive Difference union Structure` is a typed coproduct, not a set union and not a derivation:

``​`text
Real_0 = Primitive Difference  ⊔  Structure
``​`

The `⊔` joins two independently posited reality channels (Axiom 0 and Axiom 1). At the root it asserts no reduction of one channel to the other — neither is a root primitive built from the other — and no origin of either. It is an authority-descent boundary, not a generation chain. The definability ladder below refines the `Structure` channel internally; whether that channel reduces to Primitive Difference is the open conjecture of §9, not a root assertion.

The word `Structure` carries two typed senses that must not be conflated, because they sit on opposite sides of the difference operator:

- **Carrier-Structure** is a declared carrier together with its local-state assignments — the `Source` of a primitive difference, the cochain `C^0` over a finite carrier. It is a declared precondition of any primitive difference: the coboundary `d_0 : C^0 -> C^1` is undefinable without it, and no relata-free difference is admissible.
- **Residual-Structure** is what a primitive difference produces — the quotient `Q^1 = C^1 / im(d_0)` and whatever persists, composes, stabilizes, or records downstream.

The dependency is therefore the acyclic ladder

``​`text
carrier-Structure  ->  primitive difference  ->  residual-Structure
``​`

with no closing edge: the carrier-Structure that grounds a difference is never the residual-Structure that the difference produces. The apparent circle — structure needs difference, difference needs structure — is blocked at the current formal layer by distinguishing carrier-Structure from residual-Structure. This establishes carrier-first definability, not difference-first origin.

This boundary mints no authority. A nonzero primitive-difference class (`Q^1 != 0`) is not authority, and membership in either channel is not authority. Authority is earned only at the terminalized finite descent.

`OmegaCosmology.Ontology.Real0` in this deposit is a two-constructor inductive. `OmegaCosmology.Ontology.Anomalon` is not in this deposit, so the carrier-precondition typing claimed for that module is not a theorem here.

2.2 Carrier Is Not Yet Root

A carrier is not root space, not container, and not a repeatable-engagement substrate. A carrier is the first declared support structure that lets a represented difference become typeable.

This creates a live fork in the Anomalon boundary:

``​`text
Carrier-first survival:
  given a declared carrier, represented differences, residuals, and terminal statuses can be typed.

Difference-first origin:
  every carrier is itself residual from a prior primitive obstruction.
``​`

The first direction is not a theorem of this deposit: the cited carrier-first Lean names are absent. The second remains open.

Therefore the program must not say "the carrier is primitive/root." It must say: the carrier is the first witness-bearing support admitted by the current descent window. If a deeper packet shows that the carrier itself descends from a prior obstruction, then the carrier is demoted to residual structure. If no such packet is found, the carrier remains a primitive support obligation for that window.

The Anomalon boundary permits hidden lower layers. If carrier, observer, orientation, or witnessability cannot be derived, they must be named as candidate primitives rather than smuggled in as silent background.

The next Matryoshka audit asks whether each pre-carrier obligation can be derived from Primitive Difference plus Structure, must be marked as a candidate primitive, or must remain unknown:

``​`text
Support
Boundary
Address
Orientation
Comparison
Multiplicity
Persistence
Witnessability
Zero / nonzero
Inside / outside
Mark / trace
Repeatability
``​`

The disciplined boundary is now:

``​`text
No represented difference without carrier.
No authority without descent.
No ontology before witness.
``​`

The open question is sharper: is carrier itself residual structure from a deeper obstruction, or is carrier the first irreducible support obligation of any knowable difference?

2.3 SPK-COSMO Result: Carrier-First Survival and the Addressability Threshold

The SPK-COSMO-002 review (2026-06-19) evaluated the "ProtoSupport" candidate layer below `CarrierStructure`. The resulting scoped findings refine the boundary:

- **Carrier-first survival** is operationally supported: represented difference is typed over declared `CarrierStructure`.
- **Boundary-first / co-arising typed event** is the authority-safe interpretation, preventing both carrier-origin and difference-first overclaims without a witness.
- **Functional addressability** (`Address → Mark`) collapses into `CarrierSkeleton` by reconstructing directed incidence.
- **Binary addressability** (`Address → Mark → Prop`) also collapses into `CarrierSkeleton`: the witness graph of matched address/mark pairs supplies directed incidence.
- **Unary or non-binary markability/addressability** remains the next open lower-layer test only if it does not expose an address domain together with a mark domain, a selector, or an address-mark relation.

`Ontology.AddressabilityThreshold` is not in this deposit, so the collapse of functional and binary addressability is not a theorem here. The remaining open question is whether anything weaker than binary addressability remains meaningful enough to support represented difference.

This result asserts no primitive-cosmology terminalization, no difference-first origin, and no carrier primitiveness.

2.4 The Anomalon Is a Restart Boundary, Not a Beginning of Reality

The Anomalon is not the first primitive thing and not the beginning of reality. A beginning, in the metaphysical sense, invites an immediate regress: what began the beginning, what carrier held it, what distinguished it as first, and what witnessed that priority? PaperFOC000c therefore does not use beginning as an origin claim.

Two narrower meanings are admissible.

First, a beginning may be a **run-boundary**: the first admissible packet in a declared run. A run begins when a representation-layer mark is packetized under a declared carrier/window, observer, terminal target, and authority ceiling.

Second, a beginning may be a **restart after terminal obstruction**. In that sense:

``​`text
Anomalon = terminal unresolvable residual relative to S(n)
``​`

If all admitted repairs fail, and the current carrier/window cannot resolve the obstruction, the residual may terminalize as an Anomalon. The Anomalon does not solve the obstruction by itself. It permits only three lawful continuations:

``​`text

1. typed refusal: this system cannot resolve the obstruction;
2. lift request: add a licensed degree of freedom, symbol, witness, or carrier extension;
3. restart seed: re-enter the Symbol Game with the residual as the next seed.
``​`

The corrected role is therefore:

``​`text
The Anomalon is not the beginning of reality.
It is the boundary object produced when a finite authority system exhausts its admitted repairs and still contains typed obstruction.
It is the residual that forces the next question.
``​`

A fully obstructed state is also not nothing. In this calculus:

``​`text
nothing = no typed mark, no difference, no structure, no witness
all obstruction = maximal typed residual under current rules
``​`

Those are different states. If the whole current system becomes obstruction, the Anomalon is the typed remainder saying that this system cannot close itself under its current degrees of freedom. A lift may be requested only with a preservation witness; restart permission alone mints no authority.

In particular, the restart firewall distinguishes a requested lift from an authorized lift. A lift request (`LIFT_REQUEST`) records the need for extended degrees of freedom. An authorized lift transition (`LIFT_AUTHORIZED`) requires a validated `LiftPreservationWitness` with a strictly positive preservation metric ($\Delta_\Lambda > 0$) certifying that carrier extension preserves the prior state without ungrounded mutation. Without this witness, any attempt to promote an Anomalon boundary object to authority or authorize continuation fails closed.

The Lean target is `TerminalResidual` plus `AnomalonSeed`. The firewall theorem is:

``​`text
AnomalonSeed does not imply authority.
AnomalonSeed only permits typed refusal, lift request, or next-seed generation.
``​`

This makes the old Anomalon intuition a recursion boundary rather than a root ontology.

2.5 Minimal Knowability Closure

The sharper question is not where the universe began. The authority-safe question is:

``​`text
What is the minimal structure a system must have for it to be knowable as a system at all?
``​`

Not physically exist. Not metaphysically exist. Be knowable, finite or infinite, by an observer capable of gauge, difference, repair, and terminal judgment.

At this boundary, beginning is not an event. Beginning is a minimal knowability closure:

``​`text
A system begins for this calculus when it has enough internal structure to support:
local state,
gauge variation,
comparison,
coboundary,
local/global mismatch,
residual,
observer cost,
and a rule for repair, refusal, or lift.
``​`

Anything below that threshold may be represented, marked, or occur in some non-terminal sense, but it is not yet a system-for-this-calculus. It cannot be measured as finite, infinite, structured, obstructed, repaired, or terminalized until those roles become jointly definable.

A Minimal Knowable System therefore contains these roles:

| Required role | If absent, what fails |
|---|---|
| Carrier/support | no local assignment |
| Local state | no represented difference |
| Gauge | no removable artifact |
| Coboundary / primitive difference | no primitive difference |
| Local/global comparison | no local/global defect |
| Quotient residual | no irreducible residual |
| Closure defect | no local/global defect |
| Observer norm / cost | no obstruction mass |
| Terminal rule | no authority boundary |
| Continuation rule | no continuation under unresolved obstruction |

**Scope Qualification.** The ten-role Minimal Knowable System is a proposed interface specification for systems to be terminalizable under this finite obstruction calculus. Its Boolean completeness check verifies whether a candidate system populates all ten declared interface slots within this calculus; it does not demonstrate or claim that these roles are ontologically necessary for knowability in general.

The safe claim is:

``​`text
Any system knowable under the Omega/Anomalon calculus must instantiate this minimal structure, or an equivalent translation of it.
``​`

The unsafe overclaim is:

``​`text
Anything lacking this cannot exist.
``​`

PaperFOC000c does not make that overclaim. It claims only that anything lacking this role-complete package cannot be admitted as a knowable, terminalizable system under this calculus.

This also gives the non-teleological obstruction-management rule:

``​`text
Obstruction cannot vanish without an explicit coboundary repair.
It must be repaired, quotiented, dissipated, lifted, recorded, or refused.
``​`

This is not a physics-first thermodynamic axiom. It is the abstract persistence condition for knowability: a system that cannot transform obstruction cannot remain terminally coherent as a system-for-this-calculus. Physical thermodynamics may be one representation-layer realization of that rule, not its root authority.

This reframes the Anomalon again. The Anomalon is the typed failure of closure inside a Minimal Knowable System. It says:

``​`text
The current system is not closed under its own rules.
``​`

Then the only lawful continuations remain refusal, lift request, or restart with the residual as seed.

The Lean target is `MinimalKnowableSystem`: a role-complete package plus an impossibility table showing what fails when each required role is removed. Its firewall theorem states that an MKS witness mints no metaphysical totality claim.

2.6 Surviving Primitive Difference

Primitive Difference was the right starting point because it is the first place where `local = global` can fail meaningfully. The failure, however, has to be classified with respect to an explicit finite boundary complex with verified coboundary composition $d^1 d^0 = 0$.

For an individual 1-cochain discrepancy $h \in C^1$:

``​`text
If h is exact (h = d^0 alpha in im(d^0)):
  its quotient residual vanishes: [h] = 0 in H^1.
  d^1 h = d^1 d^0 alpha = 0 forces Gamma_2 = 0.
  local = global after gauge.
  no survivor remains; it vanishes as gauge.
  (Note: [h] = 0 in H^1 describes this cochain; it does not assert that H^1 = 0 as a whole group.)

If Gamma_2 = ||d^1 h||_1 > 0:
  local data does not close (d^1 h != 0).
  the system exhibits active incoherence.
  it is not a stable obstruction.

If d^1 h = 0 (Gamma_2 = 0) and [h] != 0 in H^1:
  local data is closed, but not globally exact.
  local consistency exists, but no global gauge removes it.
  this is the first stable survivor.
``​`

Thus the beginning of knowable structure is not arbitrary primitive difference. It is primitive difference that survives local-to-global descent:

``​`text
Surviving Primitive Difference = closed non-exact primitive difference
``​`

Equivalently:

``​`text
If the failure is exact, it vanishes as gauge.
If the failure is not closed, it is active incoherence.
If the failure is closed but non-exact, it survives as structure.
``​`

This is the controlled crack. If local always equals global, there is no survivor. If local never closes, there is no stable system. Structure begins in the middle: local consistency with global non-removability.

`Ontology.SurvivingPrimitiveDifference` is not in this deposit. The finite statements proved here are in `lean4/FiniteBoundary.lean`: the three flag classifications, the integer cycle coboundary, the witness `applyD0 2 0 1 = (-2, 1, 1)`, the proof that `(1, 1, 1)` is not a coboundary, and the filled-triangle curvature `d1(1,0,0) = 1`. Python `CochainComplex.analyze_defect` checks the same carriers. This is not a general theorem that `H¹ = 0`, and it is not a proof of cosmic origin.

## 3. Compact Axiom Set

The compact axiom set is:

``​`text
Axiom 0: Primitive Difference is real.
Axiom 1: Structure is real.
Axiom 2: All claims must descend to Primitive Difference, Structure, or typed refusal.
Axiom 3: No representation layer has authority by default.
Axiom 4: Truth is terminalized structure under declared witness conditions.
``​`

In Lean, this is encoded as explicit data in `OmegaCosmology.Ontology` inside `lean4/OntologyBasic.lean`, not as global kernel axioms. `OmegaCosmology.Ontology.Anomalon` is not in this deposit. The §9 working hypothesis stays an open conjecture.

4. Derived Vocabulary

The downstream vocabulary is interpreted as follows:

``​`text
time        = structure/order over differences
space       = structure/carrier over differences
object      = stabilized structure
identity    = certified non-difference
truth       = terminalized structure of a claim
meaning     = descent relation from representation-layer marks/traces to structure
fantasy     = representation-layer structure
bullshit    = unlicensed claim with no care for truth/meaning/possibility
mathematics = structured fantasy with high compression and witness discipline
computation = representation-layer structure with transition rules
``​`

These definitions are not licenses to overclaim. They are audit hooks. A repeatable-engagement claim still needs declared engagement conditions. A mathematical claim still needs witness discipline. A computation still needs declared transition rules. A fantasy may be meaningful as representation, but it receives no authority without descent.

5. Claim Protocol

The system target is:

``​`text
Given representation-layer marks or traces, compose a packet.
Given a packet, find its primitive differences.
Given primitive differences, test for structure.
Given structure, certify, repair, lift, compose, stabilize, or refuse.
``​`

The terminal statuses are:

``​`text
certified
repaired
lifted
stabilized
refused
noRule
budgetUnknown
``​`

The positive statuses are authority-bearing only when descent has been witnessed. The negative statuses are not failures of rigor. They are typed refusals that prevent representation from masquerading as truth.

6. The Core Formal Obligation

The core boundary principle is:

``​`text
NoAuthorityWithoutDescent:
  A claim has no terminal authority unless it descends to
  PrimitiveDifference, Structure, or typed refusal.
``​`

The corresponding Lean theorem is:

``​`lean
theorem no_authority_without_descent
    (packet : ClaimPacket)
    (h : packet.HasAuthority) :
    packet.DescendsToReal0
``​`

**Claim type: [POLICY RULE]** (`OmegaCosmology.Ontology.no_authority_without_descent`).
This theorem is a policy invariant by construction. Because `HasAuthority` is defined definitionally as `DescendsToReal0 ∧ Authoritative`, the theorem extracts the first conjunct. It does not verify an algorithmic descent procedure or evaluate packet data; it establishes the formal policy definition that representation alone cannot possess authority. The term 'verified descent' is reserved for an executed certificate check against concrete packet data.

To ensure that the policy object is consistent and not vacuously uninhabited, `AnomalonAxiomSet` restricts its quantifiers to `ValidatedClaimPacket` (claim packets certified to be terminalized and whose authoritative status implies descent), and exhibits a concrete verified inhabitant `defaultAnomalonAxioms`.

**Falsifiability.** This boundary fails if a single claim can be exhibited that carries terminal authority while descending to none of Primitive Difference, Structure, or a typed refusal — that is, if some representation-layer mark is shown to be authority-bearing with no witnessed descent. No such claim is admissible under the Lean encoding.

**Reproducibility.** The Lean in this deposit is `lean4/`. `py -3.12 verify_deposit.py --lean --test code/tests/test_anomalon_boundary.py` builds that package and checks the axiom census. An external copy under `lean4/quantum_mechanics/` is not part of this deposit.

7. Finite Descent Is an Authority Protocol

Finiteness is not root ontology. Finiteness is the access discipline for bounded observers and machines. A finite packet is how a local observer earns the right to speak about structure.

This avoids two errors:

1. treating infinite language as a superior root primitive;
2. treating finite implementation as the whole of reality.

The the finite obstruction framework uses finite descent because humans and machines receive claims as finite packets, not because only finite things can be real.

8. Intelligence Boundary

The Anomalon boundary also forces a definition of intelligence.

In the present public discourse, intelligence is often confused with prediction, fluency, speed, tool use, autonomy, or domination. Those are not intelligence at the root. They are behaviors inside representation layers. They may be useful. They may also be bullshit engines when they produce claims without descent, witness, or care for truth.

The Anomalon definition is stricter:

``​`text
Intelligence is the capacity to convert representation-layer marks or traces into meaningful packets,
descend those packets to Primitive Difference and Structure,
and terminalize the result without pretending.
``​`

An intelligent system must be able to:

``​`text
receive representation-layer marks or traces
compose a packet
declare the observer
identify primitive differences
detect structure
separate representation from authority
test repair, lift, stabilization, or refusal
return a terminal status
record residuals without hiding them
discover candidate primitives when descent fails
``​`

This definition is intentionally hostile to bullshit. A system that generates fluent claims without declared witness conditions is not intelligent in this sense. It is a proposal engine. It may be useful, but it has no terminal authority.

A simple object already shows the problem. Ask: what is a potato?

A potato may be a botanical tuber, a food object, a genetic lineage, a chemical energy store, an agricultural commodity, a legal category, a word in a language, a thing in a recipe, a thing that sprouts, a thing that rots, or an object of perception. None of these alone is “the potato” with root authority. Each is a structure seen under an observer. To know what a potato is, the system must declare the carrier, observer, comparison rules, identity conditions, persistence conditions, and terminalizer.

Therefore the question is not answered by naming. It is answered by descent.

``​`text
potato-as-botanical-structure
potato-as-food-structure
potato-as-market-structure
potato-as-language-structure
potato-as-perceived-object
``​`

Each packet may terminalize differently. The truth is not a single word. The truth is the terminalized structure of the claim under declared witness conditions.

This is why AGI and ASI discourse is mostly premature. A system that cannot say what kind of structure a potato is, under what observer, with what identity and persistence conditions, has no business claiming general intelligence. A system that cannot refuse an unlicensed question is not superintelligent. It is unsafe at the level of meaning.

Under the Anomalon boundary:

``​`text
AGI = broad packetization and descent across many representation layers.
ASI = generalized truthful terminalization across representation layers,
      including discovery of missing primitives and typed refusal of bullshit.
``​`

ASI is not “a machine that answers everything.” It is a system that does not fake answers. It composes, descends, repairs, lifts, stabilizes, or refuses. It knows when a claim lacks authority. It can say noRule. It can say budgetUnknown. It can say unresolvableResidual. It can say: this representation has not earned truth.

That is intelligence under Primitive Difference and Structure.

9. Working Hypothesis

The working cosmological hypothesis is:

``​`text
Structure is residual from failed, stabilized, or transformed obstruction removal.
``​`

**Claim type: [CONJECTURE / OPEN]** (PL-000c-1). This is the residual-Structure sense of §2.1 only. The stronger claim that residual-Structure exhausts all Structure — equivalently, that primitive difference is ontologically prior — is a declared open conjecture, not a theorem. Its discharge must begin carrier-first and must close red-team obligations Test 3 (difference precedes the relata) and Test 4 (cohomology presupposes its carrier). Carrier-first typeability, by contrast, is type-enforced (§2.1); carrier-origin/fundamentality is not (§2.2).

This note does not promote that hypothesis into a finished repeatable-engagement theorem. It records the witness path required before it earns repeatable-engagement authority:

``​`text
declare carrier
declare primitive differences
detect residual
test persistence
test composition
test stabilization
certify repeatable engagement
terminalize the claim
``​`

That is the Anomalon boundary.

10. What This Does Not Claim

- It does not claim a total cosmology, an exhaustive repair, or a replacement for repeatable-engagement domain models. `[SCOPE FENCE]`
- It does not claim that Primitive Difference is ontologically prior to Structure; the residual-exhausts-Structure / PD-prior reading of §9 is a declared open conjecture (PL-000c-1), not a theorem. ``OPEN``
- It does not claim that carrier is primitive/root; carrier is a declared support obligation until a carrier-origin witness says otherwise (§2.2). ``OPEN``
- It mints no authority on either reality channel: a nonzero primitive-difference class is not authority, and Structure-membership is not authority (§2.1). `[SCOPE FENCE]`
- It does not claim that the Anomalon is the first primitive thing or the beginning of reality; it is a terminal residual/restart boundary, and restart permission mints no authority (§2.4). `[SCOPE FENCE / FIREWALL]`
- It does not claim that anything lacking Minimal Knowable System roles cannot exist; it claims only that such a thing is not admitted as a knowable, terminalizable system under this calculus (§2.5). `[SCOPE FENCE]`
- It does not claim that arbitrary primitive difference is already structure; exact difference vanishes as gauge, active non-closure is not stable, and only closed non-exact difference is a survivor under this calculus (§2.6). `[SCOPE FENCE / FIREWALL]`
- It does not claim finiteness or infinity as root ontology; finiteness is an access discipline (§7). `[SCOPE FENCE]`
- The downstream-vocabulary entries of §4 are audit hooks, not derivations of those notions. `[DEFINITION]`

Changelog

The notes below record earlier drafts. The Lean module names they mention are not files in this deposit.

Version Note: v1.5 (2026-06-20):**Added §2.6, the Surviving Primitive Difference hinge; synchronized the Lean `SurvivingPrimitiveDifference` closed/non-exact survivor theorems with the claim/proof ledgers.
Version Note: v1.4 (2026-06-20):** Added §2.5, the Minimal Knowable System / minimal knowability closure thesis; synchronized the Lean `MinimalKnowableSystem` role table and metaphysical-totality firewall with the claim/proof ledgers.
Version Note: v1.3 (2026-06-20):**Added §2.3, the functional/binary addressability collapse threshold, and §2.4, the Anomalon restart-boundary doctrine; synchronized the Lean `TerminalResidual` / `AnomalonSeed` firewall and the claim/proof ledgers.
Version Note: v1.2 (2026-06-19):** Added §2.2, "Carrier Is Not Yet Root"; split carrier-first typeability from the still-open difference-first carrier-origin claim; added the Matryoshka pre-carrier audit; and synchronized the Lean carrier-origin witness firewall.
Version Note: v1.1 (2026-06-19):**Stratified the root boundary into carrier-Structure and residual-Structure (§2.1); declared the union a typed coproduct that mints no authority; fenced the PD-priority reading of §9 as an open conjecture; added the Lean reference `Ontology.Anomalon` and the carrier-first discharge of red-team Tests 3 and 4 (`FOC.RedTeamDischarge`, axiom-free); added the why-this-matters, related-work, falsifiability, reproducibility, and does-not-claim elements; created the per-paper Claim Ledger. Hygiene pass (Improver → Adversary).
Version Note: v1 (June 2026):** Initial pre-print.

> **Pedagogical Crosswalk Notice:** Streamlined pedagogical exposition for this kernel is provided under [`100_mathematical_foundations/`](../100_mathematical_foundations/). This monograph remains the primary mathematical home.


Claim-ID body index (packaging)

| ID | Home |
|---|---|
| `C1` | sibling `002_the_anomalon_boundary_claim_ledger.md` |
| `C2` | sibling `002_the_anomalon_boundary_claim_ledger.md` |
| `C3` | sibling `002_the_anomalon_boundary_claim_ledger.md` |
| `C4` | sibling `002_the_anomalon_boundary_claim_ledger.md` |
| `C5` | sibling `002_the_anomalon_boundary_claim_ledger.md` |
| `C6` | sibling `002_the_anomalon_boundary_claim_ledger.md` |
| `C7` | sibling `002_the_anomalon_boundary_claim_ledger.md` |
| `C8` | sibling `002_the_anomalon_boundary_claim_ledger.md` |
| `C9` | sibling `002_the_anomalon_boundary_claim_ledger.md` |
| `C10` | sibling `002_the_anomalon_boundary_claim_ledger.md` |
| `C11` | sibling `002_the_anomalon_boundary_claim_ledger.md` |
| `C12` | sibling `002_the_anomalon_boundary_claim_ledger.md` |
| `C13` | sibling `002_the_anomalon_boundary_claim_ledger.md` |
| `C14` | sibling `002_the_anomalon_boundary_claim_ledger.md` |
| `C15` | sibling `002_the_anomalon_boundary_claim_ledger.md` |
| `C16` | sibling `002_the_anomalon_boundary_claim_ledger.md` |
| `C17` | sibling `002_the_anomalon_boundary_claim_ledger.md` |
| `COSMO-002` | sibling `002_the_anomalon_boundary_claim_ledger.md` |


```

## `atlas/archive/070_pea/180_the_anomalon_boundary/the_anomalon_boundary_monograph.tex`

- original: `atlas/archive/070_pea/180_the_anomalon_boundary/the_anomalon_boundary_monograph.tex`
- sha256: `53b3187070243743e7223cda4625214371c416c30fab186a112d845e106b158c`
- words: 5426

```tex
% manuscript-sha256: 671290551d67c60338b10d2c4df58b0a821b38c7be0798ff39564473ff7b81f4
% spine-sha256: 9128c1d1e8a544859e655b16d303fc919134bd7fa436fef80351317cbed33611
% Options for packages loaded elsewhere
\PassOptionsToPackage{unicode}{hyperref}
\PassOptionsToPackage{hyphens}{url}
\documentclass[
  10pt,
]{article}
\usepackage{xcolor}
\usepackage[margin=1in]{geometry}
\usepackage{amsmath,amssymb}
\setcounter{secnumdepth}{-\maxdimen} % remove section numbering
\usepackage{iftex}
\ifPDFTeX
  \usepackage[T1]{fontenc}
  \usepackage[utf8]{inputenc}
  \usepackage{textcomp} % provide euro and other symbols
\else % if luatex or xetex
  \usepackage{unicode-math} % this also loads fontspec
  \defaultfontfeatures{Scale=MatchLowercase}
  \defaultfontfeatures[\rmfamily]{Ligatures=TeX,Scale=1}
\fi
\usepackage{lmodern}
\ifPDFTeX\else
  % xetex/luatex font selection
\fi
% Use upquote if available, for straight quotes in verbatim environments
\IfFileExists{upquote.sty}{\usepackage{upquote}}{}
\IfFileExists{microtype.sty}{% use microtype if available
  \usepackage[]{microtype}
  \UseMicrotypeSet[protrusion]{basicmath} % disable protrusion for tt fonts
}{}
\makeatletter
\@ifundefined{KOMAClassName}{% if non-KOMA class
  \IfFileExists{parskip.sty}{%
    \usepackage{parskip}
  }{% else
    \setlength{\parindent}{0pt}
    \setlength{\parskip}{6pt plus 2pt minus 1pt}}
}{% if KOMA class
  \KOMAoptions{parskip=half}}
\makeatother
\usepackage{color}
\usepackage{fancyvrb}
\newcommand{\VerbBar}{|}
\newcommand{\VERB}{\Verb[commandchars=\\\{\}]}
\DefineVerbatimEnvironment{Highlighting}{Verbatim}{commandchars=\\\{\}}
% Add ',fontsize=\small' for more characters per line
\newenvironment{Shaded}{}{}
\newcommand{\AlertTok}[1]{\textcolor[rgb]{1.00,0.00,0.00}{\textbf{#1}}}
\newcommand{\AnnotationTok}[1]{\textcolor[rgb]{0.38,0.63,0.69}{\textbf{\textit{#1}}}}
\newcommand{\AttributeTok}[1]{\textcolor[rgb]{0.49,0.56,0.16}{#1}}
\newcommand{\BaseNTok}[1]{\textcolor[rgb]{0.25,0.63,0.44}{#1}}
\newcommand{\BuiltInTok}[1]{\textcolor[rgb]{0.00,0.50,0.00}{#1}}
\newcommand{\CharTok}[1]{\textcolor[rgb]{0.25,0.44,0.63}{#1}}
\newcommand{\CommentTok}[1]{\textcolor[rgb]{0.38,0.63,0.69}{\textit{#1}}}
\newcommand{\CommentVarTok}[1]{\textcolor[rgb]{0.38,0.63,0.69}{\textbf{\textit{#1}}}}
\newcommand{\ConstantTok}[1]{\textcolor[rgb]{0.53,0.00,0.00}{#1}}
\newcommand{\ControlFlowTok}[1]{\textcolor[rgb]{0.00,0.44,0.13}{\textbf{#1}}}
\newcommand{\DataTypeTok}[1]{\textcolor[rgb]{0.56,0.13,0.00}{#1}}
\newcommand{\DecValTok}[1]{\textcolor[rgb]{0.25,0.63,0.44}{#1}}
\newcommand{\DocumentationTok}[1]{\textcolor[rgb]{0.73,0.13,0.13}{\textit{#1}}}
\newcommand{\ErrorTok}[1]{\textcolor[rgb]{1.00,0.00,0.00}{\textbf{#1}}}
\newcommand{\ExtensionTok}[1]{#1}
\newcommand{\FloatTok}[1]{\textcolor[rgb]{0.25,0.63,0.44}{#1}}
\newcommand{\FunctionTok}[1]{\textcolor[rgb]{0.02,0.16,0.49}{#1}}
\newcommand{\ImportTok}[1]{\textcolor[rgb]{0.00,0.50,0.00}{\textbf{#1}}}
\newcommand{\InformationTok}[1]{\textcolor[rgb]{0.38,0.63,0.69}{\textbf{\textit{#1}}}}
\newcommand{\KeywordTok}[1]{\textcolor[rgb]{0.00,0.44,0.13}{\textbf{#1}}}
\newcommand{\NormalTok}[1]{#1}
\newcommand{\OperatorTok}[1]{\textcolor[rgb]{0.40,0.40,0.40}{#1}}
\newcommand{\OtherTok}[1]{\textcolor[rgb]{0.00,0.44,0.13}{#1}}
\newcommand{\PreprocessorTok}[1]{\textcolor[rgb]{0.74,0.48,0.00}{#1}}
\newcommand{\RegionMarkerTok}[1]{#1}
\newcommand{\SpecialCharTok}[1]{\textcolor[rgb]{0.25,0.44,0.63}{#1}}
\newcommand{\SpecialStringTok}[1]{\textcolor[rgb]{0.73,0.40,0.53}{#1}}
\newcommand{\StringTok}[1]{\textcolor[rgb]{0.25,0.44,0.63}{#1}}
\newcommand{\VariableTok}[1]{\textcolor[rgb]{0.10,0.09,0.49}{#1}}
\newcommand{\VerbatimStringTok}[1]{\textcolor[rgb]{0.25,0.44,0.63}{#1}}
\newcommand{\WarningTok}[1]{\textcolor[rgb]{0.38,0.63,0.69}{\textbf{\textit{#1}}}}
\usepackage{longtable,booktabs,array}
\usepackage{calc} % for calculating minipage widths
% Correct order of tables after \paragraph or \subparagraph
\usepackage{etoolbox}
\makeatletter
\patchcmd\longtable{\par}{\if@noskipsec\mbox{}\fi\par}{}{}
\makeatother
% Allow footnotes in longtable head/foot
\IfFileExists{footnotehyper.sty}{\usepackage{footnotehyper}}{\usepackage{footnote}}
\makesavenoteenv{longtable}
\setlength{\emergencystretch}{3em} % prevent overfull lines
\providecommand{\tightlist}{%
  \setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}
% Academic LaTeX preamble for representation abundance is not physical authority.
%
% Typesetting is not evidence for any claim.
% Uses XeLaTeX for comprehensive Unicode and math font support.

\usepackage{fontspec}
\usepackage{unicode-math}
\setmainfont{Times New Roman}
\setmonofont{Cascadia Mono}[Scale=0.80]
\setmathfont{Latin Modern Math}
\usepackage{newunicodechar}
\newunicodechar{⊕}{\ensuremath{\oplus}}
\newunicodechar{⟨}{\ensuremath{\langle}}
\newunicodechar{⟩}{\ensuremath{\rangle}}
\newunicodechar{∧}{\ensuremath{\wedge}}
\newunicodechar{⊔}{\ensuremath{\sqcup}}

\usepackage{amsmath,amssymb,amsthm}
\usepackage[margin=1in]{geometry}
\usepackage{longtable,booktabs,array}
\usepackage{microtype}
\usepackage{enumitem}
\setlist{nosep,leftmargin=1.4em}

\usepackage[dvipsnames]{xcolor}
\usepackage[colorlinks=true,linkcolor=RoyalBlue,urlcolor=RoyalBlue,
            citecolor=RoyalBlue,breaklinks=true]{hyperref}
\usepackage{fvextra}
\usepackage{framed}
\fvset{breaklines=true,breakanywhere=true,fontsize=\small}
\RecustomVerbatimEnvironment{verbatim}{Verbatim}{breaklines=true,breakanywhere=true,fontsize=\small}

\AtBeginEnvironment{longtable}{\small}
\setlength{\tabcolsep}{4pt}
\renewcommand{\arraystretch}{1.15}

\providecommand{\tightlist}{%
  \setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}

\definecolor{quoterule}{gray}{0.75}
\renewenvironment{quote}
  {\begin{leftbar}\small}
  {\end{leftbar}}

\usepackage[htt]{hyphenat}
\usepackage{xurl}
\emergencystretch=3em
\sloppy
\hfuzz=0pt
\vfuzz=0pt
\hbadness=10000
\vbadness=10000

% Preserve Unicode symbols in prose and verbatim code with a local font fallback.
\newfontfamily\paperSymbolFont{Cambria Math}
\newXeTeXintercharclass\paperSymbolClass
\XeTeXcharclass"21CF=\paperSymbolClass
\XeTeXcharclass"2200=\paperSymbolClass
\XeTeXcharclass"2203=\paperSymbolClass
\XeTeXcharclass"2208=\paperSymbolClass
\XeTeXcharclass"2227=\paperSymbolClass
\XeTeXcharclass"2205=\paperSymbolClass
\XeTeXcharclass"2295=\paperSymbolClass
\XeTeXcharclass"2294=\paperSymbolClass
\XeTeXcharclass"27E8=\paperSymbolClass
\XeTeXcharclass"27E9=\paperSymbolClass
\XeTeXcharclass"1D53D=\paperSymbolClass
\XeTeXcharclass"1D54B=\paperSymbolClass
\XeTeXinterchartoks 0 \paperSymbolClass={\begingroup\paperSymbolFont}
\XeTeXinterchartoks \paperSymbolClass 0={\endgroup}
\XeTeXinterchartoks 4095 \paperSymbolClass={\begingroup\paperSymbolFont}
\XeTeXinterchartoks \paperSymbolClass 4095={\endgroup}
\XeTeXinterchartokenstate=1

% Long code identifiers in narrow table cells may break without changing tokens.
\DeclareRobustCommand{\texttt}[1]{{\paperSymbolFont\nolinkurl{#1}}}

\usepackage{bookmark}
\IfFileExists{xurl.sty}{\usepackage{xurl}}{} % add URL line breaks if available
\urlstyle{same}
\hypersetup{
  hidelinks,
  pdfcreator={LaTeX via pandoc}}

\author{}
\date{}

\begin{document}

\begin{center}
{\LARGE\bfseries The Anomalon Boundary: Primitive Difference, Structure, and the
Authority Boundary of Meaning\par}
Jeremy H. Carroll\par
2026-10-23\par
Version 2.1.1\par
\end{center}

\subsection{Abstract}\label{abstract}

This note states the root authority boundary used by the the finite obstruction framework in its most cautious form. It does not claim that ordinary language, computation, repeatable-engagement protocols, probability, geometry, or infinity are root primitives. It claims that every authoritative claim must descend to primitive difference, structure, or typed refusal.

The proposed root boundary is:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{Real\_0 = Primitive Difference union Structure}
\end{Highlighting}
\end{Shaded}

where primitive difference is obstruction itself, and structure is what persists, composes, stabilizes, records, or results from obstruction.

\subsection{Context}\label{context}

\textbf{Relation to PaperFOC000:} PaperFOC000c states the root boundary. PaperFOC000 supplies the finite obstruction calculus that operates once a bounded carrier/window and observer discipline have been declared.

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\setcounter{enumi}{-1}
\tightlist
\item
  Program Statement
\end{enumerate}

This paper is not an attempt to add another theory of everything to the existing catalog. A theory of everything typically begins inside inherited representation layers --- space, time, object, coordinate, computation, probability, continuum, Hilbert space --- and then tries to make those layers total.

The Anomalon program begins earlier.

It asks which claims have authority before any inherited representation layer is allowed to speak as root. Its proposed answer is deliberately small:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{Real\_0 = Primitive Difference union Structure}
\end{Highlighting}
\end{Shaded}

Primitive Difference is obstruction itself. Structure is what persists, composes, stabilizes, records, or results from obstruction.

Everything else is downstream. Time, space, coordinate, computation, probability, geometry, finiteness, infinity, and Hilbert space may become useful typed structures, observers, interfaces, lifts, or residual packets. None has authority solely because a tradition, notation, or institution can represent it.

The purpose of the the finite obstruction framework is therefore not to generate persuasive explanations. It is to compose representation-layer marks or traces into packets, descend those packets to primitive differences, test for structure, and terminalize the result as certified, repaired, lifted, stabilized, refused, no-rule, budget-unknown, or unresolvable residual.

This is a calculus of meaning, truth, and real possibility. It is also a firewall against unverified assertion: claims made without licensed descent, witness, or empirical ground.

PaperFOC000 supplies the finite degree-1 descent window. PaperFOC000a shows that lawful observer geometry need not be scalar. PaperFOC000b defines the observer object relative to which a defect is measured and terminalized. PaperFOC000c states the root authority boundary that makes those papers part of one program.

0.1 Anti-TOE Boundary

This is not a theory of everything. It is an authority calculus for deciding what any theory, model, representation, fantasy, computation, measurement, or cosmology must provide before it can claim truth. It establishes the boundary of what must be shown under descent before representation-layer structures can assert authority.

0.2 Why This Matters

Mean-field reasoning, fluent language models, and persuasive theories share one failure mode: they let a representation assert authority without a witnessed descent. Anyone building a verifier, an evaluator, or a safety gate needs a precise line between \emph{a claim that has earned terminal authority} and \emph{a claim that has only been represented well}. This note states that line in its most cautious form, so downstream papers and code can cite one checkable boundary instead of re-deriving it.

0.3 Related Work and Positioning

The nearest neighbors are internal: PaperFOC000 (finite obstruction calculus), PaperFOC000a (non-scalar observer geometry), and PaperFOC000b (the observer object) supply the machinery this note sits beneath; Papers 024 (the Authority Firewall), 027 (Finite Authority and Non-Terminal Computation), and 031 (the Authority Gap) develop the evidence-versus-authority separation this boundary formalizes. Mathematically the lineage is obstruction theory read computationally and finitely, alongside the sheaf-theoretic account of contextuality (Abramsky \& Brandenburger, \emph{The Sheaf-Theoretic Structure of Non-Locality and Contextuality}, New J. Phys. \textbf{13} (2011), arXiv:1102.0264), where contextuality is exactly an obstruction to a global section; the contribution here is not new homology but an explicit \emph{authority} discipline laid over it. The note does not compete with theories of everything --- it states what any such theory must show under descent before it can claim truth.

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  What Is Real? What Is Truth? What Are You? Who Are You?
\end{enumerate}

A representation is not real solely because it can be named, counted, drawn, predicted, or used. A mark becomes authority-bearing only after it descends to Primitive Difference, Structure, or typed refusal.

A Shannon bit is therefore not root-real. It is a representation-layer counting unit over a declared distinction protocol. It may be useful after a packet declares what is being distinguished, who is observing, how the distinction descends, and what structure persists. Without that descent, the bit is only a mark in a coding scheme.

The void is not root-real either. Absence-language can be useful as refusal, boundary, missing support, or zero residual, but the word \texttt{void} does not name a primitive thing. If a supposed void makes a difference, the difference is what enters the calculus. If it leaves no primitive difference and no structure, it carries no positive authority.

The phrase \texttt{quantum\ field} is not a root object in this ontology. It can appear only inside a representation-layer packet, and the phrase itself has no root authority. A packet that uses such notation must still declare its carrier, observer, primitive differences, witnesses, residuals, repeatable-engagement conditions, and terminal status.

Truth is terminalized structure under declared witness conditions. It is not fluency, consensus, institutional permission, prediction success by itself, or the ability to write a symbol. Truth is what remains after a claim packet has been forced through descent and has received a licensed terminal status.

What are you? At this boundary, you are not a primitive essence. You are a stabilized structure that receives representation-layer marks or traces, composes claim packets, tests primitive differences, records witnesses, and terminalizes what can be terminalized.

Who are you? You are an identity only where certified non-difference preserves a structure across the relevant comparisons. Identity is not assumed. It is witnessed.

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\setcounter{enumi}{1}
\tightlist
\item
  Boundary Statement
\end{enumerate}

The root vocabulary is deliberately small:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{PrimitiveDifference}
\NormalTok{Structure}
\NormalTok{Obstruction}
\NormalTok{Carrier}
\NormalTok{Observer}
\NormalTok{Witness}
\NormalTok{Residual}
\NormalTok{TerminalStatus}
\end{Highlighting}
\end{Shaded}

Terms such as time, space, coordinate, Hilbert space, computation, probability, triangle, infinity, and finiteness are not root primitives. They may enter as typed structures, interfaces, lifts, observers, or residual packets. They have no authority solely because they can be represented.

This distinction matters because language can promote representation into authority without a witness. The Anomalon boundary forbids that promotion.

2.1 Stratified Boundary: Carrier-Structure and Residual-Structure

The union in \texttt{Real\_0\ =\ Primitive\ Difference\ union\ Structure} is a typed coproduct, not a set union and not a derivation:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{Real\_0 = Primitive Difference  ⊔  Structure}
\end{Highlighting}
\end{Shaded}

The \texttt{⊔} joins two independently posited reality channels (Axiom 0 and Axiom 1). At the root it asserts no reduction of one channel to the other --- neither is a root primitive built from the other --- and no origin of either. It is an authority-descent boundary, not a generation chain. The definability ladder below refines the \texttt{Structure} channel internally; whether that channel reduces to Primitive Difference is the open conjecture of §9, not a root assertion.

The word \texttt{Structure} carries two typed senses that must not be conflated, because they sit on opposite sides of the difference operator:

\begin{itemize}
\tightlist
\item
  \textbf{Carrier-Structure} is a declared carrier together with its local-state assignments --- the \texttt{Source} of a primitive difference, the cochain \texttt{C\^{}0} over a finite carrier. It is a declared precondition of any primitive difference: the coboundary \texttt{d\_0\ :\ C\^{}0\ -\textgreater{}\ C\^{}1} is undefinable without it, and no relata-free difference is admissible.
\item
  \textbf{Residual-Structure} is what a primitive difference produces --- the quotient \texttt{Q\^{}1\ =\ C\^{}1\ /\ im(d\_0)} and whatever persists, composes, stabilizes, or records downstream.
\end{itemize}

The dependency is therefore the acyclic ladder

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{carrier{-}Structure  {-}\textgreater{}  primitive difference  {-}\textgreater{}  residual{-}Structure}
\end{Highlighting}
\end{Shaded}

with no closing edge: the carrier-Structure that grounds a difference is never the residual-Structure that the difference produces. The apparent circle --- structure needs difference, difference needs structure --- is blocked at the current formal layer by distinguishing carrier-Structure from residual-Structure. This establishes carrier-first definability, not difference-first origin.

This boundary mints no authority. A nonzero primitive-difference class (\texttt{Q\^{}1\ !=\ 0}) is not authority, and membership in either channel is not authority. Authority is earned only at the terminalized finite descent.

\texttt{OmegaCosmology.Ontology.Real0} in this deposit is a two-constructor inductive. \texttt{OmegaCosmology.Ontology.Anomalon} is not in this deposit, so the carrier-precondition typing claimed for that module is not a theorem here.

2.2 Carrier Is Not Yet Root

A carrier is not root space, not container, and not a repeatable-engagement substrate. A carrier is the first declared support structure that lets a represented difference become typeable.

This creates a live fork in the Anomalon boundary:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{Carrier{-}first survival:}
\NormalTok{  given a declared carrier, represented differences, residuals, and terminal statuses can be typed.}

\NormalTok{Difference{-}first origin:}
\NormalTok{  every carrier is itself residual from a prior primitive obstruction.}
\end{Highlighting}
\end{Shaded}

The first direction is not a theorem of this deposit: the cited carrier-first Lean names are absent. The second remains open.

Therefore the program must not say ``the carrier is primitive/root.'' It must say: the carrier is the first witness-bearing support admitted by the current descent window. If a deeper packet shows that the carrier itself descends from a prior obstruction, then the carrier is demoted to residual structure. If no such packet is found, the carrier remains a primitive support obligation for that window.

The Anomalon boundary permits hidden lower layers. If carrier, observer, orientation, or witnessability cannot be derived, they must be named as candidate primitives rather than smuggled in as silent background.

The next Matryoshka audit asks whether each pre-carrier obligation can be derived from Primitive Difference plus Structure, must be marked as a candidate primitive, or must remain unknown:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{Support}
\NormalTok{Boundary}
\NormalTok{Address}
\NormalTok{Orientation}
\NormalTok{Comparison}
\NormalTok{Multiplicity}
\NormalTok{Persistence}
\NormalTok{Witnessability}
\NormalTok{Zero / nonzero}
\NormalTok{Inside / outside}
\NormalTok{Mark / trace}
\NormalTok{Repeatability}
\end{Highlighting}
\end{Shaded}

The disciplined boundary is now:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{No represented difference without carrier.}
\NormalTok{No authority without descent.}
\NormalTok{No ontology before witness.}
\end{Highlighting}
\end{Shaded}

The open question is sharper: is carrier itself residual structure from a deeper obstruction, or is carrier the first irreducible support obligation of any knowable difference?

2.3 SPK-COSMO Result: Carrier-First Survival and the Addressability Threshold

The SPK-COSMO-002 review (2026-06-19) evaluated the ``ProtoSupport'' candidate layer below \texttt{CarrierStructure}. The resulting scoped findings refine the boundary:

\begin{itemize}
\tightlist
\item
  \textbf{Carrier-first survival} is operationally supported: represented difference is typed over declared \texttt{CarrierStructure}.
\item
  \textbf{Boundary-first / co-arising typed event} is the authority-safe interpretation, preventing both carrier-origin and difference-first overclaims without a witness.
\item
  \textbf{Functional addressability} (\texttt{Address\ →\ Mark}) collapses into \texttt{CarrierSkeleton} by reconstructing directed incidence.
\item
  \textbf{Binary addressability} (\texttt{Address\ →\ Mark\ →\ Prop}) also collapses into \texttt{CarrierSkeleton}: the witness graph of matched address/mark pairs supplies directed incidence.
\item
  \textbf{Unary or non-binary markability/addressability} remains the next open lower-layer test only if it does not expose an address domain together with a mark domain, a selector, or an address-mark relation.
\end{itemize}

\texttt{Ontology.AddressabilityThreshold} is not in this deposit, so the collapse of functional and binary addressability is not a theorem here. The remaining open question is whether anything weaker than binary addressability remains meaningful enough to support represented difference.

This result asserts no primitive-cosmology terminalization, no difference-first origin, and no carrier primitiveness.

2.4 The Anomalon Is a Restart Boundary, Not a Beginning of Reality

The Anomalon is not the first primitive thing and not the beginning of reality. A beginning, in the metaphysical sense, invites an immediate regress: what began the beginning, what carrier held it, what distinguished it as first, and what witnessed that priority? PaperFOC000c therefore does not use beginning as an origin claim.

Two narrower meanings are admissible.

First, a beginning may be a \textbf{run-boundary}: the first admissible packet in a declared run. A run begins when a representation-layer mark is packetized under a declared carrier/window, observer, terminal target, and authority ceiling.

Second, a beginning may be a \textbf{restart after terminal obstruction}. In that sense:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{Anomalon = terminal unresolvable residual relative to S(n)}
\end{Highlighting}
\end{Shaded}

If all admitted repairs fail, and the current carrier/window cannot resolve the obstruction, the residual may terminalize as an Anomalon. The Anomalon does not solve the obstruction by itself. It permits only three lawful continuations:

\begin{Shaded}
\begin{Highlighting}[]

\NormalTok{1. typed refusal: this system cannot resolve the obstruction;}
\NormalTok{2. lift request: add a licensed degree of freedom, symbol, witness, or carrier extension;}
\NormalTok{3. restart seed: re{-}enter the Symbol Game with the residual as the next seed.}
\end{Highlighting}
\end{Shaded}

The corrected role is therefore:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{The Anomalon is not the beginning of reality.}
\NormalTok{It is the boundary object produced when a finite authority system exhausts its admitted repairs and still contains typed obstruction.}
\NormalTok{It is the residual that forces the next question.}
\end{Highlighting}
\end{Shaded}

A fully obstructed state is also not nothing. In this calculus:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{nothing = no typed mark, no difference, no structure, no witness}
\NormalTok{all obstruction = maximal typed residual under current rules}
\end{Highlighting}
\end{Shaded}

Those are different states. If the whole current system becomes obstruction, the Anomalon is the typed remainder saying that this system cannot close itself under its current degrees of freedom. A lift may be requested only with a preservation witness; restart permission alone mints no authority.

In particular, the restart firewall distinguishes a requested lift from an authorized lift. A lift request (\texttt{LIFT\_REQUEST}) records the need for extended degrees of freedom. An authorized lift transition (\texttt{LIFT\_AUTHORIZED}) requires a validated \texttt{LiftPreservationWitness} with a strictly positive preservation metric (\protect\hypertarget{math-E0001-0001}{}{\(\Delta_\Lambda > 0\)}) certifying that carrier extension preserves the prior state without ungrounded mutation. Without this witness, any attempt to promote an Anomalon boundary object to authority or authorize continuation fails closed.

The Lean target is \texttt{TerminalResidual} plus \texttt{AnomalonSeed}. The firewall theorem is:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{AnomalonSeed does not imply authority.}
\NormalTok{AnomalonSeed only permits typed refusal, lift request, or next{-}seed generation.}
\end{Highlighting}
\end{Shaded}

This makes the old Anomalon intuition a recursion boundary rather than a root ontology.

2.5 Minimal Knowability Closure

The sharper question is not where the universe began. The authority-safe question is:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{What is the minimal structure a system must have for it to be knowable as a system at all?}
\end{Highlighting}
\end{Shaded}

Not physically exist. Not metaphysically exist. Be knowable, finite or infinite, by an observer capable of gauge, difference, repair, and terminal judgment.

At this boundary, beginning is not an event. Beginning is a minimal knowability closure:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{A system begins for this calculus when it has enough internal structure to support:}
\NormalTok{local state,}
\NormalTok{gauge variation,}
\NormalTok{comparison,}
\NormalTok{coboundary,}
\NormalTok{local/global mismatch,}
\NormalTok{residual,}
\NormalTok{observer cost,}
\NormalTok{and a rule for repair, refusal, or lift.}
\end{Highlighting}
\end{Shaded}

Anything below that threshold may be represented, marked, or occur in some non-terminal sense, but it is not yet a system-for-this-calculus. It cannot be measured as finite, infinite, structured, obstructed, repaired, or terminalized until those roles become jointly definable.

A Minimal Knowable System therefore contains these roles:

\begin{longtable}[]{@{}ll@{}}
\toprule\noalign{}
Required role & If absent, what fails \\
\midrule\noalign{}
\endhead
\bottomrule\noalign{}
\endlastfoot
Carrier/support & no local assignment \\
Local state & no represented difference \\
Gauge & no removable artifact \\
Coboundary / primitive difference & no primitive difference \\
Local/global comparison & no local/global defect \\
Quotient residual & no irreducible residual \\
Closure defect & no local/global defect \\
Observer norm / cost & no obstruction mass \\
Terminal rule & no authority boundary \\
Continuation rule & no continuation under unresolved obstruction \\
\end{longtable}

\textbf{Scope Qualification.} The ten-role Minimal Knowable System is a proposed interface specification for systems to be terminalizable under this finite obstruction calculus. Its Boolean completeness check verifies whether a candidate system populates all ten declared interface slots within this calculus; it does not demonstrate or claim that these roles are ontologically necessary for knowability in general.

The safe claim is:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{Any system knowable under the Omega/Anomalon calculus must instantiate this minimal structure, or an equivalent translation of it.}
\end{Highlighting}
\end{Shaded}

The unsafe overclaim is:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{Anything lacking this cannot exist.}
\end{Highlighting}
\end{Shaded}

PaperFOC000c does not make that overclaim. It claims only that anything lacking this role-complete package cannot be admitted as a knowable, terminalizable system under this calculus.

This also gives the non-teleological obstruction-management rule:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{Obstruction cannot vanish without an explicit coboundary repair.}
\NormalTok{It must be repaired, quotiented, dissipated, lifted, recorded, or refused.}
\end{Highlighting}
\end{Shaded}

This is not a physics-first thermodynamic axiom. It is the abstract persistence condition for knowability: a system that cannot transform obstruction cannot remain terminally coherent as a system-for-this-calculus. Physical thermodynamics may be one representation-layer realization of that rule, not its root authority.

This reframes the Anomalon again. The Anomalon is the typed failure of closure inside a Minimal Knowable System. It says:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{The current system is not closed under its own rules.}
\end{Highlighting}
\end{Shaded}

Then the only lawful continuations remain refusal, lift request, or restart with the residual as seed.

The Lean target is \texttt{MinimalKnowableSystem}: a role-complete package plus an impossibility table showing what fails when each required role is removed. Its firewall theorem states that an MKS witness mints no metaphysical totality claim.

2.6 Surviving Primitive Difference

Primitive Difference was the right starting point because it is the first place where \texttt{local\ =\ global} can fail meaningfully. The failure, however, has to be classified with respect to an explicit finite boundary complex with verified coboundary composition \protect\hypertarget{math-E0002-0002}{}{\(d^1 d^0 = 0\)}.

For an individual 1-cochain discrepancy \protect\hypertarget{math-E0003-0003}{}{\(h \in C^1\)}:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{If h is exact (h = d\^{}0 alpha in im(d\^{}0)):}
\NormalTok{  its quotient residual vanishes: [h] = 0 in H\^{}1.}
\NormalTok{  d\^{}1 h = d\^{}1 d\^{}0 alpha = 0 forces Gamma\_2 = 0.}
\NormalTok{  local = global after gauge.}
\NormalTok{  no survivor remains; it vanishes as gauge.}
\NormalTok{  (Note: [h] = 0 in H\^{}1 describes this cochain; it does not assert that H\^{}1 = 0 as a whole group.)}

\NormalTok{If Gamma\_2 = ||d\^{}1 h||\_1 \textgreater{} 0:}
\NormalTok{  local data does not close (d\^{}1 h != 0).}
\NormalTok{  the system exhibits active incoherence.}
\NormalTok{  it is not a stable obstruction.}

\NormalTok{If d\^{}1 h = 0 (Gamma\_2 = 0) and [h] != 0 in H\^{}1:}
\NormalTok{  local data is closed, but not globally exact.}
\NormalTok{  local consistency exists, but no global gauge removes it.}
\NormalTok{  this is the first stable survivor.}
\end{Highlighting}
\end{Shaded}

Thus the beginning of knowable structure is not arbitrary primitive difference. It is primitive difference that survives local-to-global descent:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{Surviving Primitive Difference = closed non{-}exact primitive difference}
\end{Highlighting}
\end{Shaded}

Equivalently:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{If the failure is exact, it vanishes as gauge.}
\NormalTok{If the failure is not closed, it is active incoherence.}
\NormalTok{If the failure is closed but non{-}exact, it survives as structure.}
\end{Highlighting}
\end{Shaded}

This is the controlled crack. If local always equals global, there is no survivor. If local never closes, there is no stable system. Structure begins in the middle: local consistency with global non-removability.

\texttt{Ontology.SurvivingPrimitiveDifference} is not in this deposit. The finite statements proved here are in \texttt{lean4/FiniteBoundary.lean}: the three flag classifications, the integer cycle coboundary, the witness \texttt{applyD0\ 2\ 0\ 1\ =\ (-2,\ 1,\ 1)}, the proof that \texttt{(1,\ 1,\ 1)} is not a coboundary, and the filled-triangle curvature \texttt{d1(1,0,0)\ =\ 1}. Python \texttt{CochainComplex.analyze\_defect} checks the same carriers. This is not a general theorem that \texttt{H¹\ =\ 0}, and it is not a proof of cosmic origin.

\subsection{3. Compact Axiom Set}\label{compact-axiom-set}

The compact axiom set is:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{Axiom 0: Primitive Difference is real.}
\NormalTok{Axiom 1: Structure is real.}
\NormalTok{Axiom 2: All claims must descend to Primitive Difference, Structure, or typed refusal.}
\NormalTok{Axiom 3: No representation layer has authority by default.}
\NormalTok{Axiom 4: Truth is terminalized structure under declared witness conditions.}
\end{Highlighting}
\end{Shaded}

In Lean, this is encoded as explicit data in \texttt{OmegaCosmology.Ontology} inside \texttt{lean4/OntologyBasic.lean}, not as global kernel axioms. \texttt{OmegaCosmology.Ontology.Anomalon} is not in this deposit. The §9 working hypothesis stays an open conjecture.

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\setcounter{enumi}{3}
\tightlist
\item
  Derived Vocabulary
\end{enumerate}

The downstream vocabulary is interpreted as follows:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{time        = structure/order over differences}
\NormalTok{space       = structure/carrier over differences}
\NormalTok{object      = stabilized structure}
\NormalTok{identity    = certified non{-}difference}
\NormalTok{truth       = terminalized structure of a claim}
\NormalTok{meaning     = descent relation from representation{-}layer marks/traces to structure}
\NormalTok{fantasy     = representation{-}layer structure}
\NormalTok{bullshit    = unlicensed claim with no care for truth/meaning/possibility}
\NormalTok{mathematics = structured fantasy with high compression and witness discipline}
\NormalTok{computation = representation{-}layer structure with transition rules}
\end{Highlighting}
\end{Shaded}

These definitions are not licenses to overclaim. They are audit hooks. A repeatable-engagement claim still needs declared engagement conditions. A mathematical claim still needs witness discipline. A computation still needs declared transition rules. A fantasy may be meaningful as representation, but it receives no authority without descent.

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\setcounter{enumi}{4}
\tightlist
\item
  Claim Protocol
\end{enumerate}

The system target is:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{Given representation{-}layer marks or traces, compose a packet.}
\NormalTok{Given a packet, find its primitive differences.}
\NormalTok{Given primitive differences, test for structure.}
\NormalTok{Given structure, certify, repair, lift, compose, stabilize, or refuse.}
\end{Highlighting}
\end{Shaded}

The terminal statuses are:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{certified}
\NormalTok{repaired}
\NormalTok{lifted}
\NormalTok{stabilized}
\NormalTok{refused}
\NormalTok{noRule}
\NormalTok{budgetUnknown}
\end{Highlighting}
\end{Shaded}

The positive statuses are authority-bearing only when descent has been witnessed. The negative statuses are not failures of rigor. They are typed refusals that prevent representation from masquerading as truth.

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\setcounter{enumi}{5}
\tightlist
\item
  The Core Formal Obligation
\end{enumerate}

The core boundary principle is:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{NoAuthorityWithoutDescent:}
\NormalTok{  A claim has no terminal authority unless it descends to}
\NormalTok{  PrimitiveDifference, Structure, or typed refusal.}
\end{Highlighting}
\end{Shaded}

The corresponding Lean theorem is:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{theorem no\_authority\_without\_descent}
\NormalTok{    (packet : ClaimPacket)}
\NormalTok{    (h : packet.HasAuthority) :}
\NormalTok{    packet.DescendsToReal0}
\end{Highlighting}
\end{Shaded}

\textbf{Claim type: {[}POLICY RULE{]}} (\texttt{OmegaCosmology.Ontology.no\_authority\_without\_descent}). This theorem is a policy invariant by construction. Because \texttt{HasAuthority} is defined definitionally as \texttt{DescendsToReal0\ ∧\ Authoritative}, the theorem extracts the first conjunct. It does not verify an algorithmic descent procedure or evaluate packet data; it establishes the formal policy definition that representation alone cannot possess authority. The term `verified descent' is reserved for an executed certificate check against concrete packet data.

To ensure that the policy object is consistent and not vacuously uninhabited, \texttt{AnomalonAxiomSet} restricts its quantifiers to \texttt{ValidatedClaimPacket} (claim packets certified to be terminalized and whose authoritative status implies descent), and exhibits a concrete verified inhabitant \texttt{defaultAnomalonAxioms}.

\textbf{Falsifiability.} This boundary fails if a single claim can be exhibited that carries terminal authority while descending to none of Primitive Difference, Structure, or a typed refusal --- that is, if some representation-layer mark is shown to be authority-bearing with no witnessed descent. No such claim is admissible under the Lean encoding.

\textbf{Reproducibility.} The Lean in this deposit is \texttt{lean4/}. \texttt{py\ -3.12\ verify\_deposit.py\ -\/-lean\ -\/-test\ code/tests/test\_anomalon\_boundary.py} builds that package and checks the axiom census. An external copy under \texttt{lean4/quantum\_mechanics/} is not part of this deposit.

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\setcounter{enumi}{6}
\tightlist
\item
  Finite Descent Is an Authority Protocol
\end{enumerate}

Finiteness is not root ontology. Finiteness is the access discipline for bounded observers and machines. A finite packet is how a local observer earns the right to speak about structure.

This avoids two errors:

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  treating infinite language as a superior root primitive;
\item
  treating finite implementation as the whole of reality.
\end{enumerate}

The the finite obstruction framework uses finite descent because humans and machines receive claims as finite packets, not because only finite things can be real.

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\setcounter{enumi}{7}
\tightlist
\item
  Intelligence Boundary
\end{enumerate}

The Anomalon boundary also forces a definition of intelligence.

In the present public discourse, intelligence is often confused with prediction, fluency, speed, tool use, autonomy, or domination. Those are not intelligence at the root. They are behaviors inside representation layers. They may be useful. They may also be bullshit engines when they produce claims without descent, witness, or care for truth.

The Anomalon definition is stricter:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{Intelligence is the capacity to convert representation{-}layer marks or traces into meaningful packets,}
\NormalTok{descend those packets to Primitive Difference and Structure,}
\NormalTok{and terminalize the result without pretending.}
\end{Highlighting}
\end{Shaded}

An intelligent system must be able to:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{receive representation{-}layer marks or traces}
\NormalTok{compose a packet}
\NormalTok{declare the observer}
\NormalTok{identify primitive differences}
\NormalTok{detect structure}
\NormalTok{separate representation from authority}
\NormalTok{test repair, lift, stabilization, or refusal}
\NormalTok{return a terminal status}
\NormalTok{record residuals without hiding them}
\NormalTok{discover candidate primitives when descent fails}
\end{Highlighting}
\end{Shaded}

This definition is intentionally hostile to bullshit. A system that generates fluent claims without declared witness conditions is not intelligent in this sense. It is a proposal engine. It may be useful, but it has no terminal authority.

A simple object already shows the problem. Ask: what is a potato?

A potato may be a botanical tuber, a food object, a genetic lineage, a chemical energy store, an agricultural commodity, a legal category, a word in a language, a thing in a recipe, a thing that sprouts, a thing that rots, or an object of perception. None of these alone is ``the potato'' with root authority. Each is a structure seen under an observer. To know what a potato is, the system must declare the carrier, observer, comparison rules, identity conditions, persistence conditions, and terminalizer.

Therefore the question is not answered by naming. It is answered by descent.

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{potato{-}as{-}botanical{-}structure}
\NormalTok{potato{-}as{-}food{-}structure}
\NormalTok{potato{-}as{-}market{-}structure}
\NormalTok{potato{-}as{-}language{-}structure}
\NormalTok{potato{-}as{-}perceived{-}object}
\end{Highlighting}
\end{Shaded}

Each packet may terminalize differently. The truth is not a single word. The truth is the terminalized structure of the claim under declared witness conditions.

This is why AGI and ASI discourse is mostly premature. A system that cannot say what kind of structure a potato is, under what observer, with what identity and persistence conditions, has no business claiming general intelligence. A system that cannot refuse an unlicensed question is not superintelligent. It is unsafe at the level of meaning.

Under the Anomalon boundary:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{AGI = broad packetization and descent across many representation layers.}
\NormalTok{ASI = generalized truthful terminalization across representation layers,}
\NormalTok{      including discovery of missing primitives and typed refusal of bullshit.}
\end{Highlighting}
\end{Shaded}

ASI is not ``a machine that answers everything.'' It is a system that does not fake answers. It composes, descends, repairs, lifts, stabilizes, or refuses. It knows when a claim lacks authority. It can say noRule. It can say budgetUnknown. It can say unresolvableResidual. It can say: this representation has not earned truth.

That is intelligence under Primitive Difference and Structure.

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\setcounter{enumi}{8}
\tightlist
\item
  Working Hypothesis
\end{enumerate}

The working cosmological hypothesis is:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{Structure is residual from failed, stabilized, or transformed obstruction removal.}
\end{Highlighting}
\end{Shaded}

\textbf{Claim type: {[}CONJECTURE / OPEN{]}} (PL-000c-1). This is the residual-Structure sense of §2.1 only. The stronger claim that residual-Structure exhausts all Structure --- equivalently, that primitive difference is ontologically prior --- is a declared open conjecture, not a theorem. Its discharge must begin carrier-first and must close red-team obligations Test 3 (difference precedes the relata) and Test 4 (cohomology presupposes its carrier). Carrier-first typeability, by contrast, is type-enforced (§2.1); carrier-origin/fundamentality is not (§2.2).

This note does not promote that hypothesis into a finished repeatable-engagement theorem. It records the witness path required before it earns repeatable-engagement authority:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{declare carrier}
\NormalTok{declare primitive differences}
\NormalTok{detect residual}
\NormalTok{test persistence}
\NormalTok{test composition}
\NormalTok{test stabilization}
\NormalTok{certify repeatable engagement}
\NormalTok{terminalize the claim}
\end{Highlighting}
\end{Shaded}

That is the Anomalon boundary.

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\setcounter{enumi}{9}
\tightlist
\item
  What This Does Not Claim
\end{enumerate}

\begin{itemize}
\tightlist
\item
  It does not claim a total cosmology, an exhaustive repair, or a replacement for repeatable-engagement domain models. \texttt{{[}SCOPE\ FENCE{]}}
\item
  It does not claim that Primitive Difference is ontologically prior to Structure; the residual-exhausts-Structure / PD-prior reading of §9 is a declared open conjecture (PL-000c-1), not a theorem. \texttt{OPEN}
\item
  It does not claim that carrier is primitive/root; carrier is a declared support obligation until a carrier-origin witness says otherwise (§2.2). \texttt{OPEN}
\item
  It mints no authority on either reality channel: a nonzero primitive-difference class is not authority, and Structure-membership is not authority (§2.1). \texttt{{[}SCOPE\ FENCE{]}}
\item
  It does not claim that the Anomalon is the first primitive thing or the beginning of reality; it is a terminal residual/restart boundary, and restart permission mints no authority (§2.4). \texttt{{[}SCOPE\ FENCE\ /\ FIREWALL{]}}
\item
  It does not claim that anything lacking Minimal Knowable System roles cannot exist; it claims only that such a thing is not admitted as a knowable, terminalizable system under this calculus (§2.5). \texttt{{[}SCOPE\ FENCE{]}}
\item
  It does not claim that arbitrary primitive difference is already structure; exact difference vanishes as gauge, active non-closure is not stable, and only closed non-exact difference is a survivor under this calculus (§2.6). \texttt{{[}SCOPE\ FENCE\ /\ FIREWALL{]}}
\item
  It does not claim finiteness or infinity as root ontology; finiteness is an access discipline (§7). \texttt{{[}SCOPE\ FENCE{]}}
\item
  The downstream-vocabulary entries of §4 are audit hooks, not derivations of those notions. \texttt{{[}DEFINITION{]}}
\end{itemize}

Changelog

The notes below record earlier drafts. The Lean module names they mention are not files in this deposit.

Version Note: v1.5 (2026-06-20):\textbf{Added §2.6, the Surviving Primitive Difference hinge; synchronized the Lean \texttt{SurvivingPrimitiveDifference} closed/non-exact survivor theorems with the claim/proof ledgers. Version Note: v1.4 (2026-06-20):} Added §2.5, the Minimal Knowable System / minimal knowability closure thesis; synchronized the Lean \texttt{MinimalKnowableSystem} role table and metaphysical-totality firewall with the claim/proof ledgers. Version Note: v1.3 (2026-06-20):\textbf{Added §2.3, the functional/binary addressability collapse threshold, and §2.4, the Anomalon restart-boundary doctrine; synchronized the Lean \texttt{TerminalResidual} / \texttt{AnomalonSeed} firewall and the claim/proof ledgers. Version Note: v1.2 (2026-06-19):} Added §2.2, ``Carrier Is Not Yet Root''; split carrier-first typeability from the still-open difference-first carrier-origin claim; added the Matryoshka pre-carrier audit; and synchronized the Lean carrier-origin witness firewall. Version Note: v1.1 (2026-06-19):\textbf{Stratified the root boundary into carrier-Structure and residual-Structure (§2.1); declared the union a typed coproduct that mints no authority; fenced the PD-priority reading of §9 as an open conjecture; added the Lean reference \texttt{Ontology.Anomalon} and the carrier-first discharge of red-team Tests 3 and 4 (\texttt{FOC.RedTeamDischarge}, axiom-free); added the why-this-matters, related-work, falsifiability, reproducibility, and does-not-claim elements; created the per-paper Claim Ledger. Hygiene pass (Improver → Adversary). Version Note: v1 (June 2026):} Initial pre-print.

\begin{quote}
\textbf{Pedagogical Crosswalk Notice:} Streamlined pedagogical exposition for this kernel is provided under \href{../100_mathematical_foundations/}{\texttt{100\_mathematical\_foundations/}}. This monograph remains the primary mathematical home.
\end{quote}

Claim-ID body index (packaging)

\begin{longtable}[]{@{}ll@{}}
\toprule\noalign{}
ID & Home \\
\midrule\noalign{}
\endhead
\bottomrule\noalign{}
\endlastfoot
\texttt{C1} & sibling \texttt{002\_the\_anomalon\_boundary\_claim\_ledger.md} \\
\texttt{C2} & sibling \texttt{002\_the\_anomalon\_boundary\_claim\_ledger.md} \\
\texttt{C3} & sibling \texttt{002\_the\_anomalon\_boundary\_claim\_ledger.md} \\
\texttt{C4} & sibling \texttt{002\_the\_anomalon\_boundary\_claim\_ledger.md} \\
\texttt{C5} & sibling \texttt{002\_the\_anomalon\_boundary\_claim\_ledger.md} \\
\texttt{C6} & sibling \texttt{002\_the\_anomalon\_boundary\_claim\_ledger.md} \\
\texttt{C7} & sibling \texttt{002\_the\_anomalon\_boundary\_claim\_ledger.md} \\
\texttt{C8} & sibling \texttt{002\_the\_anomalon\_boundary\_claim\_ledger.md} \\
\texttt{C9} & sibling \texttt{002\_the\_anomalon\_boundary\_claim\_ledger.md} \\
\texttt{C10} & sibling \texttt{002\_the\_anomalon\_boundary\_claim\_ledger.md} \\
\texttt{C11} & sibling \texttt{002\_the\_anomalon\_boundary\_claim\_ledger.md} \\
\texttt{C12} & sibling \texttt{002\_the\_anomalon\_boundary\_claim\_ledger.md} \\
\texttt{C13} & sibling \texttt{002\_the\_anomalon\_boundary\_claim\_ledger.md} \\
\texttt{C14} & sibling \texttt{002\_the\_anomalon\_boundary\_claim\_ledger.md} \\
\texttt{C15} & sibling \texttt{002\_the\_anomalon\_boundary\_claim\_ledger.md} \\
\texttt{C16} & sibling \texttt{002\_the\_anomalon\_boundary\_claim\_ledger.md} \\
\texttt{C17} & sibling \texttt{002\_the\_anomalon\_boundary\_claim\_ledger.md} \\
\texttt{COSMO-002} & sibling \texttt{002\_the\_anomalon\_boundary\_claim\_ledger.md} \\
\end{longtable}

\end{document}

```

## `atlas/archive/070_pea/180_the_anomalon_boundary/the_anomalon_boundary_monograph.txt`

- original: `atlas/archive/070_pea/180_the_anomalon_boundary/the_anomalon_boundary_monograph.txt`
- sha256: `395be1a9efac1fac02f5cdecf81977fdef67a59df72e067a85f83d1768352909`
- words: 4904

```text
The Anomalon Boundary: Primitive Difference, Structure, and the Authority Boundary of Meaning
Jeremy H. Carroll
2026-10-23
Version 2.1.1

## Abstract

This note states the root authority boundary used by the the finite obstruction framework in its most cautious form. It does not claim that ordinary language, computation, repeatable-engagement protocols, probability, geometry, or infinity are root primitives. It claims that every authoritative claim must descend to primitive difference, structure, or typed refusal.

The proposed root boundary is:

``​` text
Real_0 = Primitive Difference union Structure
``​`

where primitive difference is obstruction itself, and structure is what persists, composes, stabilizes, records, or results from obstruction.

## Context

**Relation to PaperFOC000:** PaperFOC000c states the root boundary. PaperFOC000 supplies the finite obstruction calculus that operates once a bounded carrier/window and observer discipline have been declared.

0.  Program Statement

This paper is not an attempt to add another theory of everything to the existing catalog. A theory of everything typically begins inside inherited representation layers --- space, time, object, coordinate, computation, probability, continuum, Hilbert space --- and then tries to make those layers total.

The Anomalon program begins earlier.

It asks which claims have authority before any inherited representation layer is allowed to speak as root. Its proposed answer is deliberately small:

``​` text
Real_0 = Primitive Difference union Structure
``​`

Primitive Difference is obstruction itself. Structure is what persists, composes, stabilizes, records, or results from obstruction.

Everything else is downstream. Time, space, coordinate, computation, probability, geometry, finiteness, infinity, and Hilbert space may become useful typed structures, observers, interfaces, lifts, or residual packets. None has authority solely because a tradition, notation, or institution can represent it.

The purpose of the the finite obstruction framework is therefore not to generate persuasive explanations. It is to compose representation-layer marks or traces into packets, descend those packets to primitive differences, test for structure, and terminalize the result as certified, repaired, lifted, stabilized, refused, no-rule, budget-unknown, or unresolvable residual.

This is a calculus of meaning, truth, and real possibility. It is also a firewall against unverified assertion: claims made without licensed descent, witness, or empirical ground.

PaperFOC000 supplies the finite degree-1 descent window. PaperFOC000a shows that lawful observer geometry need not be scalar. PaperFOC000b defines the observer object relative to which a defect is measured and terminalized. PaperFOC000c states the root authority boundary that makes those papers part of one program.

0.1 Anti-TOE Boundary

This is not a theory of everything. It is an authority calculus for deciding what any theory, model, representation, fantasy, computation, measurement, or cosmology must provide before it can claim truth. It establishes the boundary of what must be shown under descent before representation-layer structures can assert authority.

0.2 Why This Matters

Mean-field reasoning, fluent language models, and persuasive theories share one failure mode: they let a representation assert authority without a witnessed descent. Anyone building a verifier, an evaluator, or a safety gate needs a precise line between *a claim that has earned terminal authority* and *a claim that has only been represented well*. This note states that line in its most cautious form, so downstream papers and code can cite one checkable boundary instead of re-deriving it.

0.3 Related Work and Positioning

The nearest neighbors are internal: PaperFOC000 (finite obstruction calculus), PaperFOC000a (non-scalar observer geometry), and PaperFOC000b (the observer object) supply the machinery this note sits beneath; Papers 024 (the Authority Firewall), 027 (Finite Authority and Non-Terminal Computation), and 031 (the Authority Gap) develop the evidence-versus-authority separation this boundary formalizes. Mathematically the lineage is obstruction theory read computationally and finitely, alongside the sheaf-theoretic account of contextuality (Abramsky & Brandenburger, *The Sheaf-Theoretic Structure of Non-Locality and Contextuality*, New J. Phys. **13** (2011), arXiv:1102.0264), where contextuality is exactly an obstruction to a global section; the contribution here is not new homology but an explicit *authority* discipline laid over it. The note does not compete with theories of everything --- it states what any such theory must show under descent before it can claim truth.

1.  What Is Real? What Is Truth? What Are You? Who Are You?

A representation is not real solely because it can be named, counted, drawn, predicted, or used. A mark becomes authority-bearing only after it descends to Primitive Difference, Structure, or typed refusal.

A Shannon bit is therefore not root-real. It is a representation-layer counting unit over a declared distinction protocol. It may be useful after a packet declares what is being distinguished, who is observing, how the distinction descends, and what structure persists. Without that descent, the bit is only a mark in a coding scheme.

The void is not root-real either. Absence-language can be useful as refusal, boundary, missing support, or zero residual, but the word `void` does not name a primitive thing. If a supposed void makes a difference, the difference is what enters the calculus. If it leaves no primitive difference and no structure, it carries no positive authority.

The phrase `quantum field` is not a root object in this ontology. It can appear only inside a representation-layer packet, and the phrase itself has no root authority. A packet that uses such notation must still declare its carrier, observer, primitive differences, witnesses, residuals, repeatable-engagement conditions, and terminal status.

Truth is terminalized structure under declared witness conditions. It is not fluency, consensus, institutional permission, prediction success by itself, or the ability to write a symbol. Truth is what remains after a claim packet has been forced through descent and has received a licensed terminal status.

What are you? At this boundary, you are not a primitive essence. You are a stabilized structure that receives representation-layer marks or traces, composes claim packets, tests primitive differences, records witnesses, and terminalizes what can be terminalized.

Who are you? You are an identity only where certified non-difference preserves a structure across the relevant comparisons. Identity is not assumed. It is witnessed.

2.  Boundary Statement

The root vocabulary is deliberately small:

``​` text
PrimitiveDifference
Structure
Obstruction
Carrier
Observer
Witness
Residual
TerminalStatus
``​`

Terms such as time, space, coordinate, Hilbert space, computation, probability, triangle, infinity, and finiteness are not root primitives. They may enter as typed structures, interfaces, lifts, observers, or residual packets. They have no authority solely because they can be represented.

This distinction matters because language can promote representation into authority without a witness. The Anomalon boundary forbids that promotion.

2.1 Stratified Boundary: Carrier-Structure and Residual-Structure

The union in `Real_0 = Primitive Difference union Structure` is a typed coproduct, not a set union and not a derivation:

``​` text
Real_0 = Primitive Difference  ⊔  Structure
``​`

The `⊔` joins two independently posited reality channels (Axiom 0 and Axiom 1). At the root it asserts no reduction of one channel to the other --- neither is a root primitive built from the other --- and no origin of either. It is an authority-descent boundary, not a generation chain. The definability ladder below refines the `Structure` channel internally; whether that channel reduces to Primitive Difference is the open conjecture of §9, not a root assertion.

The word `Structure` carries two typed senses that must not be conflated, because they sit on opposite sides of the difference operator:

- **Carrier-Structure** is a declared carrier together with its local-state assignments --- the `Source` of a primitive difference, the cochain `C^0` over a finite carrier. It is a declared precondition of any primitive difference: the coboundary `d_0 : C^0 -> C^1` is undefinable without it, and no relata-free difference is admissible.
- **Residual-Structure** is what a primitive difference produces --- the quotient `Q^1 = C^1 / im(d_0)` and whatever persists, composes, stabilizes, or records downstream.

The dependency is therefore the acyclic ladder

``​` text
carrier-Structure  ->  primitive difference  ->  residual-Structure
``​`

with no closing edge: the carrier-Structure that grounds a difference is never the residual-Structure that the difference produces. The apparent circle --- structure needs difference, difference needs structure --- is blocked at the current formal layer by distinguishing carrier-Structure from residual-Structure. This establishes carrier-first definability, not difference-first origin.

This boundary mints no authority. A nonzero primitive-difference class (`Q^1 != 0`) is not authority, and membership in either channel is not authority. Authority is earned only at the terminalized finite descent.

`OmegaCosmology.Ontology.Real0` in this deposit is a two-constructor inductive. `OmegaCosmology.Ontology.Anomalon` is not in this deposit, so the carrier-precondition typing claimed for that module is not a theorem here.

2.2 Carrier Is Not Yet Root

A carrier is not root space, not container, and not a repeatable-engagement substrate. A carrier is the first declared support structure that lets a represented difference become typeable.

This creates a live fork in the Anomalon boundary:

``​` text
Carrier-first survival:
  given a declared carrier, represented differences, residuals, and terminal statuses can be typed.

Difference-first origin:
  every carrier is itself residual from a prior primitive obstruction.
``​`

The first direction is not a theorem of this deposit: the cited carrier-first Lean names are absent. The second remains open.

Therefore the program must not say "the carrier is primitive/root." It must say: the carrier is the first witness-bearing support admitted by the current descent window. If a deeper packet shows that the carrier itself descends from a prior obstruction, then the carrier is demoted to residual structure. If no such packet is found, the carrier remains a primitive support obligation for that window.

The Anomalon boundary permits hidden lower layers. If carrier, observer, orientation, or witnessability cannot be derived, they must be named as candidate primitives rather than smuggled in as silent background.

The next Matryoshka audit asks whether each pre-carrier obligation can be derived from Primitive Difference plus Structure, must be marked as a candidate primitive, or must remain unknown:

``​` text
Support
Boundary
Address
Orientation
Comparison
Multiplicity
Persistence
Witnessability
Zero / nonzero
Inside / outside
Mark / trace
Repeatability
``​`

The disciplined boundary is now:

``​` text
No represented difference without carrier.
No authority without descent.
No ontology before witness.
``​`

The open question is sharper: is carrier itself residual structure from a deeper obstruction, or is carrier the first irreducible support obligation of any knowable difference?

2.3 SPK-COSMO Result: Carrier-First Survival and the Addressability Threshold

The SPK-COSMO-002 review (2026-06-19) evaluated the "ProtoSupport" candidate layer below `CarrierStructure`. The resulting scoped findings refine the boundary:

- **Carrier-first survival** is operationally supported: represented difference is typed over declared `CarrierStructure`.
- **Boundary-first / co-arising typed event** is the authority-safe interpretation, preventing both carrier-origin and difference-first overclaims without a witness.
- **Functional addressability** (`Address → Mark`) collapses into `CarrierSkeleton` by reconstructing directed incidence.
- **Binary addressability** (`Address → Mark → Prop`) also collapses into `CarrierSkeleton`: the witness graph of matched address/mark pairs supplies directed incidence.
- **Unary or non-binary markability/addressability** remains the next open lower-layer test only if it does not expose an address domain together with a mark domain, a selector, or an address-mark relation.

`Ontology.AddressabilityThreshold` is not in this deposit, so the collapse of functional and binary addressability is not a theorem here. The remaining open question is whether anything weaker than binary addressability remains meaningful enough to support represented difference.

This result asserts no primitive-cosmology terminalization, no difference-first origin, and no carrier primitiveness.

2.4 The Anomalon Is a Restart Boundary, Not a Beginning of Reality

The Anomalon is not the first primitive thing and not the beginning of reality. A beginning, in the metaphysical sense, invites an immediate regress: what began the beginning, what carrier held it, what distinguished it as first, and what witnessed that priority? PaperFOC000c therefore does not use beginning as an origin claim.

Two narrower meanings are admissible.

First, a beginning may be a **run-boundary**: the first admissible packet in a declared run. A run begins when a representation-layer mark is packetized under a declared carrier/window, observer, terminal target, and authority ceiling.

Second, a beginning may be a **restart after terminal obstruction**. In that sense:

``​` text
Anomalon = terminal unresolvable residual relative to S(n)
``​`

If all admitted repairs fail, and the current carrier/window cannot resolve the obstruction, the residual may terminalize as an Anomalon. The Anomalon does not solve the obstruction by itself. It permits only three lawful continuations:

``​` text

1. typed refusal: this system cannot resolve the obstruction;
2. lift request: add a licensed degree of freedom, symbol, witness, or carrier extension;
3. restart seed: re-enter the Symbol Game with the residual as the next seed.
``​`

The corrected role is therefore:

``​` text
The Anomalon is not the beginning of reality.
It is the boundary object produced when a finite authority system exhausts its admitted repairs and still contains typed obstruction.
It is the residual that forces the next question.
``​`

A fully obstructed state is also not nothing. In this calculus:

``​` text
nothing = no typed mark, no difference, no structure, no witness
all obstruction = maximal typed residual under current rules
``​`

Those are different states. If the whole current system becomes obstruction, the Anomalon is the typed remainder saying that this system cannot close itself under its current degrees of freedom. A lift may be requested only with a preservation witness; restart permission alone mints no authority.

In particular, the restart firewall distinguishes a requested lift from an authorized lift. A lift request (`LIFT_REQUEST`) records the need for extended degrees of freedom. An authorized lift transition (`LIFT_AUTHORIZED`) requires a validated `LiftPreservationWitness` with a strictly positive preservation metric ($\Delta_\Lambda > 0$) certifying that carrier extension preserves the prior state without ungrounded mutation. Without this witness, any attempt to promote an Anomalon boundary object to authority or authorize continuation fails closed.

The Lean target is `TerminalResidual` plus `AnomalonSeed`. The firewall theorem is:

``​` text
AnomalonSeed does not imply authority.
AnomalonSeed only permits typed refusal, lift request, or next-seed generation.
``​`

This makes the old Anomalon intuition a recursion boundary rather than a root ontology.

2.5 Minimal Knowability Closure

The sharper question is not where the universe began. The authority-safe question is:

``​` text
What is the minimal structure a system must have for it to be knowable as a system at all?
``​`

Not physically exist. Not metaphysically exist. Be knowable, finite or infinite, by an observer capable of gauge, difference, repair, and terminal judgment.

At this boundary, beginning is not an event. Beginning is a minimal knowability closure:

``​` text
A system begins for this calculus when it has enough internal structure to support:
local state,
gauge variation,
comparison,
coboundary,
local/global mismatch,
residual,
observer cost,
and a rule for repair, refusal, or lift.
``​`

Anything below that threshold may be represented, marked, or occur in some non-terminal sense, but it is not yet a system-for-this-calculus. It cannot be measured as finite, infinite, structured, obstructed, repaired, or terminalized until those roles become jointly definable.

A Minimal Knowable System therefore contains these roles:

  Required role                       If absent, what fails
  ----------------------------------- ----------------------------------------------
  Carrier/support                     no local assignment
  Local state                         no represented difference
  Gauge                               no removable artifact
  Coboundary / primitive difference   no primitive difference
  Local/global comparison             no local/global defect
  Quotient residual                   no irreducible residual
  Closure defect                      no local/global defect
  Observer norm / cost                no obstruction mass
  Terminal rule                       no authority boundary
  Continuation rule                   no continuation under unresolved obstruction

**Scope Qualification.** The ten-role Minimal Knowable System is a proposed interface specification for systems to be terminalizable under this finite obstruction calculus. Its Boolean completeness check verifies whether a candidate system populates all ten declared interface slots within this calculus; it does not demonstrate or claim that these roles are ontologically necessary for knowability in general.

The safe claim is:

``​` text
Any system knowable under the Omega/Anomalon calculus must instantiate this minimal structure, or an equivalent translation of it.
``​`

The unsafe overclaim is:

``​` text
Anything lacking this cannot exist.
``​`

PaperFOC000c does not make that overclaim. It claims only that anything lacking this role-complete package cannot be admitted as a knowable, terminalizable system under this calculus.

This also gives the non-teleological obstruction-management rule:

``​` text
Obstruction cannot vanish without an explicit coboundary repair.
It must be repaired, quotiented, dissipated, lifted, recorded, or refused.
``​`

This is not a physics-first thermodynamic axiom. It is the abstract persistence condition for knowability: a system that cannot transform obstruction cannot remain terminally coherent as a system-for-this-calculus. Physical thermodynamics may be one representation-layer realization of that rule, not its root authority.

This reframes the Anomalon again. The Anomalon is the typed failure of closure inside a Minimal Knowable System. It says:

``​` text
The current system is not closed under its own rules.
``​`

Then the only lawful continuations remain refusal, lift request, or restart with the residual as seed.

The Lean target is `MinimalKnowableSystem`: a role-complete package plus an impossibility table showing what fails when each required role is removed. Its firewall theorem states that an MKS witness mints no metaphysical totality claim.

2.6 Surviving Primitive Difference

Primitive Difference was the right starting point because it is the first place where `local = global` can fail meaningfully. The failure, however, has to be classified with respect to an explicit finite boundary complex with verified coboundary composition $d^1 d^0 = 0$.

For an individual 1-cochain discrepancy $h \in C^1$:

``​` text
If h is exact (h = d^0 alpha in im(d^0)):
  its quotient residual vanishes: [h] = 0 in H^1.
  d^1 h = d^1 d^0 alpha = 0 forces Gamma_2 = 0.
  local = global after gauge.
  no survivor remains; it vanishes as gauge.
  (Note: [h] = 0 in H^1 describes this cochain; it does not assert that H^1 = 0 as a whole group.)

If Gamma_2 = ||d^1 h||_1 > 0:
  local data does not close (d^1 h != 0).
  the system exhibits active incoherence.
  it is not a stable obstruction.

If d^1 h = 0 (Gamma_2 = 0) and [h] != 0 in H^1:
  local data is closed, but not globally exact.
  local consistency exists, but no global gauge removes it.
  this is the first stable survivor.
``​`

Thus the beginning of knowable structure is not arbitrary primitive difference. It is primitive difference that survives local-to-global descent:

``​` text
Surviving Primitive Difference = closed non-exact primitive difference
``​`

Equivalently:

``​` text
If the failure is exact, it vanishes as gauge.
If the failure is not closed, it is active incoherence.
If the failure is closed but non-exact, it survives as structure.
``​`

This is the controlled crack. If local always equals global, there is no survivor. If local never closes, there is no stable system. Structure begins in the middle: local consistency with global non-removability.

`Ontology.SurvivingPrimitiveDifference` is not in this deposit. The finite statements proved here are in `lean4/FiniteBoundary.lean`: the three flag classifications, the integer cycle coboundary, the witness `applyD0 2 0 1 = (-2, 1, 1)`, the proof that `(1, 1, 1)` is not a coboundary, and the filled-triangle curvature `d1(1,0,0) = 1`. Python `CochainComplex.analyze_defect` checks the same carriers. This is not a general theorem that `H¹ = 0`, and it is not a proof of cosmic origin.

## 3. Compact Axiom Set

The compact axiom set is:

``​` text
Axiom 0: Primitive Difference is real.
Axiom 1: Structure is real.
Axiom 2: All claims must descend to Primitive Difference, Structure, or typed refusal.
Axiom 3: No representation layer has authority by default.
Axiom 4: Truth is terminalized structure under declared witness conditions.
``​`

In Lean, this is encoded as explicit data in `OmegaCosmology.Ontology` inside `lean4/OntologyBasic.lean`, not as global kernel axioms. `OmegaCosmology.Ontology.Anomalon` is not in this deposit. The §9 working hypothesis stays an open conjecture.

4.  Derived Vocabulary

The downstream vocabulary is interpreted as follows:

``​` text
time        = structure/order over differences
space       = structure/carrier over differences
object      = stabilized structure
identity    = certified non-difference
truth       = terminalized structure of a claim
meaning     = descent relation from representation-layer marks/traces to structure
fantasy     = representation-layer structure
bullshit    = unlicensed claim with no care for truth/meaning/possibility
mathematics = structured fantasy with high compression and witness discipline
computation = representation-layer structure with transition rules
``​`

These definitions are not licenses to overclaim. They are audit hooks. A repeatable-engagement claim still needs declared engagement conditions. A mathematical claim still needs witness discipline. A computation still needs declared transition rules. A fantasy may be meaningful as representation, but it receives no authority without descent.

5.  Claim Protocol

The system target is:

``​` text
Given representation-layer marks or traces, compose a packet.
Given a packet, find its primitive differences.
Given primitive differences, test for structure.
Given structure, certify, repair, lift, compose, stabilize, or refuse.
``​`

The terminal statuses are:

``​` text
certified
repaired
lifted
stabilized
refused
noRule
budgetUnknown
``​`

The positive statuses are authority-bearing only when descent has been witnessed. The negative statuses are not failures of rigor. They are typed refusals that prevent representation from masquerading as truth.

6.  The Core Formal Obligation

The core boundary principle is:

``​` text
NoAuthorityWithoutDescent:
  A claim has no terminal authority unless it descends to
  PrimitiveDifference, Structure, or typed refusal.
``​`

The corresponding Lean theorem is:

``​` lean
theorem no_authority_without_descent
    (packet : ClaimPacket)
    (h : packet.HasAuthority) :
    packet.DescendsToReal0
``​`

**Claim type: \[POLICY RULE\]** (`OmegaCosmology.Ontology.no_authority_without_descent`). This theorem is a policy invariant by construction. Because `HasAuthority` is defined definitionally as `DescendsToReal0 ∧ Authoritative`, the theorem extracts the first conjunct. It does not verify an algorithmic descent procedure or evaluate packet data; it establishes the formal policy definition that representation alone cannot possess authority. The term 'verified descent' is reserved for an executed certificate check against concrete packet data.

To ensure that the policy object is consistent and not vacuously uninhabited, `AnomalonAxiomSet` restricts its quantifiers to `ValidatedClaimPacket` (claim packets certified to be terminalized and whose authoritative status implies descent), and exhibits a concrete verified inhabitant `defaultAnomalonAxioms`.

**Falsifiability.** This boundary fails if a single claim can be exhibited that carries terminal authority while descending to none of Primitive Difference, Structure, or a typed refusal --- that is, if some representation-layer mark is shown to be authority-bearing with no witnessed descent. No such claim is admissible under the Lean encoding.

**Reproducibility.** The Lean in this deposit is `lean4/`. `py -3.12 verify_deposit.py --lean --test code/tests/test_anomalon_boundary.py` builds that package and checks the axiom census. An external copy under `lean4/quantum_mechanics/` is not part of this deposit.

7.  Finite Descent Is an Authority Protocol

Finiteness is not root ontology. Finiteness is the access discipline for bounded observers and machines. A finite packet is how a local observer earns the right to speak about structure.

This avoids two errors:

1.  treating infinite language as a superior root primitive;
2.  treating finite implementation as the whole of reality.

The the finite obstruction framework uses finite descent because humans and machines receive claims as finite packets, not because only finite things can be real.

8.  Intelligence Boundary

The Anomalon boundary also forces a definition of intelligence.

In the present public discourse, intelligence is often confused with prediction, fluency, speed, tool use, autonomy, or domination. Those are not intelligence at the root. They are behaviors inside representation layers. They may be useful. They may also be bullshit engines when they produce claims without descent, witness, or care for truth.

The Anomalon definition is stricter:

``​` text
Intelligence is the capacity to convert representation-layer marks or traces into meaningful packets,
descend those packets to Primitive Difference and Structure,
and terminalize the result without pretending.
``​`

An intelligent system must be able to:

``​` text
receive representation-layer marks or traces
compose a packet
declare the observer
identify primitive differences
detect structure
separate representation from authority
test repair, lift, stabilization, or refusal
return a terminal status
record residuals without hiding them
discover candidate primitives when descent fails
``​`

This definition is intentionally hostile to bullshit. A system that generates fluent claims without declared witness conditions is not intelligent in this sense. It is a proposal engine. It may be useful, but it has no terminal authority.

A simple object already shows the problem. Ask: what is a potato?

A potato may be a botanical tuber, a food object, a genetic lineage, a chemical energy store, an agricultural commodity, a legal category, a word in a language, a thing in a recipe, a thing that sprouts, a thing that rots, or an object of perception. None of these alone is "the potato" with root authority. Each is a structure seen under an observer. To know what a potato is, the system must declare the carrier, observer, comparison rules, identity conditions, persistence conditions, and terminalizer.

Therefore the question is not answered by naming. It is answered by descent.

``​` text
potato-as-botanical-structure
potato-as-food-structure
potato-as-market-structure
potato-as-language-structure
potato-as-perceived-object
``​`

Each packet may terminalize differently. The truth is not a single word. The truth is the terminalized structure of the claim under declared witness conditions.

This is why AGI and ASI discourse is mostly premature. A system that cannot say what kind of structure a potato is, under what observer, with what identity and persistence conditions, has no business claiming general intelligence. A system that cannot refuse an unlicensed question is not superintelligent. It is unsafe at the level of meaning.

Under the Anomalon boundary:

``​` text
AGI = broad packetization and descent across many representation layers.
ASI = generalized truthful terminalization across representation layers,
      including discovery of missing primitives and typed refusal of bullshit.
``​`

ASI is not "a machine that answers everything." It is a system that does not fake answers. It composes, descends, repairs, lifts, stabilizes, or refuses. It knows when a claim lacks authority. It can say noRule. It can say budgetUnknown. It can say unresolvableResidual. It can say: this representation has not earned truth.

That is intelligence under Primitive Difference and Structure.

9.  Working Hypothesis

The working cosmological hypothesis is:

``​` text
Structure is residual from failed, stabilized, or transformed obstruction removal.
``​`

**Claim type: \[CONJECTURE / OPEN\]** (PL-000c-1). This is the residual-Structure sense of §2.1 only. The stronger claim that residual-Structure exhausts all Structure --- equivalently, that primitive difference is ontologically prior --- is a declared open conjecture, not a theorem. Its discharge must begin carrier-first and must close red-team obligations Test 3 (difference precedes the relata) and Test 4 (cohomology presupposes its carrier). Carrier-first typeability, by contrast, is type-enforced (§2.1); carrier-origin/fundamentality is not (§2.2).

This note does not promote that hypothesis into a finished repeatable-engagement theorem. It records the witness path required before it earns repeatable-engagement authority:

``​` text
declare carrier
declare primitive differences
detect residual
test persistence
test composition
test stabilization
certify repeatable engagement
terminalize the claim
``​`

That is the Anomalon boundary.

10. What This Does Not Claim

- It does not claim a total cosmology, an exhaustive repair, or a replacement for repeatable-engagement domain models. `[SCOPE FENCE]`
- It does not claim that Primitive Difference is ontologically prior to Structure; the residual-exhausts-Structure / PD-prior reading of §9 is a declared open conjecture (PL-000c-1), not a theorem. `OPEN`
- It does not claim that carrier is primitive/root; carrier is a declared support obligation until a carrier-origin witness says otherwise (§2.2). `OPEN`
- It mints no authority on either reality channel: a nonzero primitive-difference class is not authority, and Structure-membership is not authority (§2.1). `[SCOPE FENCE]`
- It does not claim that the Anomalon is the first primitive thing or the beginning of reality; it is a terminal residual/restart boundary, and restart permission mints no authority (§2.4). `[SCOPE FENCE / FIREWALL]`
- It does not claim that anything lacking Minimal Knowable System roles cannot exist; it claims only that such a thing is not admitted as a knowable, terminalizable system under this calculus (§2.5). `[SCOPE FENCE]`
- It does not claim that arbitrary primitive difference is already structure; exact difference vanishes as gauge, active non-closure is not stable, and only closed non-exact difference is a survivor under this calculus (§2.6). `[SCOPE FENCE / FIREWALL]`
- It does not claim finiteness or infinity as root ontology; finiteness is an access discipline (§7). `[SCOPE FENCE]`
- The downstream-vocabulary entries of §4 are audit hooks, not derivations of those notions. `[DEFINITION]`

Changelog

The notes below record earlier drafts. The Lean module names they mention are not files in this deposit.

Version Note: v1.5 (2026-06-20):**Added §2.6, the Surviving Primitive Difference hinge; synchronized the Lean `SurvivingPrimitiveDifference` closed/non-exact survivor theorems with the claim/proof ledgers. Version Note: v1.4 (2026-06-20):** Added §2.5, the Minimal Knowable System / minimal knowability closure thesis; synchronized the Lean `MinimalKnowableSystem` role table and metaphysical-totality firewall with the claim/proof ledgers. Version Note: v1.3 (2026-06-20):**Added §2.3, the functional/binary addressability collapse threshold, and §2.4, the Anomalon restart-boundary doctrine; synchronized the Lean `TerminalResidual` / `AnomalonSeed` firewall and the claim/proof ledgers. Version Note: v1.2 (2026-06-19):** Added §2.2, "Carrier Is Not Yet Root"; split carrier-first typeability from the still-open difference-first carrier-origin claim; added the Matryoshka pre-carrier audit; and synchronized the Lean carrier-origin witness firewall. Version Note: v1.1 (2026-06-19):**Stratified the root boundary into carrier-Structure and residual-Structure (§2.1); declared the union a typed coproduct that mints no authority; fenced the PD-priority reading of §9 as an open conjecture; added the Lean reference `Ontology.Anomalon` and the carrier-first discharge of red-team Tests 3 and 4 (`FOC.RedTeamDischarge`, axiom-free); added the why-this-matters, related-work, falsifiability, reproducibility, and does-not-claim elements; created the per-paper Claim Ledger. Hygiene pass (Improver → Adversary). Version Note: v1 (June 2026):** Initial pre-print.

> **Pedagogical Crosswalk Notice:** Streamlined pedagogical exposition for this kernel is provided under [`100_mathematical_foundations/`](../100_mathematical_foundations/). This monograph remains the primary mathematical home.

Claim-ID body index (packaging)

  ID            Home
  ------------- -----------------------------------------------------
  `C1`          sibling `002_the_anomalon_boundary_claim_ledger.md`
  `C2`          sibling `002_the_anomalon_boundary_claim_ledger.md`
  `C3`          sibling `002_the_anomalon_boundary_claim_ledger.md`
  `C4`          sibling `002_the_anomalon_boundary_claim_ledger.md`
  `C5`          sibling `002_the_anomalon_boundary_claim_ledger.md`
  `C6`          sibling `002_the_anomalon_boundary_claim_ledger.md`
  `C7`          sibling `002_the_anomalon_boundary_claim_ledger.md`
  `C8`          sibling `002_the_anomalon_boundary_claim_ledger.md`
  `C9`          sibling `002_the_anomalon_boundary_claim_ledger.md`
  `C10`         sibling `002_the_anomalon_boundary_claim_ledger.md`
  `C11`         sibling `002_the_anomalon_boundary_claim_ledger.md`
  `C12`         sibling `002_the_anomalon_boundary_claim_ledger.md`
  `C13`         sibling `002_the_anomalon_boundary_claim_ledger.md`
  `C14`         sibling `002_the_anomalon_boundary_claim_ledger.md`
  `C15`         sibling `002_the_anomalon_boundary_claim_ledger.md`
  `C16`         sibling `002_the_anomalon_boundary_claim_ledger.md`
  `C17`         sibling `002_the_anomalon_boundary_claim_ledger.md`
  `COSMO-002`   sibling `002_the_anomalon_boundary_claim_ledger.md`

```

## `atlas/archive/070_pea/180_the_anomalon_boundary/zenodo_metadata.json`

- original: `atlas/archive/070_pea/180_the_anomalon_boundary/zenodo_metadata.json`
- sha256: `81e7fc05ee31d5311a6d4fab7ae9b9b69fbe9335a3fa392faf743b909214d6a5`
- words: 275

```json
{
  "title": "The Anomalon Boundary: Primitive Difference, Structure, and the Authority Boundary of Meaning",
  "upload_type": "publication",
  "publication_type": "preprint",
  "publication_date": "2026-10-23",
  "version": "2.1.1",
  "language": "eng",
  "access_right": "open",
  "license": "cc-by-4.0",
  "creators": [
    {
      "name": "Carroll, Jeremy H."
    }
  ],
  "description": "This paper establishes the root authority boundary of finite verification in its most cautious form: every authoritative claim must descend to Primitive Difference, Structure, or a typed refusal. We formalize the Anomalon not as a metaphysical beginning or cosmology, but strictly as a recursion and restart boundary: the boundary object produced when a finite authority system exhausts all admitted repairs and retains a typed obstruction. An Anomalon permits only three lawful continuations: typed refusal, lift request with a preservation witness, or next-iteration restart seed. We establish the Surviving Primitive Difference trichotomy: exact discrepancies vanish as gauge (quotient residual [h] = 0 in H^1), unclosed discrepancies represent active closure failure (Gamma_2 > 0), and closed non-exact discrepancies survive as stable structure ([h] != 0 in H^1, Gamma_2 = 0). Furthermore, we formalize the Minimal Knowable System (MKS) as a ten-role proposed interface specification for systems to be terminalizable under this calculus. This monograph assigns no authorization and changes no jurisdiction. It carries no operational authority or institutional standing.",
  "keywords": [
    "anomalon boundary",
    "primitive difference",
    "surviving primitive difference",
    "minimal knowable system",
    "finite obstruction calculus",
    "cohomology quotient",
    "exact rational arithmetic",
    "typed refusal",
    "restart boundary"
  ],
  "notes": "Manuscript and documentation: CC-BY-4.0. Python reference implementation and tests: Apache-2.0 / MIT. To verify the deposit locally, run 'py -3.12 -m pytest code/tests/test_anomalon_boundary.py' followed by 'py -3.12 verify_deposit.py --lean --test code/tests/test_anomalon_boundary.py'. Prepared republication edition dated 2026-10-23; not a new public deposit or DOI."
}

```

## `atlas/archive/070_pea/180_the_anomalon_boundary/docs/descriptions.md`

- original: `atlas/archive/070_pea/180_the_anomalon_boundary/docs/descriptions.md`
- sha256: `ca1f723d609b1c0c508514f3143f75a16c57fd1d25f874db83e7facd9157d9d4`
- words: 674

```markdown
# Scientific Description: The Anomalon Boundary

This deposit contains the complete research package for The Anomalon Boundary: Primitive Difference, Structure, and the Authority Boundary of Meaning, authored by Jeremy H. Carroll.

Series: 001_finite_obstruction_calculus  
Paper ID: 001_finite_obstruction_calculus/029_the_anomalon_boundary  
Version: 2.1.1 (2026-10-23)  

---

## 1. Context and Problem Statement

Theoretical modeling and representation systems often permit inherited structures (spacetime metrics, Hilbert spaces, continuum coordinates, probability measures) to speak as primitive or fundamental truths without witnessed descent. This monograph establishes the root authority boundary: every authoritative claim must descend to Primitive Difference, Structure, or a typed refusal. Rather than proposing a metaphysical origin, the paper establishes the Anomalon as a recursion and restart boundary produced when a finite verification system exhausts its admitted repairs while retaining typed obstruction.

---

## 2. Core Mathematical Contributions

1. Root Authority Boundary: Formulation of Real_0 = Primitive Difference union Structure, asserting that claims acquire operational authority only after witnessed descent.
2. Surviving Primitive Difference Trichotomy: Cohomological classification of 1-cochain discrepancies into exact gauge artifacts (VanishesAsGauge, [h] = 0 in H^1), unclosed active closure defects (ActiveIncoherence, Gamma_2 > 0), and closed non-exact survivors (SurvivingPrimitiveDifference, [h] != 0 in H^1, Gamma_2 = 0).
3. The Anomalon Boundary Specification: Characterization of the Anomalon as an unresolvable terminal residual permitting strictly three continuations: typed refusal, licensed lift request, or next-iteration restart seed.
4. Anomalon Non-Promotion and Active Restart Firewall: Firewall establishing that an Anomalon seed grants recursion permission, not operational authority. A lift request is distinguished from an authorized lift, which requires a validated LiftPreservationWitness with strictly positive preservation metric Delta_Lambda > 0.
5. Minimal Knowable System (MKS): Proposed interface specification of the ten-role complete package (carrier, state, gauge, coboundary, comparison, quotient residual, closure defect, observer norm, terminal rule, continuation rule) required for any system to be terminalizable under this calculus.

---

## 3. Mathematical Framework

- Finite Obstruction Complex: Discrete cochains C^0 -> C^1 -> C^2 with coboundaries d^0, d^1 satisfying d^1 o d^0 = 0.
- First Cohomology Survivor: Non-trivial cohomology class [h] in H^1 = ker d^1 / im d^0 representing persistent obstruction.
- Law of Non-Vanishing Obstruction: Invariant requiring that obstruction cannot vanish without an explicit coboundary repair or quotient operation.

---

## 4. Computational Implementation and Conformance

The package includes an audited Python reference implementation under `code/mod_anomalon_boundary_core.py` and a unit test suite under `code/tests/`:
- Cochain Defect Classification: Exact rational evaluation of defect mass, exactness, and closure defect from explicit boundary matrices d^0, d^1 with verified d^1 o d^0 = 0 via exact Gaussian elimination.
- Fail-Closed Input Validation: Rejection of mathematically inconsistent defects (such as exact cochains with non-zero curvature or negative norms).
- Anomalon Boundary Engine: Handles continuation requests, enforces the active firewall, and requires LiftPreservationWitness before granting lift authorization.
- MKS Validator: Validates role completeness across all ten essential system dimensions under declared scope boundaries.

---

## 5. Evaluator Soundness and Non-Claims

This monograph assigns no authorization, changes no jurisdiction, and confers no institutional standing. It does not assert a metaphysical cosmology, physical spacetime, or exhaustive repair. The Anomalon boundary is a recursion barrier, not an empirical assertion about the origin of reality.

---

## 6. Scope Boundaries and Falsifiability

- Bounded Discrete Complexes: Formal models apply to discrete cochain complexes and finite verification architectures.
- Falsifiability: The framework is falsified if an authoritative claim can be exhibited that descends to neither Primitive Difference, Structure, nor a typed refusal, or if an Anomalon seed is demonstrated to grant operational certification without external descent.

---

## 7. Deposit Contents

- `the_anomalon_boundary_monograph.md`: Canonical monograph manuscript.
- `the_anomalon_boundary_claim_ledger.md`: Claim status register.
- `the_anomalon_boundary_change_log.md`: Package version log.
- `code/mod_anomalon_boundary_core.py`: Python reference implementation.
- `code/tests/test_anomalon_boundary.py`: Unit test suite (8 tests).
- `lean4/`: Self-contained Lean 4 formalization package (`OntologyBasic.lean`, `Census.lean`, `lakefile.lean`, `lean-toolchain`).
- `docs/descriptions.md`: Scientific description register.
- `docs/references.md`: Bibliography and citation register.
- `pyproject.toml`, `zenodo_metadata.json`, `LICENSE`, `LICENSE-CODE`: Metadata and packaging.
- `verify_deposit.py`, `scripts/regen_sha256sums.py`, `tools/rebuild_release.py`: Deterministic verification and release tooling.

---

## 8. Citation and Verification Notice

To verify the deposit:
``​`bash
py -3.12 -m pytest code/tests/test_anomalon_boundary.py
py -3.12 verify_deposit.py --lean --test code/tests/test_anomalon_boundary.py
``​`

```

## `atlas/archive/070_pea/180_the_anomalon_boundary/docs/equation_locations.json`

- original: `atlas/archive/070_pea/180_the_anomalon_boundary/docs/equation_locations.json`
- sha256: `80f0ea8675f23725eb74cf6abb8c868b8e4940b6986c45742c9637e8edc0c39c`
- words: 9

```json
{"locations":[{"destination":{"page":4,"to":[407.37,418.63],"zoom":0.0},"equation_id":"90031bbe-ef3d-5e3a-8028-12bf8ac21eb7","equation_key":"E0001","expression_sha256":"bae6212968771f872d352b31e5ecc858023b60bb162f3e450430ae5bbeb7685b","marker":"math-E0001-0001","occurrence":1},{"destination":{"page":5,"to":[123.75,117.81],"zoom":0.0},"equation_id":"022bdb9b-9117-5a4c-81a3-bdaf8fb1abc5","equation_key":"E0002","expression_sha256":"f052628c3ee98d981f451b3e93884c535eb304f31ee1fc08d0ab117e033c26e4","marker":"math-E0002-0002","occurrence":2},{"destination":{"page":5,"to":[234.95,99.87],"zoom":0.0},"equation_id":"a4bb4b37-6e75-5fd5-b4f2-61f9c68d28a4","equation_key":"E0003","expression_sha256":"515a07b5c3c1d37fcf3f7230b1a2b6509445911355b5908d9d1ac594a82ba674","marker":"math-E0003-0003","occurrence":3}],"pdf_sha256":"1687569f471ccfebcdd62aa959115d1545f24149e2d0ec42246fa4d1ac1e0c07","scope":"Destination points only; not glyph recognition or truth verification.","status":"all_occurrences_located"}

```

## `atlas/archive/070_pea/180_the_anomalon_boundary/docs/references.md`

- original: `atlas/archive/070_pea/180_the_anomalon_boundary/docs/references.md`
- sha256: `776e6dcbe165cac7184486d5726dfc7aa6a1aa2eb5451a9a7f7e93825b96d705`
- words: 65

```markdown
# Bibliography & Reference Register: The Anomalon Boundary

1. Abramsky, S. and Brandenburger, A. (2011). *The Sheaf-Theoretic Structure of Non-Locality and Contextuality*. New Journal of Physics, 13:113036.
2. Hatcher, A. (2002). *Algebraic Topology*. Cambridge University Press.
3. Shannon, C. E. (1948). *A Mathematical Theory of Communication*. Bell System Technical Journal, 27(3):379–423.
4. Carroll, J. H. (2026). *Primitive Axiomatics of Finite Obstruction Calculus*. Concept DOI: 10.5281/zenodo.20651224.

```

## `atlas/archive/070_pea/180_the_anomalon_boundary/docs/rendered_text.txt`

- original: `atlas/archive/070_pea/180_the_anomalon_boundary/docs/rendered_text.txt`
- sha256: `378c74c0a0b82b69c7753b435eb8f4dcbba3a6fe86cdcdf3991d40ed19b5e542`
- words: 4784

```text
The Anomalon Boundary: Primitive Difference, Structure, and
           the Authority Boundary of Meaning
                                                    Jeremy H. Carroll
                                                       2026-10-23
                                                      Version 2.1.1

Abstract
This note states the root authority boundary used by the the finite obstruction framework in its most cautious form.
It does not claim that ordinary language, computation, repeatable-engagement protocols, probability, geometry, or
infinity are root primitives. It claims that every authoritative claim must descend to primitive difference, structure, or
typed refusal.
The proposed root boundary is:
Real_0 = Primitive Difference union Structure

where primitive difference is obstruction itself, and structure is what persists, composes, stabilizes, records, or results
from obstruction.

Context
Relation to PaperFOC000: PaperFOC000c states the root boundary. PaperFOC000 supplies the finite obstruction
calculus that operates once a bounded carrier/window and observer discipline have been declared.
0. Program Statement
This paper is not an attempt to add another theory of everything to the existing catalog. A theory of everything typically
begins inside inherited representation layers — space, time, object, coordinate, computation, probability, continuum,
Hilbert space — and then tries to make those layers total.
The Anomalon program begins earlier.
It asks which claims have authority before any inherited representation layer is allowed to speak as root. Its proposed
answer is deliberately small:
Real_0 = Primitive Difference union Structure

Primitive Difference is obstruction itself. Structure is what persists, composes, stabilizes, records, or results from
obstruction.
Everything else is downstream. Time, space, coordinate, computation, probability, geometry, finiteness, infinity, and
Hilbert space may become useful typed structures, observers, interfaces, lifts, or residual packets. None has authority
solely because a tradition, notation, or institution can represent it.
The purpose of the the finite obstruction framework is therefore not to generate persuasive explanations. It is to compose
representation-layer marks or traces into packets, descend those packets to primitive differences, test for structure,
and terminalize the result as certified, repaired, lifted, stabilized, refused, no-rule, budget-unknown, or unresolvable
residual.
This is a calculus of meaning, truth, and real possibility. It is also a firewall against unverified assertion: claims made
without licensed descent, witness, or empirical ground.
PaperFOC000 supplies the finite degree-1 descent window. PaperFOC000a shows that lawful observer geometry need
not be scalar. PaperFOC000b defines the observer object relative to which a defect is measured and terminalized.
PaperFOC000c states the root authority boundary that makes those papers part of one program.
0.1 Anti-TOE Boundary



                                                            1
This is not a theory of everything. It is an authority calculus for deciding what any theory, model, representation,
fantasy, computation, measurement, or cosmology must provide before it can claim truth. It establishes the boundary
of what must be shown under descent before representation-layer structures can assert authority.
0.2 Why This Matters
Mean-field reasoning, fluent language models, and persuasive theories share one failure mode: they let a representation
assert authority without a witnessed descent. Anyone building a verifier, an evaluator, or a safety gate needs a precise
line between a claim that has earned terminal authority and a claim that has only been represented well. This note
states that line in its most cautious form, so downstream papers and code can cite one checkable boundary instead of
re-deriving it.
0.3 Related Work and Positioning
The nearest neighbors are internal: PaperFOC000 (finite obstruction calculus), PaperFOC000a (non-scalar observer
geometry), and PaperFOC000b (the observer object) supply the machinery this note sits beneath; Papers 024 (the
Authority Firewall), 027 (Finite Authority and Non-Terminal Computation), and 031 (the Authority Gap) develop
the evidence-versus-authority separation this boundary formalizes. Mathematically the lineage is obstruction theory
read computationally and finitely, alongside the sheaf-theoretic account of contextuality (Abramsky & Brandenburger,
The Sheaf-Theoretic Structure of Non-Locality and Contextuality, New J. Phys. 13 (2011), arXiv:1102.0264), where
contextuality is exactly an obstruction to a global section; the contribution here is not new homology but an explicit
authority discipline laid over it. The note does not compete with theories of everything — it states what any such
theory must show under descent before it can claim truth.
1. What Is Real? What Is Truth? What Are You? Who Are You?
A representation is not real solely because it can be named, counted, drawn, predicted, or used. A mark becomes
authority-bearing only after it descends to Primitive Difference, Structure, or typed refusal.
A Shannon bit is therefore not root-real. It is a representation-layer counting unit over a declared distinction protocol.
It may be useful after a packet declares what is being distinguished, who is observing, how the distinction descends,
and what structure persists. Without that descent, the bit is only a mark in a coding scheme.
The void is not root-real either. Absence-language can be useful as refusal, boundary, missing support, or zero residual,
but the word void does not name a primitive thing. If a supposed void makes a difference, the difference is what enters
the calculus. If it leaves no primitive difference and no structure, it carries no positive authority.
The phrase quantum\field is not a root object in this ontology. It can appear only inside a representation-layer packet,
and the phrase itself has no root authority. A packet that uses such notation must still declare its carrier, observer,
primitive differences, witnesses, residuals, repeatable-engagement conditions, and terminal status.
Truth is terminalized structure under declared witness conditions. It is not fluency, consensus, institutional permission,
prediction success by itself, or the ability to write a symbol. Truth is what remains after a claim packet has been forced
through descent and has received a licensed terminal status.
What are you? At this boundary, you are not a primitive essence. You are a stabilized structure that receives
representation-layer marks or traces, composes claim packets, tests primitive differences, records witnesses, and ter-
minalizes what can be terminalized.
Who are you? You are an identity only where certified non-difference preserves a structure across the relevant com-
parisons. Identity is not assumed. It is witnessed.
2. Boundary Statement
The root vocabulary is deliberately small:
PrimitiveDifference
Structure
Obstruction
Carrier
Observer
Witness



                                                            2
Residual
TerminalStatus

Terms such as time, space, coordinate, Hilbert space, computation, probability, triangle, infinity, and finiteness are not
root primitives. They may enter as typed structures, interfaces, lifts, observers, or residual packets. They have no
authority solely because they can be represented.
This distinction matters because language can promote representation into authority without a witness. The Anomalon
boundary forbids that promotion.
2.1 Stratified Boundary: Carrier-Structure and Residual-Structure
The union in Real_0\=\Primitive\Difference\union\Structure is a typed coproduct, not a set union and not a
derivation:
Real_0 = Primitive Difference     ⊔   Structure

The ⊔ joins two independently posited reality channels (Axiom 0 and Axiom 1). At the root it asserts no reduction of
one channel to the other — neither is a root primitive built from the other — and no origin of either. It is an authority-
descent boundary, not a generation chain. The definability ladder below refines the Structure channel internally;
whether that channel reduces to Primitive Difference is the open conjecture of §9, not a root assertion.
The word Structure carries two typed senses that must not be conflated, because they sit on opposite sides of the
difference operator:
 • Carrier-Structure is a declared carrier together with its local-state assignments — the Source of a primitive differ-
   ence, the cochain C^0 over a finite carrier. It is a declared precondition of any primitive difference: the coboundary
   d_0\:\C^0\‑\TU\textgreater{}\C^1 is undefinable without it, and no relata-free difference is admissible.
 • Residual-Structure is what a primitive difference produces — the quotient Q^1\=\C^1\/\im(d_0) and whatever
   persists, composes, stabilizes, or records downstream.
The dependency is therefore the acyclic ladder
carrier-Structure   ->   primitive difference     ->   residual-Structure

with no closing edge: the carrier-Structure that grounds a difference is never the residual-Structure that the difference
produces. The apparent circle — structure needs difference, difference needs structure — is blocked at the current
formal layer by distinguishing carrier-Structure from residual-Structure. This establishes carrier-first definability, not
difference-first origin.
This boundary mints no authority. A nonzero primitive-difference class (Q^1\!=\0) is not authority, and membership
in either channel is not authority. Authority is earned only at the terminalized finite descent.
OmegaCosmology.Ontology.Real0 in this deposit is a two-constructor inductive. OmegaCosmology.Ontology.Anomal
on is not in this deposit, so the carrier-precondition typing claimed for that module is not a theorem here.
2.2 Carrier Is Not Yet Root
A carrier is not root space, not container, and not a repeatable-engagement substrate. A carrier is the first declared
support structure that lets a represented difference become typeable.
This creates a live fork in the Anomalon boundary:
Carrier-first survival:
  given a declared carrier, represented differences, residuals, and terminal statuses can be typed.

Difference-first origin:
  every carrier is itself residual from a prior primitive obstruction.

The first direction is not a theorem of this deposit: the cited carrier-first Lean names are absent. The second remains
open.
Therefore the program must not say “the carrier is primitive/root.” It must say: the carrier is the first witness-bearing
support admitted by the current descent window. If a deeper packet shows that the carrier itself descends from a prior


                                                             3
obstruction, then the carrier is demoted to residual structure. If no such packet is found, the carrier remains a primitive
support obligation for that window.
The Anomalon boundary permits hidden lower layers. If carrier, observer, orientation, or witnessability cannot be
derived, they must be named as candidate primitives rather than smuggled in as silent background.
The next Matryoshka audit asks whether each pre-carrier obligation can be derived from Primitive Difference plus
Structure, must be marked as a candidate primitive, or must remain unknown:
Support
Boundary
Address
Orientation
Comparison
Multiplicity
Persistence
Witnessability
Zero / nonzero
Inside / outside
Mark / trace
Repeatability

The disciplined boundary is now:
No represented difference without carrier.
No authority without descent.
No ontology before witness.

The open question is sharper: is carrier itself residual structure from a deeper obstruction, or is carrier the first irre-
ducible support obligation of any knowable difference?
2.3 SPK-COSMO Result: Carrier-First Survival and the Addressability Threshold
The SPK-COSMO-002 review (2026-06-19) evaluated the “ProtoSupport” candidate layer below CarrierStructure.
The resulting scoped findings refine the boundary:
 • Carrier-first survival is operationally supported: represented difference is typed over declared CarrierStructure.
 • Boundary-first / co-arising typed event is the authority-safe interpretation, preventing both carrier-origin and
   difference-first overclaims without a witness.
 • Functional addressability (Address\→\Mark) collapses into CarrierSkeleton by reconstructing directed inci-
   dence.
 • Binary addressability (Address\→\Mark\→\Prop) also collapses into CarrierSkeleton: the witness graph of
   matched address/mark pairs supplies directed incidence.
 • Unary or non-binary markability/addressability remains the next open lower-layer test only if it does not expose
   an address domain together with a mark domain, a selector, or an address-mark relation.
Ontology.AddressabilityThreshold is not in this deposit, so the collapse of functional and binary addressability is not a
theorem here. The remaining open question is whether anything weaker than binary addressability remains meaningful
enough to support represented difference.
This result asserts no primitive-cosmology terminalization, no difference-first origin, and no carrier primitiveness.
2.4 The Anomalon Is a Restart Boundary, Not a Beginning of Reality
The Anomalon is not the first primitive thing and not the beginning of reality. A beginning, in the metaphysical sense,
invites an immediate regress: what began the beginning, what carrier held it, what distinguished it as first, and what
witnessed that priority? PaperFOC000c therefore does not use beginning as an origin claim.
Two narrower meanings are admissible.
First, a beginning may be a run-boundary: the first admissible packet in a declared run. A run begins when a
representation-layer mark is packetized under a declared carrier/window, observer, terminal target, and authority ceil-
ing.


                                                            4
Second, a beginning may be a restart after terminal obstruction. In that sense:
Anomalon = terminal unresolvable residual relative to S(n)

If all admitted repairs fail, and the current carrier/window cannot resolve the obstruction, the residual may terminalize
as an Anomalon. The Anomalon does not solve the obstruction by itself. It permits only three lawful continuations:

1. typed refusal: this system cannot resolve the obstruction;
2. lift request: add a licensed degree of freedom, symbol, witness, or carrier extension;
3. restart seed: re-enter the Symbol Game with the residual as the next seed.

The corrected role is therefore:
The Anomalon is not the beginning of reality.
It is the boundary object produced when a finite authority system exhausts its admitted repairs and still
 ↪  contains typed obstruction.
It is the residual that forces the next question.

A fully obstructed state is also not nothing. In this calculus:
nothing = no typed mark, no difference, no structure, no witness
all obstruction = maximal typed residual under current rules

Those are different states. If the whole current system becomes obstruction, the Anomalon is the typed remainder
saying that this system cannot close itself under its current degrees of freedom. A lift may be requested only with a
preservation witness; restart permission alone mints no authority.
In particular, the restart firewall distinguishes a requested lift from an authorized lift. A lift request (LIFT_REQUEST)
records the need for extended degrees of freedom. An authorized lift transition (LIFT_AUTHORIZED) requires a
validated LiftPreservationWitness with a strictly positive preservation metric (ΔΛ > 0) certifying that carrier
extension preserves the prior state without ungrounded mutation. Without this witness, any attempt to promote an
Anomalon boundary object to authority or authorize continuation fails closed.
The Lean target is TerminalResidual plus AnomalonSeed. The firewall theorem is:
AnomalonSeed does not imply authority.
AnomalonSeed only permits typed refusal, lift request, or next-seed generation.

This makes the old Anomalon intuition a recursion boundary rather than a root ontology.
2.5 Minimal Knowability Closure
The sharper question is not where the universe began. The authority-safe question is:
What is the minimal structure a system must have for it to be knowable as a system at all?

Not physically exist. Not metaphysically exist. Be knowable, finite or infinite, by an observer capable of gauge,
difference, repair, and terminal judgment.
At this boundary, beginning is not an event. Beginning is a minimal knowability closure:
A system begins for this calculus when it has enough internal structure to support:
local state,
gauge variation,
comparison,
coboundary,
local/global mismatch,
residual,
observer cost,
and a rule for repair, refusal, or lift.

Anything below that threshold may be represented, marked, or occur in some non-terminal sense, but it is not yet a
system-for-this-calculus. It cannot be measured as finite, infinite, structured, obstructed, repaired, or terminalized until
those roles become jointly definable.



                                                             5
A Minimal Knowable System therefore contains these roles:

                      Required role                       If absent, what fails
                      Carrier/support                     no local assignment
                      Local state                         no represented difference
                      Gauge                               no removable artifact
                      Coboundary / primitive difference   no primitive difference
                      Local/global comparison             no local/global defect
                      Quotient residual                   no irreducible residual
                      Closure defect                      no local/global defect
                      Observer norm / cost                no obstruction mass
                      Terminal rule                       no authority boundary
                      Continuation rule                   no continuation under unresolved obstruction



Scope Qualification. The ten-role Minimal Knowable System is a proposed interface specification for systems to
be terminalizable under this finite obstruction calculus. Its Boolean completeness check verifies whether a candidate
system populates all ten declared interface slots within this calculus; it does not demonstrate or claim that these roles
are ontologically necessary for knowability in general.
The safe claim is:
Any system knowable under the Omega/Anomalon calculus must instantiate this minimal structure, or an equivalent
↪   translation of it.

The unsafe overclaim is:
Anything lacking this cannot exist.

PaperFOC000c does not make that overclaim. It claims only that anything lacking this role-complete package cannot
be admitted as a knowable, terminalizable system under this calculus.
This also gives the non-teleological obstruction-management rule:
Obstruction cannot vanish without an explicit coboundary repair.
It must be repaired, quotiented, dissipated, lifted, recorded, or refused.

This is not a physics-first thermodynamic axiom. It is the abstract persistence condition for knowability: a system that
cannot transform obstruction cannot remain terminally coherent as a system-for-this-calculus. Physical thermodynam-
ics may be one representation-layer realization of that rule, not its root authority.
This reframes the Anomalon again. The Anomalon is the typed failure of closure inside a Minimal Knowable System.
It says:
The current system is not closed under its own rules.

Then the only lawful continuations remain refusal, lift request, or restart with the residual as seed.
The Lean target is MinimalKnowableSystem: a role-complete package plus an impossibility table showing what fails
when each required role is removed. Its firewall theorem states that an MKS witness mints no metaphysical totality
claim.
2.6 Surviving Primitive Difference
Primitive Difference was the right starting point because it is the first place where local\=\global can fail meaningfully.
The failure, however, has to be classified with respect to an explicit finite boundary complex with verified coboundary
composition 𝑑1 𝑑0 = 0.
For an individual 1-cochain discrepancy ℎ ∈ 𝐶 1 :




                                                              6
If h is exact (h = d^0 alpha in im(d^0)):
  its quotient residual vanishes: [h] = 0 in H^1.
  d^1 h = d^1 d^0 alpha = 0 forces Gamma_2 = 0.
  local = global after gauge.
  no survivor remains; it vanishes as gauge.
  (Note: [h] = 0 in H^1 describes this cochain; it does not assert that H^1 = 0 as a whole group.)

If Gamma_2 = ||d^1 h||_1 > 0:
  local data does not close (d^1 h != 0).
  the system exhibits active incoherence.
  it is not a stable obstruction.

If d^1 h = 0 (Gamma_2 = 0) and [h] != 0 in H^1:
  local data is closed, but not globally exact.
  local consistency exists, but no global gauge removes it.
  this is the first stable survivor.

Thus the beginning of knowable structure is not arbitrary primitive difference. It is primitive difference that survives
local-to-global descent:
Surviving Primitive Difference = closed non-exact primitive difference

Equivalently:
If the failure is exact, it vanishes as gauge.
If the failure is not closed, it is active incoherence.
If the failure is closed but non-exact, it survives as structure.

This is the controlled crack. If local always equals global, there is no survivor. If local never closes, there is no stable
system. Structure begins in the middle: local consistency with global non-removability.
Ontology.SurvivingPrimitiveDifference is not in this deposit. The finite statements proved here are in lean4/Fi
niteBoundary.lean: the three flag classifications, the integer cycle coboundary, the witness applyD0\2\0\1\=\(‑
2,\1,\1), the proof that (1,\1,\1) is not a coboundary, and the filled-triangle curvature d1(1,0,0)\=\1. Python
CochainComplex.analyze_defect checks the same carriers. This is not a general theorem that H 1 \=\0, and it is not a
proof of cosmic origin.

3. Compact Axiom Set
The compact axiom set is:
Axiom 0: Primitive Difference is real.
Axiom 1: Structure is real.
Axiom 2: All claims must descend to Primitive Difference, Structure, or typed refusal.
Axiom 3: No representation layer has authority by default.
Axiom 4: Truth is terminalized structure under declared witness conditions.

In Lean, this is encoded as explicit data in OmegaCosmology.Ontology inside lean4/OntologyBasic.lean, not as global
kernel axioms. OmegaCosmology.Ontology.Anomalon is not in this deposit. The §9 working hypothesis stays an open
conjecture.
4. Derived Vocabulary
The downstream vocabulary is interpreted as follows:
time         = structure/order over differences
space        = structure/carrier over differences
object       = stabilized structure
identity     = certified non-difference
truth        = terminalized structure of a claim
meaning      = descent relation from representation-layer marks/traces to structure
fantasy      = representation-layer structure
bullshit     = unlicensed claim with no care for truth/meaning/possibility



                                                             7
mathematics = structured fantasy with high compression and witness discipline
computation = representation-layer structure with transition rules

These definitions are not licenses to overclaim. They are audit hooks. A repeatable-engagement claim still needs de-
clared engagement conditions. A mathematical claim still needs witness discipline. A computation still needs declared
transition rules. A fantasy may be meaningful as representation, but it receives no authority without descent.
5. Claim Protocol
The system target is:
Given representation-layer marks or traces, compose a packet.
Given a packet, find its primitive differences.
Given primitive differences, test for structure.
Given structure, certify, repair, lift, compose, stabilize, or refuse.

The terminal statuses are:
certified
repaired
lifted
stabilized
refused
noRule
budgetUnknown

The positive statuses are authority-bearing only when descent has been witnessed. The negative statuses are not failures
of rigor. They are typed refusals that prevent representation from masquerading as truth.
6. The Core Formal Obligation
The core boundary principle is:
NoAuthorityWithoutDescent:
  A claim has no terminal authority unless it descends to
  PrimitiveDifference, Structure, or typed refusal.

The corresponding Lean theorem is:
theorem no_authority_without_descent
    (packet : ClaimPacket)
    (h : packet.HasAuthority) :
    packet.DescendsToReal0

Claim type: [POLICY RULE] (OmegaCosmology.Ontology.no_authority_without_descent). This theorem is a
policy invariant by construction. Because HasAuthority is defined definitionally as DescendsToReal0\∧\Authorit
ative, the theorem extracts the first conjunct. It does not verify an algorithmic descent procedure or evaluate packet
data; it establishes the formal policy definition that representation alone cannot possess authority. The term ‘verified
descent’ is reserved for an executed certificate check against concrete packet data.
To ensure that the policy object is consistent and not vacuously uninhabited, AnomalonAxiomSet restricts its quantifiers
to ValidatedClaimPacket (claim packets certified to be terminalized and whose authoritative status implies descent),
and exhibits a concrete verified inhabitant defaultAnomalonAxioms.
Falsifiability. This boundary fails if a single claim can be exhibited that carries terminal authority while descending
to none of Primitive Difference, Structure, or a typed refusal — that is, if some representation-layer mark is shown to
be authority-bearing with no witnessed descent. No such claim is admissible under the Lean encoding.
Reproducibility. The Lean in this deposit is lean4/. py\‑ 3.12\verify_deposit.py\‑ \/‑ lean\‑ \/‑ test\code/
tests/test_anomalon_boundary.py builds that package and checks the axiom census. An external copy under
lean4/quantum_mechanics/ is not part of this deposit.
7. Finite Descent Is an Authority Protocol




                                                           8
Finiteness is not root ontology. Finiteness is the access discipline for bounded observers and machines. A finite packet
is how a local observer earns the right to speak about structure.
This avoids two errors:
1. treating infinite language as a superior root primitive;
2. treating finite implementation as the whole of reality.
The the finite obstruction framework uses finite descent because humans and machines receive claims as finite packets,
not because only finite things can be real.
8. Intelligence Boundary
The Anomalon boundary also forces a definition of intelligence.
In the present public discourse, intelligence is often confused with prediction, fluency, speed, tool use, autonomy, or
domination. Those are not intelligence at the root. They are behaviors inside representation layers. They may be useful.
They may also be bullshit engines when they produce claims without descent, witness, or care for truth.
The Anomalon definition is stricter:
Intelligence is the capacity to convert representation-layer marks or traces into meaningful packets,
descend those packets to Primitive Difference and Structure,
and terminalize the result without pretending.

An intelligent system must be able to:
receive representation-layer marks or traces
compose a packet
declare the observer
identify primitive differences
detect structure
separate representation from authority
test repair, lift, stabilization, or refusal
return a terminal status
record residuals without hiding them
discover candidate primitives when descent fails

This definition is intentionally hostile to bullshit. A system that generates fluent claims without declared witness
conditions is not intelligent in this sense. It is a proposal engine. It may be useful, but it has no terminal authority.
A simple object already shows the problem. Ask: what is a potato?
A potato may be a botanical tuber, a food object, a genetic lineage, a chemical energy store, an agricultural commodity,
a legal category, a word in a language, a thing in a recipe, a thing that sprouts, a thing that rots, or an object of perception.
None of these alone is “the potato” with root authority. Each is a structure seen under an observer. To know what a
potato is, the system must declare the carrier, observer, comparison rules, identity conditions, persistence conditions,
and terminalizer.
Therefore the question is not answered by naming. It is answered by descent.
potato-as-botanical-structure
potato-as-food-structure
potato-as-market-structure
potato-as-language-structure
potato-as-perceived-object

Each packet may terminalize differently. The truth is not a single word. The truth is the terminalized structure of the
claim under declared witness conditions.
This is why AGI and ASI discourse is mostly premature. A system that cannot say what kind of structure a potato is,
under what observer, with what identity and persistence conditions, has no business claiming general intelligence. A
system that cannot refuse an unlicensed question is not superintelligent. It is unsafe at the level of meaning.
Under the Anomalon boundary:


                                                               9
AGI = broad packetization and descent across many representation layers.
ASI = generalized truthful terminalization across representation layers,
      including discovery of missing primitives and typed refusal of bullshit.

ASI is not “a machine that answers everything.” It is a system that does not fake answers. It composes, descends, repairs,
lifts, stabilizes, or refuses. It knows when a claim lacks authority. It can say noRule. It can say budgetUnknown. It
can say unresolvableResidual. It can say: this representation has not earned truth.
That is intelligence under Primitive Difference and Structure.
 9. Working Hypothesis
The working cosmological hypothesis is:
Structure is residual from failed, stabilized, or transformed obstruction removal.

Claim type: [CONJECTURE / OPEN] (PL-000c-1). This is the residual-Structure sense of §2.1 only. The stronger
claim that residual-Structure exhausts all Structure — equivalently, that primitive difference is ontologically prior —
is a declared open conjecture, not a theorem. Its discharge must begin carrier-first and must close red-team obligations
Test 3 (difference precedes the relata) and Test 4 (cohomology presupposes its carrier). Carrier-first typeability, by
contrast, is type-enforced (§2.1); carrier-origin/fundamentality is not (§2.2).
This note does not promote that hypothesis into a finished repeatable-engagement theorem. It records the witness path
required before it earns repeatable-engagement authority:
declare carrier
declare primitive differences
detect residual
test persistence
test composition
test stabilization
certify repeatable engagement
terminalize the claim

That is the Anomalon boundary.
10. What This Does Not Claim
 • It does not claim a total cosmology, an exhaustive repair, or a replacement for repeatable-engagement domain
   models. {[}SCOPE\FENCE{]}
 • It does not claim that Primitive Difference is ontologically prior to Structure; the residual-exhausts-Structure /
   PD-prior reading of §9 is a declared open conjecture (PL-000c-1), not a theorem. OPEN
 • It does not claim that carrier is primitive/root; carrier is a declared support obligation until a carrier-origin witness
   says otherwise (§2.2). OPEN
 • It mints no authority on either reality channel: a nonzero primitive-difference class is not authority, and Structure-
   membership is not authority (§2.1). {[}SCOPE\FENCE{]}
 • It does not claim that the Anomalon is the first primitive thing or the beginning of reality; it is a terminal resid-
   ual/restart boundary, and restart permission mints no authority (§2.4). {[}SCOPE\FENCE\/\FIREWALL{]}
 • It does not claim that anything lacking Minimal Knowable System roles cannot exist; it claims only that such a
   thing is not admitted as a knowable, terminalizable system under this calculus (§2.5). {[}SCOPE\FENCE{]}
 • It does not claim that arbitrary primitive difference is already structure; exact difference vanishes as gauge, active
   non-closure is not stable, and only closed non-exact difference is a survivor under this calculus (§2.6). {[}SCOPE
   \FENCE\/\FIREWALL{]}
 • It does not claim finiteness or infinity as root ontology; finiteness is an access discipline (§7). {[}SCOPE\FENCE{]}
 • The downstream-vocabulary entries of §4 are audit hooks, not derivations of those notions. {[}DEFINITION{]}
Changelog
The notes below record earlier drafts. The Lean module names they mention are not files in this deposit.
Version Note: v1.5 (2026-06-20):Added §2.6, the Surviving Primitive Difference hinge; synchronized the Lean
SurvivingPrimitiveDifference closed/non-exact survivor theorems with the claim/proof ledgers. Version Note:


                                                            10
v1.4 (2026-06-20): Added §2.5, the Minimal Knowable System / minimal knowability closure thesis; synchronized
the Lean MinimalKnowableSystem role table and metaphysical-totality firewall with the claim/proof ledgers. Ver-
sion Note: v1.3 (2026-06-20):Added §2.3, the functional/binary addressability collapse threshold, and §2.4, the
Anomalon restart-boundary doctrine; synchronized the Lean TerminalResidual / AnomalonSeed firewall and
the claim/proof ledgers. Version Note: v1.2 (2026-06-19): Added §2.2, “Carrier Is Not Yet Root”; split carrier-first
typeability from the still-open difference-first carrier-origin claim; added the Matryoshka pre-carrier audit; and syn-
chronized the Lean carrier-origin witness firewall. Version Note: v1.1 (2026-06-19):Stratified the root boundary into
carrier-Structure and residual-Structure (§2.1); declared the union a typed coproduct that mints no authority;
fenced the PD-priority reading of §9 as an open conjecture; added the Lean reference Ontology.Anomalon and
the carrier-first discharge of red-team Tests 3 and 4 (FOC.RedTeamDischarge, axiom-free); added the why-this-
matters, related-work, falsifiability, reproducibility, and does-not-claim elements; created the per-paper Claim
Ledger. Hygiene pass (Improver → Adversary). Version Note: v1 (June 2026): Initial pre-print.
   Pedagogical Crosswalk Notice: Streamlined pedagogical exposition for this kernel is provided under 100_mathematical_fou
   ndations/. This monograph remains the primary mathematical home.

Claim-ID body index (packaging)

                            ID           Home
                            C1           sibling 002_the_anomalon_boundary_claim_ledger.md
                            C2           sibling 002_the_anomalon_boundary_claim_ledger.md
                            C3           sibling 002_the_anomalon_boundary_claim_ledger.md
                            C4           sibling 002_the_anomalon_boundary_claim_ledger.md
                            C5           sibling 002_the_anomalon_boundary_claim_ledger.md
                            C6           sibling 002_the_anomalon_boundary_claim_ledger.md
                            C7           sibling 002_the_anomalon_boundary_claim_ledger.md
                            C8           sibling 002_the_anomalon_boundary_claim_ledger.md
                            C9           sibling 002_the_anomalon_boundary_claim_ledger.md
                            C10          sibling 002_the_anomalon_boundary_claim_ledger.md
                            C11          sibling 002_the_anomalon_boundary_claim_ledger.md
                            C12          sibling 002_the_anomalon_boundary_claim_ledger.md
                            C13          sibling 002_the_anomalon_boundary_claim_ledger.md
                            C14          sibling 002_the_anomalon_boundary_claim_ledger.md
                            C15          sibling 002_the_anomalon_boundary_claim_ledger.md
                            C16          sibling 002_the_anomalon_boundary_claim_ledger.md
                            C17          sibling 002_the_anomalon_boundary_claim_ledger.md
                            COSMO‑002    sibling 002_the_anomalon_boundary_claim_ledger.md




                                                           11

```

## `atlas/archive/070_pea/180_the_anomalon_boundary/docs/render_receipt.json`

- original: `atlas/archive/070_pea/180_the_anomalon_boundary/docs/render_receipt.json`
- sha256: `0ff4d172da719f7a653e007461f4add46e3871a3eed860bc1c63d98935417869`
- words: 5

```json
{"artifacts":{"the_anomalon_boundary_monograph.md":"671290551d67c60338b10d2c4df58b0a821b38c7be0798ff39564473ff7b81f4","the_anomalon_boundary_monograph.pdf":"1687569f471ccfebcdd62aa959115d1545f24149e2d0ec42246fa4d1ac1e0c07","the_anomalon_boundary_monograph.tex":"53b3187070243743e7223cda4625214371c416c30fab186a112d845e106b158c","the_anomalon_boundary_monograph.txt":"395be1a9efac1fac02f5cdecf81977fdef67a59df72e067a85f83d1768352909"},"builder_sha256":"d3928c3be21b8b92439a3070a7346ea8916e16dbd15966022249776c9d37f33f","formula_occurrences":3,"manuscript_sha256":"671290551d67c60338b10d2c4df58b0a821b38c7be0798ff39564473ff7b81f4","mathematical_truth":"not_assessed","md_tex_math":"ordered_structural_match","md_txt_math":"ordered_structural_match","missing_glyphs":0,"overfull_hboxes":0,"pandoc":"pandoc 3.7.0.2","paper_id":"f27e0879-92f4-4c20-933c-78e93f1c4d82","pdf":"fresh_compilation_bound_to_bytes","pdf_symbolic_equivalence":"not_established","preamble_sha256":"6a84cb5c9b615b71fbb657a6abdffe030db34bafeef389460560351282e7794d","registry_sha256":"0b22c034ddcf99186c7d90e314b08b86a4b0e64bca016f98d7f95f4558d10592","schema":"omega.render.v1","source_date_epoch":1792713600,"spine_sha256":"9128c1d1e8a544859e655b16d303fc919134bd7fa436fef80351317cbed33611","xelatex":"MiKTeX-XeTeX 4.16 (MiKTeX 25.12)"}

```

## `atlas/archive/070_pea/180_the_anomalon_boundary/lean4/axiom_report.txt`

- original: `atlas/archive/070_pea/180_the_anomalon_boundary/lean4/axiom_report.txt`
- sha256: `c9fd96146dd7d59ecfee792498b9653a4c8a7443b62230bacfcf29d59227060f`
- words: 194

```text
'OmegaCosmology.Ontology.no_authority_without_descent' does not depend on any axioms
'OmegaCosmology.Ontology.authoritative_status_is_not_enough' does not depend on any axioms
'OmegaCosmology.Ontology.terminalized_without_descent_is_refusal' does not depend on any axioms
'OmegaCosmology.Ontology.truth_packet_has_authority' does not depend on any axioms
'OmegaCosmology.Ontology.truth_packet_descends_to_structure' does not depend on any axioms
'OmegaCosmology.Ontology.truth_packet_descends_to_real0' does not depend on any axioms
'OmegaCosmology.Ontology.typed_refusal_is_terminalized' does not depend on any axioms
'OmegaCosmology.Ontology.primitive_difference_descent_terminalized' does not depend on any axioms
'OmegaCosmology.Ontology.structure_descent_terminalized' does not depend on any axioms
'OmegaCosmology.Ontology.defaultAnomalonAxioms' does not depend on any axioms
'AnomalonBoundary.exact_closed_vanishes' does not depend on any axioms
'AnomalonBoundary.unclosed_is_active' does not depend on any axioms
'AnomalonBoundary.closed_nonexact_survives' does not depend on any axioms
'AnomalonBoundary.c3_zero_coboundary' does not depend on any axioms
'AnomalonBoundary.c3_exact_witness' does not depend on any axioms
'AnomalonBoundary.c3_cycle_closed' does not depend on any axioms
'AnomalonBoundary.c3_cycle_not_exact' depends on axioms: [propext, Quot.sound]
'AnomalonBoundary.filled_triangle_comp' depends on axioms: [propext, Quot.sound]
'AnomalonBoundary.filled_triangle_curvature' does not depend on any axioms
'AnomalonBoundary.bad_square_not_complex' does not depend on any axioms
'AnomalonBoundary.request_refusal' does not depend on any axioms
'AnomalonBoundary.request_lift' does not depend on any axioms
'AnomalonBoundary.request_restart' does not depend on any axioms
'AnomalonBoundary.authorize_positive' does not depend on any axioms
'AnomalonBoundary.authorize_zero' does not depend on any axioms
'AnomalonBoundary.anomalon_does_not_promote' does not depend on any axioms
'AnomalonBoundary.full_roles_complete' does not depend on any axioms
'AnomalonBoundary.broken_roles_incomplete' does not depend on any axioms

```

## `atlas/archive/070_pea/180_the_anomalon_boundary/lean4/lake-manifest.json`

- original: `atlas/archive/070_pea/180_the_anomalon_boundary/lean4/lake-manifest.json`
- sha256: `0ac2955ac6733c407c5f377efb18050c6037d637e6087b3220548b447969cfcc`
- words: 12

```json
{"version": "1.2.0",
 "packagesDir": ".lake/packages",
 "packages": [],
 "name": "anomalon_boundary",
 "lakeDir": ".lake",
 "fixedToolchain": false}

```
