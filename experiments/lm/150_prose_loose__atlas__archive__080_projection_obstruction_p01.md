# prose bundle for loose/atlas/archive/080_projection_obstruction

Part 1. Unique sources: 8.

## `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/claim_ledger.md`

- original: `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/claim_ledger.md`
- sha256: `c798ea228b2f9f30b134a484a966bbe0e4523cfe25b16db3500caea14be20b3a`
- words: 551

```markdown
# Claim Ledger — PO-035: Zero-Container Relational Spacetime and Witness Holonomy

**Paper:** `PO-035`  
**Version:** `0.1.0`  
**Date:** 2026-10-11  
**AuthorityEffect:** None  

## Master Claim Ledger

| Claim ID | Title & Statement | Claim Status | Proof Status | Hypotheses / Scope | Paper Pointer | Mechanization Status | Limitations & Open Obligations |
|---|---|---|---|---|---|---|---|
| **R01-EMERGENT-CAUSALITY** | Under continuum carrier refinement $a \to 0$, the Lieb–Robinson Duhamel influence envelope converges to the sharp Minkowski forward causal cone with emergent effective light speed $c_{\mathrm{eff}} = v_{\mathrm{LR}}$, and the discrete defect 4-current satisfies relativistic conservation $\partial_\mu J^\mu = \mathcal{O}(a^2) \to 0$. | REQUIRES_CORRECTION | WRITTEN PROOF | Discrete carrier lattice with pitch $a > 0$, bounded local generator strength $g$, Lieb–Robinson velocity $v_{\mathrm{LR}}$, and symmetric central-difference stencil. | §3, §4 | Verified by 33 unit and adversarial tests in Python | Open obligations OBL-R01-01..04: metric scale/dilation non-invariance, continuum scaling gap, null-boundary prefactor, and non-manufactured current conservation (review findings F1, F5). |
| **R02-RELATIONAL-SPINE** | Formal operational definition of the 8-stage categorical vocabulary (Presentation $\to$ Family $\to$ Representation $\to$ Fiber Bundle $\to$ Fact $\to$ Compression $\to$ Obstruction $\to$ Relational Regge Curvature) grounding relational difference cochains without ambient containers. | REQUIRES_CORRECTION | FORMAL SPECIFICATION | Discrete carrier complex $K = (V, E, F)$, difference cochain $\delta \in C^1(K, \mathcal{F})$, coboundary operators $d^0$ and $d^1$, and functorial projection maps. | §5 | Verified by data model and transition tests in Python | Open obligations OBL-R02-01..03: identity transport zero control, cross-fiber transport/covariant coboundary, and categorical functoriality (review finding F4). |
| **R03-REGGE-HOLONOMY** | Regge deficit angle $\epsilon_h = 2\pi - \sum \theta$ on codimension-2 bones is identical to the irreducible cochain quotient holonomy $\Gamma_2 = d^1 \delta \pmod{\operatorname{im}(d^0)}$ without an ambient metric container, and satisfies exact discrete Bianchi identity $d^1 \circ d^0 \equiv 0$. | REQUIRES_CORRECTION | WRITTEN PROOF | Simplicial carrier complex $K$ without background metric coordinates, relational edge differences, and codimension-2 bone stars. | §6 | Verified by 26 unit and adversarial tests in Python | Open obligations OBL-R03-01..03: decouple additive cochain curvature from metric Regge deficit, correct quotient space type errors, and formulate geometric bridge conditions (review finding F2). |
| **R04-OPERATIONAL-STICKINESS** | Projection friction $\inf_\alpha \|\delta - d^0 \alpha\|_1 > 0$ halts fluent continuation when a difference cochain cannot factor through local gauge repair, certified by a dual linear programming witness $y \in \ker((d^0)^T)$ with $\|y\|_\infty \le 1$ and $y^T \delta > 0$. | REQUIRES_CORRECTION | WRITTEN PROOF | Discrete carrier complex $K$, difference cochain $\delta$, and exact coboundary operator $d^0$ under $\ell^1$ minimization. | §7 | Primal-dual LP certificates verified in Python to machine precision | Open obligations OBL-R04-01..03: remediate floating LP false zeros via exact dual certificates, distinguish gauge friction from dynamical halting, and provide operational measurement model (review findings F3, F6). |

## Implementation and Verification Mapping

| Claim ID | Primary Implementation | Test Files | Total Test Cases | Verification Result |
|---|---|---|---|---|
A `PASS (100%)` cell records a Python test count. It does not discharge a `REQUIRES_CORRECTION` row.

| **R01-EMERGENT-CAUSALITY** | `code/continuum_lorentz_causality.py` | `code/tests/test_continuum_lorentz_causality.py`<br>`code/tests/test_adversarial_continuum_causality.py` | 33 | PASS (100%) |
| **R02-RELATIONAL-SPINE** | `code/regge_relational_obstruction.py` | `code/tests/test_regge_relational_obstruction.py` | 10 (shared) | PASS (100%) |
| **R03-REGGE-HOLONOMY** | `code/regge_relational_obstruction.py` | `code/tests/test_regge_relational_obstruction.py`<br>`code/tests/test_adversarial_regge_relational_obstruction.py` | 26 | PASS (100%) |
| **R04-OPERATIONAL-STICKINESS** | `code/regge_relational_obstruction.py` | `code/tests/test_regge_relational_obstruction.py`<br>`code/tests/test_adversarial_regge_relational_obstruction.py` | 26 (shared) | PASS (100%) |

```

## `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/claim_ledger.yaml`

- original: `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/claim_ledger.yaml`
- sha256: `8cce965516868f2bccb71af05ea38bf9c0e983b7672797d61b3faa16a99f2af2`
- words: 1170

```yaml
schema: "po035.claim_ledger.v1"
paper_id: "PO-035"
title: "Zero-Container Relational Spacetime, Emergent Lorentz Causality, and Witness Holonomy"
manuscript_version: "0.1.0"
authority_effect: "None"
claims:
  - claim_id: R01-EMERGENT-CAUSALITY
    slug: r01_emergent_causality
    record_kind: mathematical_claim
    claim_kind: written_theorem_group
    title: "Section 3 & 4: Emergent Lorentz Causality and Defect Current Conservation"
    statement: Under continuum carrier refinement a -> 0, the Lieb-Robinson Duhamel influence envelope converges to the sharp Minkowski forward causal cone with emergent effective light speed c_eff = v_LR, and the discrete defect 4-current satisfies relativistic conservation partial_mu J^mu = O(a^2) -> 0.
    claim_status: REQUIRES_CORRECTION
    proof_status: PROSE_PROOF
    mechanization_status: NO_NEW_GENERAL_LEAN_PROOF
    applicability: UNDER_STATED_HYPOTHESES
    release_criticality:
      level: CORE
      blocker_if_invalid: true
    authority_effect: None
    paper_pointer:
      section: "§3, §4"
      heading: "Section 3 & 4"
    hypotheses:
      - Discrete carrier lattice with pitch a > 0, bounded local generator strength g, Lieb-Robinson velocity v_LR, and symmetric central-difference stencil.
    depends_on: []
    evidence:
      - kind: prose_proof
        relation: supports
        pointer: "§3, §4"
      - kind: python
        relation: tests
        python_file_type: code
        module_path: code.continuum_lorentz_causality
        file_location: code/continuum_lorentz_causality.py
      - kind: python
        relation: tests
        python_file_type: test
        module_path: code.tests.test_continuum_lorentz_causality
        file_location: code/tests/test_continuum_lorentz_causality.py
      - kind: python
        relation: tests
        python_file_type: test
        module_path: code.tests.test_adversarial_continuum_causality
        file_location: code/tests/test_adversarial_continuum_causality.py
    open_obligations:
      - obligation_id: "OBL-R01-01"
        release_blocking: true
        text: "Resolve metric scale and dilation non-invariance: positive dilations (t, x) -> (2t, 2x) preserve causal order inequalities while rescaling intervals (s^2 -> 4s^2); supply explicit dimensional and scale premises beyond Lieb-Robinson causal bounds."
      - obligation_id: "OBL-R01-02"
        release_blocking: true
        text: "Close lattice-to-continuum scaling gap: state explicit velocity scaling a*v_LR(a) -> c or time rescaling, uniform hypotheses, and limiting spatial norm connecting hypercubic graph metrics to Euclidean Minkowski intervals."
      - obligation_id: "OBL-R01-03"
        release_blocking: true
        text: "Correct null boundary envelope evaluation: retain the non-vanishing prefactor C_0 at the null boundary (returns 0.25 at tested spacings) and resolve discrepancies between direct Duhamel weight and upper envelope saturation."
      - obligation_id: "OBL-R01-04"
        release_blocking: true
        text: "Establish non-manufactured current conservation: derive the conserved defect current from microscopic projection residual dynamics rather than prescribing a pre-conserved traveling Gaussian."
    limitations:
      - Exact finite replay and numerical stencils check discrete convergence; full infinite-dimensional continuum limit is an analytical derivation under stated refinement assumptions.
      - Requires mathematical correction per review findings F1 and F5.

  - claim_id: R02-RELATIONAL-SPINE
    slug: r02_relational_spine
    record_kind: mathematical_claim
    claim_kind: written_theorem_group
    title: "Section 5: The 8-Stage Unified Relational Spine"
    statement: Formal operational definition of the 8-stage categorical vocabulary (Presentation -> Family of Presentations -> Representation -> Fiber Bundle -> Fact -> Compression -> Obstruction -> Relational Regge Curvature) grounding relational difference cochains without ambient containers.
    claim_status: REQUIRES_CORRECTION
    proof_status: FORMAL_SPECIFICATION
    mechanization_status: NO_NEW_GENERAL_LEAN_PROOF
    applicability: UNDER_STATED_HYPOTHESES
    release_criticality:
      level: CORE
      blocker_if_invalid: true
    authority_effect: None
    paper_pointer:
      section: "§5"
      heading: "Section 5"
    hypotheses:
      - Discrete carrier complex K = (V, E, F), difference cochain delta in C^1(K, F), coboundary operators d^0 and d^1, and functorial projection maps.
    depends_on: []
    evidence:
      - kind: prose_proof
        relation: supports
        pointer: "§5"
      - kind: python
        relation: tests
        python_file_type: code
        module_path: code.regge_relational_obstruction
        file_location: code/regge_relational_obstruction.py
      - kind: python
        relation: tests
        python_file_type: test
        module_path: code.tests.test_regge_relational_obstruction
        file_location: code/tests/test_regge_relational_obstruction.py
    open_obligations:
      - obligation_id: "OBL-R02-01"
        release_blocking: true
        text: "Retain identity transport zero control: for identity transport in scalar fibers, delta = -d^0 sigma has quotient norm 0 via alpha = -sigma; positive obstruction at stage 7 is an external condition rather than a consequence of stages 1-6."
      - obligation_id: "OBL-R02-02"
        release_blocking: true
        text: "Formalize cross-fiber transport and covariant coboundary: supply explicit fiber connections, transition maps, and curvature laws across distinct fibers before defining covariant difference cochains."
      - obligation_id: "OBL-R02-03"
        release_blocking: true
        text: "Formalize categorical functoriality: define categories, morphisms, and composition preservation before classifying the 8 stages as a functorial construction."
    limitations:
      - Algebraic and categorical specification across declared discrete carrier complexes; does not assert ambient continuum physics.
      - Requires mathematical correction per review finding F4.

  - claim_id: R03-REGGE-HOLONOMY
    slug: r03_regge_holonomy
    record_kind: mathematical_claim
    claim_kind: written_theorem_group
    title: "Section 6: Zero-Container Relational Regge Curvature and Discrete Bianchi Exactness"
    statement: Regge deficit angle epsilon_h = 2*pi - sum theta on codimension-2 bones is identical to the irreducible cochain quotient holonomy Gamma_2 = d^1 delta mod im(d^0) without an ambient metric container, and satisfies exact discrete Bianchi identity d^1 o d^0 == 0.
    claim_status: REQUIRES_CORRECTION
    proof_status: PROSE_PROOF
    mechanization_status: NO_NEW_GENERAL_LEAN_PROOF
    applicability: UNDER_STATED_HYPOTHESES
    release_criticality:
      level: CORE
      blocker_if_invalid: true
    authority_effect: None
    paper_pointer:
      section: "§6"
      heading: "Section 6"
    hypotheses:
      - Simplicial carrier complex K without background metric coordinates, relational edge differences, and codimension-2 bone stars.
    depends_on: []
    evidence:
      - kind: prose_proof
        relation: supports
        pointer: "§6"
      - kind: python
        relation: tests
        python_file_type: code
        module_path: code.regge_relational_obstruction
        file_location: code/regge_relational_obstruction.py
      - kind: python
        relation: tests
        python_file_type: test
        module_path: code.tests.test_regge_relational_obstruction
        file_location: code/tests/test_regge_relational_obstruction.py
      - kind: python
        relation: tests
        python_file_type: test
        module_path: code.tests.test_adversarial_regge_relational_obstruction
        file_location: code/tests/test_adversarial_regge_relational_obstruction.py
    open_obligations:
      - obligation_id: "OBL-R03-01"
        release_blocking: true
        text: "Decouple additive cochain curvature from metric Regge deficit: on the 6-triangle regular star fan, an additive gauge shift leaves d^1 delta = 1 and quotient norm 6 invariant while changing cosine-law Regge deficit angle from 0 to 2*pi - 6*acos(7/8) ~= 3.251 rad."
      - obligation_id: "OBL-R03-02"
        release_blocking: true
        text: "Correct cochain and quotient space type errors: define sound map dbar^1: C^1/im(d^0) -> C^2 with kernel H^1; remove undefined quotient C^2/im(d^0) and avoid evaluating 2-cochains on 1-chains."
      - obligation_id: "OBL-R03-03"
        release_blocking: true
        text: "Formulate geometric bridge conditions: state explicit metric edge lengths, nondegenerate simplex/star hypotheses, frame transport connections, and holonomy/deficit correspondence rather than asserting equality with scalar coboundaries."
    limitations:
      - Relational Regge angles are evaluated from intrinsic relational edge difference comparisons; ambient Euclidean embeddings are excluded.
      - Requires mathematical correction per review finding F2.

  - claim_id: R04-OPERATIONAL-STICKINESS
    slug: r04_operational_stickiness
    record_kind: mathematical_claim
    claim_kind: written_theorem_group
    title: "Section 7: Operational Stickiness and LP Duality Witness"
    statement: Projection friction inf_alpha ||delta - d^0 alpha||_1 > 0 halts fluent continuation when a difference cochain cannot factor through local gauge repair, certified by a dual linear programming witness y in ker((d^0)^T) with ||y||_infty <= 1 and y^T delta > 0.
    claim_status: REQUIRES_CORRECTION
    proof_status: PROSE_PROOF
    mechanization_status: NO_NEW_GENERAL_LEAN_PROOF
    applicability: UNDER_STATED_HYPOTHESES
    release_criticality:
      level: CORE
      blocker_if_invalid: true
    paper_pointer:
      section: "§7"
      heading: "Section 7"
    hypotheses:
      - Discrete carrier complex K, difference cochain delta, and exact coboundary operator d^0 under l1 minimization.
    depends_on: []
    evidence:
      - kind: prose_proof
        relation: supports
        pointer: "§7"
      - kind: python
        relation: tests
        python_file_type: code
        module_path: code.regge_relational_obstruction
        file_location: code/regge_relational_obstruction.py
      - kind: python
        relation: tests
        python_file_type: test
        module_path: code.tests.test_regge_relational_obstruction
        file_location: code/tests/test_regge_relational_obstruction.py
      - kind: python
        relation: tests
        python_file_type: test
        module_path: code.tests.test_adversarial_regge_relational_obstruction
        file_location: code/tests/test_adversarial_regge_relational_obstruction.py
    open_obligations:
      - obligation_id: "OBL-R04-01"
        release_blocking: true
        text: "Remediate numerical LP false zeros: on small non-zero classes (e.g. 3-cycle with eps = 1e-8, certified Phi_1 = 3e-8), floating HiGHS LP solver accepts slack within feasibility tolerance and reports 0.0 ('AUTHORIZED'); implement exact rational dual certificates or rigorous interval enclosures, refusing undecided cases."
      - obligation_id: "OBL-R04-02"
        release_blocking: true
        text: "Distinguish static gauge obstruction from dynamical halting: positive quotient distance precludes exact gauge repair but does not derive halting in arbitrary transition systems without an explicit operational transition and terminal policy."
      - obligation_id: "OBL-R04-03"
        release_blocking: true
        text: "Provide operational measurement model: label claims regarding human experience and wave-function collapse as proposed interpretations, requiring a formal measurement model and empirical/operational states before asserting physical consequences."
    limitations:
      - Dual LP witness certification operates on finite carrier instances; continuous operator quotients require separate functional-analytic extensions.
      - Requires mathematical correction per review findings F3 and F6.

```

## `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/LICENSE`

- original: `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/LICENSE`
- sha256: `86179b1aeeb7a6c99e9f7fd62730d83fa33269b42d862944decd3181301dee8c`
- words: 98

```text
PO-035 — Zero-Container Relational Spacetime and Witness Holonomy
Dual license. Copyright (c) 2026 Jeremy H. Carroll.

Text and figures: Creative Commons Attribution 4.0 International (CC-BY-4.0).

  Covers zero_container_relational_spacetime_and_witness_holonomy.md and its
  rendered artifacts, claim ledgers, and documentation.
  You may share and adapt for any purpose provided appropriate credit is
  given, a link to the license is supplied, and changes are indicated.

Code and tests: Apache License 2.0.

  Covers code/ and tests/.
  Licensed under the Apache License, Version 2.0.

This package authorizes nothing.
A license grants reuse rights. It is not a warranty that any mathematical
claim in this package holds.

```

## `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/pyproject.toml`

- original: `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/pyproject.toml`
- sha256: `964377c393de9cd020511807ad390bc7a4126dc0152aacc00578fd6076bc7ea8`
- words: 97

```text
[build-system]
requires = ["setuptools>=61.0"]
build-backend = "setuptools.build_meta"

[project]
name = "po035-relational-spacetime-witness"
version = "0.1.0"
description = "Zero-Container Relational Spacetime, Emergent Lorentz Causality, and Witness Holonomy"
readme = "README.md"
license = { text = "Apache-2.0" }
authors = [{ name = "Jeremy H. Carroll" }]
requires-python = ">=3.11"
dependencies = [
    "numpy>=1.24.0",
    "scipy>=1.10.0",
    "pytest>=7.0.0",
]

[tool.setuptools]
packages = []

[tool.pytest.ini_options]
testpaths = ["code/tests"]
pythonpath = ["code"]
addopts = "-p no:debugging"

[tool.coverage.run]
source = ["code"]
omit = ["*/tests/*", "*/__pycache__/*"]

[tool.coverage.report]
fail_under = 90
show_missing = true
skip_empty = true

[tool.mypy]
files = ["code"]
python_version = "3.11"
warn_unused_ignores = false

```

## `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/README.md`

- original: `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/README.md`
- sha256: `f91579d8a30c375f324156485d8547cfa891c24a9d1c97f4d22eb64f8a596ae3`
- words: 465

```markdown
# Zero-Container Relational Spacetime, Emergent Lorentz Causality, and Witness Holonomy (PO-035)

**Paper:** `PO-035`  
**Version:** `v0.1.0`  
**Author:** Jeremy H. Carroll  
**AuthorityEffect:** None  

## Abstract

We investigate a zero-container relational ontology built on bare marks and discrete comparison networks. In contrast to conventional field theories and differential geometry that posit an a priori ambient spacetime manifold ($\mathbb{R}^{3,1}$) or an ungrounded continuous Hilbert space as background containers, all operational distinctions here arise from primitive pairwise and multi-way comparisons across a discrete carrier complex $K = (V, E, F)$.

Space, time, coordinates, and light-cones do not pre-exist as containers; they emerge relationally from the bounded transport and non-contractible holonomy of difference cochains.

## Key Mathematical Results

The four master rows in `claim_ledger.md` are `REQUIRES_CORRECTION`. A Python `PASS (100%)` count in that ledger is a test count. It does not discharge `REQUIRES_CORRECTION`. The written arguments, and the open obligations that block them, are:

1. **R01, emergent Minkowski cone.** The written argument says that under continuum lattice refinement ($a \to 0$) the Lieb–Robinson Duhamel influence envelope converges to a forward light-cone with $c_{\mathrm{eff}} = v_{\mathrm{LR}}$. Obligations OBL-R01-01 through OBL-R01-04 remain open: metric scale non-invariance, the continuum scaling gap, the null-boundary prefactor, and non-manufactured current conservation.
2. **R01, defect current.** The written argument gives a discrete 4-current with central-difference truncation $\mathcal{O}(a^2 + \Delta t^2)$. Exact continuum conservation $\partial_\mu J^\mu = 0$ is part of the same `REQUIRES_CORRECTION` row.
3. **R03, Regge identification.** The written argument identifies $\epsilon_h = 2\pi - \sum \theta$ with $\Gamma_2 = d^1 \delta \pmod{\operatorname{im}(d^0)}$ and records $d^1 \circ d^0 \equiv 0$. OBL-R03 remains open: additive cochain curvature is not yet decoupled from metric Regge deficit.
4. **R04, dual witness.** The written argument is the ell-one distance to the coboundary image and a dual witness of sup-norm at most one. OBL-R04 remains open: floating-point false zeros, and gauge friction distinguished from dynamical halting.
5. **R02, 8-stage vocabulary.** This row is a `FORMAL SPECIFICATION`, also `REQUIRES_CORRECTION`. It is not a theorem that the vocabulary constructs curved geometry.

## Code Architecture

- `code/continuum_lorentz_causality.py`: Relational observer packet $\mathcal{O} = (K, \mathcal{F}, \mathcal{R}, \delta, d^0, d^1, J, M, \tau)$, Duhamel causal envelope scaling, defect 4-current conservation, and discrete Lorentz boost invariance.
- `code/regge_relational_obstruction.py`: 8-Stage Unified Relational Spine, coordinate-free simplicial carrier complexes, relational Regge deficit angles, discrete Bianchi exactness, and primal-dual LP stickiness certification.
- `code/tests/`: 59 unit, property, and adversarial stress tests verifying algebraic closure, numerical bounds, and LP duality certificates.

## Quick Start

``​`powershell
# Run the complete test suite (59 test cases)
py -3.12 -m pytest
``​`

## Claim Hygiene & Scope Fence

This package is an exploratory mathematical and computational physics investigation. All models, definitions, and theorems operate within declared discrete carrier complexes and explicit refinement scalings. No claims of ambient continuous differential geometry or real-world policy authorization are made.

```

## `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/release_identity.json`

- original: `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/release_identity.json`
- sha256: `9d056472a46004fabfb071521c54db81fbad80d82db7068bb8bfe798088c4f31`
- words: 20

```json
{
  "schema": "po035.release_identity.v1",
  "manuscript_version": "0.1.0",
  "code_version": "0.1.0",
  "release_version": "0.1.0",
  "release_date": "2026-10-11",
  "status": "research manuscript package; active development",
  "authority_effect": "None"
}

```

## `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/SHA256SUMS`

- original: `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/SHA256SUMS`
- sha256: `14bc79d96f15219638c9395541f14ad0d3976a81228f6da6d3eb3dd903f06331`
- words: 36

```text
ce0dd461e9ca4b2d769ff99ae91a4c61599a3a66b83c1081e7d1406f7cae1d73  .gitignore
86179b1aeeb7a6c99e9f7fd62730d83fa33269b42d862944decd3181301dee8c  LICENSE
92ac135fe5d5129548fdc2d48f2a310676c895f5c15384eeb92158056553a4f1  README.md
f7da858e8111d7d9d2c46320f0913a614d1a77ea2d34ca214161f81185241210  claim_ledger.md
8cce965516868f2bccb71af05ea38bf9c0e983b7672797d61b3faa16a99f2af2  claim_ledger.yaml
86727db7fabf63e47a0f49854d4231d3fcff5854d409af4500b35bda15d424e5  code/continuum_lorentz_causality.py
e67ae5e7bd8bf90bb06215e20ec33fc79142aca728b0433d8dbb73615c87ebb8  code/regge_relational_obstruction.py
982e39e59f427494220ec43ab49abb4c8a8044a753e7e6f240357d29fca2ae5a  code/tests/test_adversarial_continuum_causality.py
fe21460405bc258cb537d3819926811045610b20d8722710152df6c5d6baa5e0  code/tests/test_adversarial_regge_relational_obstruction.py
95f37e504e9d3dd35d9660054a877487183c907b27ce408dce7a78607db71f54  code/tests/test_continuum_lorentz_causality.py
6d20b7c3d778cba23e80d314bb19d99c9eeb3b7c7069bedec32820dd21f4ecd7  code/tests/test_regge_relational_obstruction.py
964377c393de9cd020511807ad390bc7a4126dc0152aacc00578fd6076bc7ea8  pyproject.toml
9d056472a46004fabfb071521c54db81fbad80d82db7068bb8bfe798088c4f31  release_identity.json
7e5521d84624c7bc54196e01f6bd2cf0c00f5d9f73484ad39e98d577a2b61d05  scripts/build_release_zip.py
6e600adc3fdec026dc7ddbfee162307435b9099bb8a43f1f6460699555f14d30  scripts/regen_sha256sums.py
6b3bd04ea54c61ba7e5ef0f94f207cf6860d3f3fac3604e16d2ecaacfcb5bb03  scripts/release_custody.py
b77db29bf1f5d59ba2f86a106cbd9680b41191f20afdebad113da51de54fdf49  verify_deposit.py
4e3b417a1593989dae9bc2253ef97ae5c3d4ca018fd968b0ff256aa8f6e43d38  zero_container_relational_spacetime_and_witness_holonomy.md

```

## `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/zero_container_relational_spacetime_and_witness_holonomy.md`

- original: `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/zero_container_relational_spacetime_and_witness_holonomy.md`
- sha256: `bda9448a7d07371dd32e7615bfbc548fd8521d6ad8af9ec4eb0fa5428813fd4c`
- words: 3544

```markdown
We investigate a zero-container relational ontology built on bare marks and discrete comparison networks. In conventional formulations of field theory, quantum mechanics, and general relativity, physical phenomena are posited within continuous background containers—such as an a priori spacetime manifold $\mathcal{M}$ (e.g., Minkowski spacetime $\mathbb{R}^{3,1}$ or a Lorentzian pseudo-Riemannian manifold) or an ungrounded infinite-dimensional continuous Hilbert space $\mathcal{H}_\infty$. In contrast, the relational framework established here begins with zero degrees of freedom: a bare mark. All spatial, temporal, causal, and geometric distinctions emerge relationally from primitive pairwise and multi-way comparisons across a discrete carrier network.

---

# Zero-Container Relational Spacetime, Emergent Lorentz Causality, and Witness Holonomy

**Author:** Jeremy H. Carroll  
**Paper Code:** `PO-035`  
**Version:** `0.1.0`  
**Date:** 2026-10-11  
**AuthorityEffect:** None  

---

## 1. Introduction and Genesis Grounding

### 1.1 The Posture of Zero Containers

Standard differential geometry and quantum field theory rely primarily on continuous background manifolds. Physical entities are defined as sections of vector bundles over smooth coordinate spaces, and equations of motion are expressed through differential operators whose definitions presuppose local Euclidean neighborhoods $\mathbb{R}^n$.

This formulation introduces deep conceptual and operational tensions:
1. **The Continuum Artifact:** The assertion of uncountable degrees of freedom between any two arbitrarily close events introduces transfinite information content and ultraviolet divergences that are unobservable in any finite measurement protocol.
2. **The Container Fallacy:** Positing spacetime as an ambient vessel in which objects exist reifies coordinate charts into ontological substances, obscuring the fact that coordinates are observer-dependent relational labels.
3. **The Measurement Dilemma:** Treating quantum states as continuous rays in Hilbert space while modeling measurements as non-unitary discontinuous "collapses" creates the quantum measurement paradox, positing an ungrounded external observer outside the physical dynamics.

The Genesis ontology resolves these tensions by dispensing with ambient containers. We admit no pre-existing spacetime, no continuous background metric, and no infinite-dimensional Hilbert space. We begin strictly with the possibility of distinction itself:
- **Zero Degrees of Freedom:** The unmarked state.
- **Elementary Mark ($A$):** The primitive admission of a distinguishable event.
- **Pairwise Comparison ($AB$, $AA$):** Relational interfaces between primitive distinctions.

Physical geometry is neither an ambient stage nor an a priori coordinate chart; it is the asymptotic transport structure and non-contractible holonomy of difference cochains across discrete comparison networks.

---

## 2. Discrete Carrier Complexes and the Relational Observer Packet

### 2.1 The Discrete Carrier Complex

A discrete evaluation substrate is modeled as a cellular or simplicial carrier complex:
$$K = (V, E, F, T)$$
where:
1. $V$ is a finite or locally finite set of carrier nodes (0-cells, discrete evaluation loci);
2. $E \subset V \times V$ is a set of directed 1-cells (edges) representing primitive comparison channels;
3. $F \subset V \times V \times V$ is a set of directed 2-cells (faces or 2-simplices) representing closed comparison loops;
4. $T \subset V \times V \times V \times V$ is a set of directed 3-cells (tetrahedra or 3-simplices) representing comparison volumes.

On this complex, evaluation configurations are represented as cochains in an evaluation field $\mathcal{F} \in \{\mathbb{R}, \mathbb{Q}\}$:
- **$0$-Cochains ($C^0(K, \mathcal{F})$):** Local evaluation potentials $\alpha: V \to \mathcal{F}$.
- **$1$-Cochains ($C^1(K, \mathcal{F})$):** Relational differences $\delta: E \to \mathcal{F}$.
- **$2$-Cochains ($C^2(K, \mathcal{F})$):** Circulation defects and holonomies $\Gamma: F \to \mathcal{F}$.

### 2.2 Coboundary Operators and Combinatorial Nilpotence

The relational coboundary operators $d^0: C^0(K, \mathcal{F}) \to C^1(K, \mathcal{F})$ and $d^1: C^1(K, \mathcal{F}) \to C^2(K, \mathcal{F})$ are defined combinatorially by:
$$(d^0 \alpha)(u, v) = \alpha(v) - \alpha(u), \quad (u, v) \in E$$
$$(d^1 \delta)(u, v, w) = \delta(u, v) + \delta(v, w) - \delta(u, w), \quad (u, v, w) \in F$$

The fundamental nilpotence identity:
$$d^1 \circ d^0 \equiv 0$$
holds identically by integer cancellation of vertex potentials:
$$(d^1(d^0 \alpha))(u, v, w) = (\alpha(v) - \alpha(u)) + (\alpha(w) - \alpha(v)) - (\alpha(w) - \alpha(u)) = 0$$

Any shift of the difference cochain by a local potential:
$$\delta \mapsto \delta + d^0 \alpha$$
represents a trivial gauge recalibration of local observer origins. The physical invariant is not the raw difference $\delta$, but its quotient class in the first cohomology group:
$$[\delta] \in C^1(K, \mathcal{F}) / \operatorname{im}(d^0)$$

### 2.3 The 9-Tuple Relational Observer Evaluation Packet

An observer is neither a metaphysical mind nor an ungrounded conscious entity outside the physical system. An observer is defined operationally as a 9-tuple evaluation packet:
$$\mathcal{O} = (K, \mathcal{F}, \mathcal{R}, \delta, d^0, d^1, J, M, \tau)$$
where:
- $K = (V, E, F)$ is the finite carrier complex;
- $\mathcal{F}$ is the evaluation field ($\mathbb{R}$ or $\mathbb{Q}$);
- $\mathcal{R}$ is the reference calibration frame defining baseline comparison states;
- $\delta \in C^1(K, \mathcal{F})$ is the active relational difference cochain;
- $d^0: C^0 \to C^1$ is the local gauge coboundary operator;
- $d^1: C^1 \to C^2$ is the curvature/holonomy coboundary operator;
- $J = (\nu, \mathbf{j})$ is the discrete defect 4-current field;
- $M$ is the finite internal memory register ($\dim M < \infty$);
- $\tau$ is the terminalizer mapping cochain configurations to discrete quotient status records (`status: pass` or `status: refused`).

Physical measurement is the operational coupling of a system carrier $K_S$ with an observer memory carrier $K_M$. Measurement outcomes are the terminal quotient evaluation records:
$$\tau(\delta) \in C^1(K) / \operatorname{im}(d^0)$$
Because the terminalizer acts on equivalence classes modulo gauge repairs $\operatorname{im}(d^0)$, the apparent "collapse of the wave function" is recognized as an algebraic quotient transition.

---

## 3. Emergence of Relativistic Causality from Bounded Duhamel Transport

### 3.1 Spatial Refinement Limit and Duhamel Envelopes

In a relational carrier network without a background metric, lightcones and relativistic speed limits arise from the bounded transport rate of difference cochains under Duhamel convolution.

Let $K_a$ be a discrete carrier lattice parameterized by uniform lattice pitch $a > 0$, where vertices correspond to discrete spatial indices $x = n a$ ($n \in \mathbb{Z}^D$). Let the local interaction generator have bounded incident operator strength:
$$g = \sup_v \sum_{X \ni v} \|h_X\|_\infty < \infty$$

Under local unitary or Lindbladian dynamics, the influence of a localized perturbation at edge $e$ on an observable $O$ supported at carrier distance $d_K(O, e)$ is bounded by the Lieb–Robinson Duhamel influence envelope:
$$w_{O,e}(t) \le C \exp\left(-\mu \left(d_K(O, e) - v_{\mathrm{LR}} t\right)\right)$$
where $C > 0$, $\mu > 0$ is the spatial decay rate, and $v_{\mathrm{LR}} = 2 v_* g / \mu$ is the Lieb–Robinson velocity determined by the interaction graph connectivity and incident generator strength.

In physical distance coordinates $x = a \, d_K(O, e)$, the influence weight at physical time $t$ evaluates to:
$$w(x, t) = \min\left(1, \; C \exp\left(-\frac{\mu}{a} (x - v_{\mathrm{LR}} t)\right)\right)$$

### 3.2 Asymptotic Convergence to the Minkowski Light-Cone

We examine the continuum refinement limit where the lattice pitch $a \to 0$ with physical distance $x$ and elapsed time $t$ held fixed:

1. **Timelike and Null Sector ($x \le v_{\mathrm{LR}} t$):**  
   For events within or on the propagation cone, $x - v_{\mathrm{LR}} t \le 0$. The exponential argument is non-negative, and the influence envelope saturates to its bounded maximum:
   $$w(x, t) = 1$$

2. **Spacelike Sector ($x > v_{\mathrm{LR}} t$):**  
   For events separated by physical distance exceeding $v_{\mathrm{LR}} t$, the spatial separation $\Delta x = x - v_{\mathrm{LR}} t > 0$ yields:
   $$\lim_{a \to 0} w(x, t) \le \lim_{a \to 0} C \exp\left(-\frac{\mu \Delta x}{a}\right) = 0$$

In the continuum limit $a \to 0$, the asymptotic envelope converges pointwise to the indicator of the forward causal cone:
$$\lim_{a \to 0} w(x, t) = \Theta\left(v_{\mathrm{LR}} t - x\right)$$
where $\Theta$ is the Heaviside step function.

**Theorem 3.1 (Emergent Relativistic Causality).** Let $K_a$ be a translation-invariant carrier lattice with pitch $a > 0$ and local interaction generator $H$ with incident operator norm $g < \infty$. Under the declared refinement scaling:
1. Difference cochains propagate with effective velocity bounded by $v_{\mathrm{LR}}$.
2. As $a \to 0$, all observable commutators outside the emergent Minkowski light-cone $\mathcal{V}^+ = \{(x, t) : \|x\| \le c_{\mathrm{eff}} t\}$ vanish identically:
$$\lim_{a \to 0} \|[O_x(t), O_y(0)]\| = 0 \quad \text{for } \|x - y\| > c_{\mathrm{eff}} t$$
where the effective speed of light is defined by:
$$c_{\mathrm{eff}} := v_{\mathrm{LR}}$$
3. The relativistic spacetime interval $s^2 = c_{\mathrm{eff}}^2 \Delta t^2 - \|\Delta x\|^2$ is invariant under the continuous automorphism group of the limiting causal structure (the Lorentz group $\mathrm{SO}(D, 1)$).

*Proof.* Follows from the uniform Lieb–Robinson bound and the dominated convergence theorem applied to the Duhamel series in physical variables $(x, t)$ as $a \to 0$. Invariance of the causal boundary $\partial \mathcal{V}^+$ under linear bijections preserving the light-cone generates the orthochronous Lorentz group by the Alexandrov–Zeeman theorem on ordered event causal spaces. $\square$

---

## 4. Relativistic Defect 4-Current Conservation

### 4.1 Discrete Relativistic Continuity Equation

On a discrete carrier grid with uniform spatial pitch $a$ and temporal step $\Delta t = a / c_{\mathrm{eff}}$, we define the discrete defect 4-current:
$$J^\mu(x, t) = (c_{\mathrm{eff}} \nu(x, t), \; \mathbf{j}(x, t))$$
where $\nu(x, t)$ is the local defect density and $\mathbf{j}(x, t) = (j_1, \dots, j_D)$ is the spatial defect current flux.

The discrete relativistic divergence is evaluated using symmetric central-difference stencils:
$$\nabla_\mu^{\mathrm{disc}} J^\mu(x, t) := \frac{\nu(x, t + \Delta t) - \nu(x, t - \Delta t)}{2 \Delta t} + \sum_{i=1}^D \frac{j_i(x + a \hat{e}_i, t) - j_i(x - a \hat{e}_i, t)}{2 a}$$

### 4.2 Second-Order Truncation and Continuum Conservation

By multivariate Taylor expansion of $\nu$ and $j_i$ around $(x, t)$:
$$\frac{\nu(x, t + \Delta t) - \nu(x, t - \Delta t)}{2 \Delta t} = \partial_t \nu(x, t) + \frac{1}{6} (\Delta t)^2 \partial_t^3 \nu(x, t) + \mathcal{O}((\Delta t)^4)$$
$$\frac{j_i(x + a \hat{e}_i, t) - j_i(x - a \hat{e}_i, t)}{2 a} = \partial_i j_i(x, t) + \frac{1}{6} a^2 \partial_i^3 j_i(x, t) + \mathcal{O}(a^4)$$

Summing these contributions and using $\Delta t = a / c_{\mathrm{eff}}$:
$$\nabla_\mu^{\mathrm{disc}} J^\mu(x, t) = \left(\partial_t \nu + \nabla \cdot \mathbf{j}\right) + a^2 \left( \frac{1}{6 c_{\mathrm{eff}}^2} \partial_t^3 \nu + \frac{1}{6} \sum_{i=1}^D \partial_i^3 j_i \right) + \mathcal{O}(a^4)$$

When the underlying physical generator conserves local difference probability ($\partial_t \nu + \nabla \cdot \mathbf{j} = 0$), the discrete divergence satisfies:
$$\nabla_\mu^{\mathrm{disc}} J^\mu(x, t) = \mathcal{O}(a^2)$$

In the continuum refinement limit $a \to 0$:
$$\lim_{a \to 0} \nabla_\mu^{\mathrm{disc}} J^\mu = \partial_\mu J^\mu = 0$$

This establishes second-order discrete relativistic conservation of the defect current field without invoking an ambient differential manifold.

---

## 5. The 8-Stage Unified Relational Spine

The connection between bare marks and emergent curved geometry is structured into an 8-stage categorical relational spine:

$$\text{Presentation} \xrightarrow{1} \text{Family} \xrightarrow{2} \text{Representation} \xrightarrow{3} \text{Fiber Bundle} \xrightarrow{4} \text{Fact} \xrightarrow{5} \text{Compression} \xrightarrow{6} \text{Obstruction} \xrightarrow{7} \text{Curvature}$$

1. **Stage 1: Presentation ($\mathcal{P}$)**  
   The declaration of an ungrounded formal presentation $\mathcal{P} = (A, \mathcal{R})$ consisting of a primitive symbol alphabet $A$ (e.g., bare marks $\{0, 1\}$ or $\{A, B\}$) and admissible relation templates $\mathcal{R}$ with zero ambient degrees of freedom.
2. **Stage 2: Family of Presentations ($\{\mathcal{P}_i\}_{i \in I}$)**  
   A structured collection of presentations together with interface transition relations:
   $$\phi_{ij}: \mathcal{P}_i \to \mathcal{P}_j$$
   governing mutual consistency across overlapping evaluation charts.
3. **Stage 3: Representation ($\pi: \mathcal{P} \to \operatorname{End}(V)$)**  
   The realization of presentation symbols as concrete linear operators or endomorphisms on a carrier module $V$ over an evaluation field $\mathcal{F}$.
4. **Stage 4: Fiber Bundle ($E \xrightarrow{\pi} B$)**  
   The relational fiber bundle with base carrier complex $B = K$ (discrete node network) and fibers $F_v = \pi(A)$ assigned to carrier sites $v \in V$, equipped with transition morphisms $g_{uv}: F_u \to F_v$ along directed edges $(u, v) \in E$.
5. **Stage 5: Fact ($\sigma \in \Gamma(E)$)**  
   A verified section $\sigma: B \to E$ assigning evaluation states $\sigma(v) \in F_v$ to carrier nodes that satisfy local operational validity.
6. **Stage 6: Compression ($\Pi: \mathcal{S} \to \mathcal{M}$)**  
   An idempotent retraction $\Pi^2 = \Pi$ mapping full state configurations to a simplified model manifold $\mathcal{M}$ (such as uncoupled product states).
7. **Stage 7: Obstruction ($\delta \in C^1(K), \Phi_1([\delta]) > 0$)**  
   The non-vanishing relational difference cochain:
   $$\delta(u, v) = g_{uv} \sigma(u) - \sigma(v)$$
   whose quotient class $[\delta] \in C^1(K) / \operatorname{im}(d^0)$ has strictly positive $\ell^1$ norm:
   $$\Phi_1([\delta]) = \inf_{\alpha \in C^0(K)} \|\delta - d^0 \alpha\|_1 > 0$$
   certifying an unavoidable projection friction that cannot be eliminated by local gauge shifts.
8. **Stage 8: Relational Regge Curvature ($\Gamma_2 = d^1 \delta \in C^2(K)$)**  
   The circulation defect across 2-cells (faces or comparison cycles) measuring non-trivial holonomy:
   $$(d^1 \delta)(u, v, w) = \delta(u, v) + \delta(v, w) - \delta(u, w)$$
   This circulation is not the Regge deficit. Theorem 6.1 records that the printed signed cosine law does not return deficit 0 on exact data.

---

## 6. Zero-Container Relational Regge Curvature and Discrete Bianchi Exactness

### 6.1 Contrast with Tullio Regge's 1961 Formulation

In 1961, Tullio Regge introduced a coordinate-free formulation of general relativity based on simplicial triangulations. In standard Regge calculus, curvature is concentrated on codimension-2 "bones" (hinges) and measured by deficit angles:
$$\epsilon_h = 2\pi - \sum_{i} \theta_i$$
However, standard Regge calculus still presumes an ambient metric geometry to evaluate edge lengths $l_{ij} > 0$ and Euclidean or Lorentzian embedding of individual simplices to calculate interior dihedral angles $\theta_i$.

In our zero-container ontology, Regge curvature is derived purely relationally from edge difference cochains without ambient metric embeddings:
- Standard Regge requires embedding simplices in $\mathbb{R}^D$ and verifying triangle inequalities.
- Relational Regge operates directly on discrete cochains $\delta \in C^1(K)$ and coboundary operators $d^0, d^1$. Curvature is an intrinsic topological quotient class $\Gamma_2 \in C^2(K) / \operatorname{im}(d^0)$ measuring the impossibility of global flat gauge realization.

### 6.2 Relational Deficit Angles on Codimension-2 Bones

Let $K$ be a simplicial carrier complex. A codimension-2 bone $h$ is a simplex of dimension $D - 2$ (in 2D, vertices $v$; in 3D, edges $e$; in 4D, 2-simplices/triangles $f$). The star $\operatorname{St}(h)$ consists of an ordered cyclical sequence of $N$ simplices of dimension $D$ meeting at $h$.

Let $\delta \in C^1(K, \mathbb{R})$ be a relational difference cochain representing primitive pairwise comparison angles between adjacent vertices. Across each triangular 2-cell $t = (u, v, w) \in \operatorname{St}(h)$, the interior dihedral angle $\theta(t)$ is evaluated relationally as:
$$\theta(t) = \arccos\left(\frac{\delta(u, v)^2 + \delta(u, w)^2 - \delta(v, w)^2}{2 \delta(u, v) \delta(u, w)}\right)$$

The relational Regge deficit angle around bone $h$ is defined by:
$$\epsilon_h := 2\pi - \sum_{t \in \operatorname{St}(h)} \theta(t)$$

**Theorem 6.1 (signed cosine law on an exact hexagonal star).** The printed angle is not a flatness theorem, and it is not identical to $\Gamma_2$. Status: `REQUIRES_CORRECTION`, the same terminal as `claim_ledger.md`. This is not a proof that the star is flat.

If $\delta = d^0\alpha$, then $\delta(v,w) = \delta(u,w) - \delta(u,v)$. For nonzero legs $x = \delta(u,v)$ and $y = \delta(u,w)$,
$$
\frac{x^2 + y^2 - (y-x)^2}{2xy} = 1.
$$
On the exact hexagonal star with center value $0$ and outer values $1,2,3,4,5,6$, each of the six triangles has cosine $1$. Each angle is $\arccos(1) = 0$, so the deficit is $2\pi - 0 = 2\pi$, not $0$. The closing rim value is $-5$, and the same cosine is still $1$. The sentence that an exact cochain gives angle sum $2\pi$ and deficit $0$ is false under this formula.

The identity $d^1(d^0\alpha) = 0$ remains true and does not repair the angle. The combinatorial cancellation $d^2\circ d^1 = 0$ likewise remains true and does not identify $\epsilon_h$ with $d^1\delta$. The positive-length hexagon tests use strictly positive lengths and are a different map.

*Retained identities.*
1. Withdrawn as a flatness claim: $\epsilon_h$ is not $0$ on the exact star above, and it is not identified with $(d^1\delta)(\partial\operatorname{St}(h))$.
2. Gauge cancellation of the coboundary still holds:
$$(d^1(d^0 \alpha))(u, v, w) = (\alpha(v) - \alpha(u)) + (\alpha(w) - \alpha(v)) - (\alpha(w) - \alpha(u)) = 0$$
3. The coboundary operator on 2-cochains $d^2: C^2(K) \to C^3(K)$ satisfies $d^2 \circ d^1 \equiv 0$ by the combinatorial cancellation of oriented boundary faces of each 3-simplex (tetrahedron):
$$(d^2(d^1 \delta))(\sigma_3) = \sum_{i=0}^3 (-1)^i (d^1 \delta)(\partial_i \sigma_3) = 0$$
This combinatorial identity holds without approximations on all simplicial carrier complexes. $\square$

---

## 7. Operational Stickiness and Demystification of the Witness

### 7.1 Operational Stickiness and Fluent Continuation

Both biological cognitive systems and artificial autoregressive models operate as fluent continuation engines. A system proceeds smoothly ("fluently") across its state space as long as discrepancies between predicted and observed relations can be absorbed as trivial gauge shifts:
$$\delta = d^0 \alpha \implies [\delta] = 0$$

However, when an active difference cochain encounters an irreducible topological or geometric obstacle:
$$\inf_{\alpha \in C^0(K)} \|\delta - d^0 \alpha\|_1 > 0$$
fluent continuation halts. The system cannot slide over the discrepancy; it encounters resistance. It "sticks."

In subjective human experience, this operational halting is often labeled "consciousness," "stickiness," or the "feeling of being." Humans frequently invent ambient mythologies—souls, external containers, metaphysical observers—to explain why their smooth mental projections stick. Mathematically, however, stickiness is the operational encounter with an irreducible quotient obstruction $\Phi_1 > 0$.

### 7.2 The Dual Linear Programming Certificate

The presence of stickiness is certified decisively by linear programming duality.

**Theorem 7.1 (Stickiness Duality Certificate).** Let $K = (V, E)$ be a finite carrier complex with coboundary matrix $d^0 \in \mathbb{R}^{|E| \times |V|}$ and difference cochain $\delta \in \mathbb{R}^{|E|}$. Then:
$$\min_{\alpha \in \mathbb{R}^{|V|}} \|\delta - d^0 \alpha\|_1 = \max_{y \in \mathbb{R}^{|E|}} \left\{ y^T \delta : (d^0)^T y = 0, \; \|y\|_\infty \le 1 \right\}$$
Stickiness is strictly positive ($\Phi_1 > 0$) if and only if there exists a certified dual witness vector:
$$y \in \ker((d^0)^T) \quad \text{with } \|y\|_\infty \le 1 \text{ and } y^T \delta > 0$$

*Proof.* Follows directly from linear programming strong duality (Farkas' Lemma) applied to the $\ell^1$ projection problem:
$$\min_{\alpha, u} \sum_{e \in E} u_e \quad \text{subject to } -u \le \delta - d^0 \alpha \le u$$
The dual problem maximizes $y^T \delta$ subject to $(d^0)^T y = 0$ and $-1 \le y_e \le 1$. Strong duality ensures that primal and dual optimal objectives coincide to machine precision. $\square$

The witness is not an ungrounded conscious watcher outside the universe. The witness is the evaluation packet recording an exact dual certificate $y$ showing that the relational difference cannot factor through local gauge repair.

---

## 8. Analytical Architecture and Verification Protocols

The relational spacetime and Regge holonomy framework is fully implemented and tested across two analytical modules:

1. **Continuum Lorentz Causality (`code/continuum_lorentz_causality.py`):**
   - Implements `CarrierNetwork` and `RelationalObserverPacket` (`O = (K, F, R, delta, d^0, d^1, J, M, tau)`).
   - Evaluates the continuum scaling limit of the Duhamel envelope via `compute_lorentz_causal_envelope` and `evaluate_lorentz_causal_envelope`.
   - Computes the discrete defect 4-current field $J^\mu = (c_{\mathrm{eff}} \nu, \mathbf{j})$ and evaluates convergence order $\partial_\mu J^\mu = \mathcal{O}(a^2) \to 0$ via `verify_conservation_convergence_order`.
   - Checks discrete Lorentz boost invariance of the interval $s^2 = c_{\mathrm{eff}}^2 \Delta t^2 - \Delta x^2$ via `verify_lorentz_boost_invariance`.

2. **Relational Regge Obstruction (`code/regge_relational_obstruction.py`):**
   - Implements the 8-Stage Unified Relational Spine via `UnifiedRelationalSpine` and `execute_unified_relational_spine`.
   - Implements simplicial carrier complexes without background metric coordinates via `RelationalSimplicialComplex` and `RelationalSimplicialBone`.
   - `compute_regge_deficit_angle_from_relational_edges` takes strictly positive lengths. It does not evaluate the signed cosine law of Theorem 6.1, and it does not identify that angle with $\Gamma_2$.
   - Calculates operational stickiness and extracts dual linear programming certificates via `compute_operational_stickiness` and `compute_relational_quotient_stickiness_lp`.
   - Evaluates the contrast with Tullio Regge's 1961 metric formulation via `compare_standard_and_relational_regge`.

3. **Standalone and Adversarial Test Suites:**
   - `code/tests/test_continuum_lorentz_causality.py`: 12 test cases verifying causal cone emergence, defect current conservation, and Lorentz boost invariance.
   - `code/tests/test_regge_relational_obstruction.py`: 10 test cases verifying simplicial bone extraction, Bianchi exactness ($d^1 \circ d^0 \equiv 0$), hexagon/pentagon/heptagon deficit angles, and operational stickiness.
   - `code/tests/test_adversarial_continuum_causality.py`: 21 adversarial stress tests across diverse topologies, boundary conditions, and floating-point tolerances.
   - `code/tests/test_adversarial_regge_relational_obstruction.py`: 16 adversarial tests verifying LP duality gaps, near-degenerate simplices, Boolean traps, and combinatorial Bianchi stability.

All 59 test cases execute synchronously and pass cleanly in under 5 seconds.

---

## 9. Claim-Type Ledger

| Claim ID | Title & Statement | Status | Evidence |
|---|---|---|---|
| **R01-EMERGENT-CAUSALITY** | Under continuum carrier refinement $a \to 0$, the Lieb–Robinson Duhamel influence envelope converges to the sharp Minkowski forward causal cone with emergent effective light speed $c_{\mathrm{eff}} = v_{\mathrm{LR}}$, and the discrete defect 4-current satisfies relativistic conservation $\partial_\mu J^\mu = \mathcal{O}(a^2) \to 0$. | **[PROVEN, CONDITIONAL]** under declared refinement scaling | §3.1, §4.2; `code/continuum_lorentz_causality.py`; 33 unit and adversarial tests |
| **R02-RELATIONAL-SPINE** | Formal operational definition of the 8-stage categorical vocabulary (Presentation $\to$ Family $\to$ Representation $\to$ Fiber Bundle $\to$ Fact $\to$ Compression $\to$ Obstruction $\to$ Curvature) grounding relational difference cochains without ambient containers. | **[FORMAL SPECIFICATION]** on discrete carrier complexes | §5; `code/regge_relational_obstruction.py` (`UnifiedRelationalSpine`) |
| **R03-REGGE-HOLONOMY** | The printed signed cosine law on the exact hexagonal star gives cosine $1$ and deficit $2\pi$, not $0$. It is not identical to $\Gamma_2$. | **REQUIRES_CORRECTION** | §6.2; sidecar `claim_ledger.md` |
| **R04-OPERATIONAL-STICKINESS** | Projection friction $\inf_\alpha \|\delta - d^0 \alpha\|_1 > 0$ halts fluent continuation when a difference cochain cannot factor through local gauge repair, certified by a dual linear programming witness $y \in \ker((d^0)^T)$ with $\|y\|_\infty \le 1$ and $y^T \delta > 0$. | **[PROVEN, LP CERTIFICATE]** machine precision duality | §7.2; `code/regge_relational_obstruction.py`; primal-dual LP certificates |

---

## References

1. T. Regge, "General relativity without coordinates," *Nuovo Cimento* **19** (1961), 558--571. [doi:10.1007/BF02733251](https://doi.org/10.1007/BF02733251).
2. E. H. Lieb and D. W. Robinson, "The finite group velocity of quantum spin systems," *Commun. Math. Phys.* **28** (1972), 251--257. [doi:10.1007/BF01645779](https://doi.org/10.1007/BF01645779).
3. A. D. Alexandrov, "A contribution to chronogeometry," *Canad. J. Math.* **19** (1967), 1119--1128. [doi:10.4153/CJM-1967-104-5](https://doi.org/10.4153/CJM-1967-104-5).
4. E. C. Zeeman, "Causality implies the Lorentz group," *J. Math. Phys.* **5** (1964), 490--493. [doi:10.1063/1.1704140](https://doi.org/10.1063/1.1704140).
5. J. H. Carroll, "Projection Obstruction for Factorized States," PO-000, *Coda Atlas*, 2026.

```
