# prose bundle for loose/atlas/archive/080_simplex_normal_forms_source

Part 1. Unique sources: 28.

## `atlas/archive/080_simplex_normal_forms_source/.github/workflows/ci.yml`

- original: `atlas/archive/080_simplex_normal_forms_source/.github/workflows/ci.yml`
- sha256: `c56acde40efd8dab627b8b79c16a2ad996cf280cc4f1ad5f4c7777eabac044d0`
- words: 246

```yaml
name: tests-and-distribution

on:
  push:
    branches: [main, "overnight/**"]
  pull_request:

permissions:
  contents: read

jobs:
  tests:
    runs-on: ${{ matrix.os }}
    timeout-minutes: 15
    strategy:
      fail-fast: false
      matrix:
        os: [ubuntu-latest, windows-latest]
        python: ['3.10', '3.14']
    steps:
      - uses: actions/checkout@3d3c42e5aac5ba805825da76410c181273ba90b1 # v7
      - uses: actions/setup-python@6d4fd22b20465ccc0f7354476588e8df7c9ca0e0 # v7
        with:
          python-version: ${{ matrix.python }}
      - run: python -m pip install -e ".[dev]"
      - run: python -m normal_forms.catalog
      - run: python -m pytest tests code/python -v

  atlas:
    runs-on: ubuntu-latest
    timeout-minutes: 10
    steps:
      - uses: actions/checkout@3d3c42e5aac5ba805825da76410c181273ba90b1 # v7
      - name: Run the exact checker and verify the derivation DAG
        run: cargo test --locked --manifest-path code/rust/Cargo.toml
      - name: Install Elan
        shell: bash
        run: |
          curl --fail --silent --show-error --location \
            https://github.com/leanprover/elan/releases/download/v4.2.0/elan-x86_64-unknown-linux-gnu.tar.gz \
            --output "$RUNNER_TEMP/elan.tar.gz"
          echo "620db834935d0da55ac9cda207b2e370e8034061cbb0228af5eb6c14b02f0c0c  $RUNNER_TEMP/elan.tar.gz" | sha256sum --check
          tar -xzf "$RUNNER_TEMP/elan.tar.gz" -C "$RUNNER_TEMP" elan-init
          "$RUNNER_TEMP/elan-init" -y --default-toolchain none --no-modify-path
          echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
      - name: Build the pinned Lean package and audit its named proofs
        working-directory: lean4
        shell: bash
        run: |
          lake build
          lake env lean SimplexNf/Axioms.lean | tee "$RUNNER_TEMP/bqnf-axioms.txt"
          if grep -q sorryAx "$RUNNER_TEMP/bqnf-axioms.txt"; then
            exit 1
          fi

  distribution:
    runs-on: ubuntu-latest
    timeout-minutes: 10
    steps:
      - uses: actions/checkout@3d3c42e5aac5ba805825da76410c181273ba90b1 # v7
      - uses: actions/setup-python@6d4fd22b20465ccc0f7354476588e8df7c9ca0e0 # v7
        with:
          python-version: '3.14'
      - run: python -m pip install build
      # By default build creates an sdist, then builds the wheel from that sdist.
      - run: python -m build
      - name: Install and exercise wheel outside the checkout
        shell: bash
        run: |
          python -m venv "$RUNNER_TEMP/wheel-env"
          wheel=("$GITHUB_WORKSPACE"/dist/*.whl)
          "$RUNNER_TEMP/wheel-env/bin/python" -m pip install "${wheel[0]}"
          cd "$RUNNER_TEMP"
          "$RUNNER_TEMP/wheel-env/bin/python" -I "$GITHUB_WORKSPACE/scripts/installed_smoke.py"
          "$RUNNER_TEMP/wheel-env/bin/python" -I -m normal_forms.catalog


```

## `atlas/archive/080_simplex_normal_forms_source/code/python/pyproject.toml`

- original: `atlas/archive/080_simplex_normal_forms_source/code/python/pyproject.toml`
- sha256: `8a876ffd58f0a5031c7272c03e30dafde98f3a18d573e9acdf9120c3173e41a4`
- words: 156

```text
[build-system]
requires = ["setuptools>=77.0"]
build-backend = "setuptools.build_meta"

[project]
name = "simplex-normal-forms"
version = "0.1.0"
description = "Boundary-Certified Data Architecture, Relational Normalization, Cochain Retraction & NF-IR Compiler"
readme = "normal_forms/README.md"
requires-python = ">=3.10"
license = "MIT"
authors = [
    { name = "Simplex Normal Forms Authors" }
]
classifiers = [
    "Development Status :: 4 - Beta",
    "Intended Audience :: Developers",
    "Intended Audience :: Science/Research",
    "Programming Language :: Python :: 3",
    "Programming Language :: Python :: 3.10",
    "Programming Language :: Python :: 3.11",
    "Programming Language :: Python :: 3.12",
    "Programming Language :: Python :: 3.13",
    "Programming Language :: Python :: 3.14",
    "Topic :: Database",
    "Topic :: Software Development :: Compilers",
]
dependencies = [
    "pyyaml>=6.0",
    "pydantic>=2.0",
]

[project.optional-dependencies]
dev = [
    "pytest>=8.0.0",
    "hypothesis>=6.0.0",
    "httpx>=0.24.0",
    "build>=1.2",
]

[tool.setuptools]
packages = [
    "normal_forms", "normal_forms.bqnf", "normal_forms.domain",
    "normal_forms.rop", "normal_forms.tower", "normal_forms._golden_nfs",
]

[tool.setuptools.package-data]
"normal_forms" = [
    "*.yaml", "*.sql", "*.json", "*.md", "*.svg", "*.jpg",
    "_golden_nfs/*.yaml", "_golden_nfs/*.sql",
    "bqnf/*.yaml", "bqnf/*.svg", "bqnf/*.jpg",
    "data/*.json",
]
"normal_forms.domain" = ["*.yaml"]

```

## `atlas/archive/080_simplex_normal_forms_source/code/python/normal_forms/README.md`

- original: `atlas/archive/080_simplex_normal_forms_source/code/python/normal_forms/README.md`
- sha256: `db1d0a2da1c505b4a0e43f53e7c273cea03a917179431eaa11814363710ad9e3`
- words: 63
- also_byte_identical:
  - `atlas/archive/080_simplex_normal_forms_source/normal_forms/README.md`

```markdown
# Normal-form Python tools

Each normal form sits in this directory with its contract and diagram.
The name is `nf.<domain>.<form>.<ext>`. The rule is
[`_golden_nfs/naming_rule.yaml`](_golden_nfs/naming_rule.yaml).

`contract_paths.py` reads this directory in a checkout and in an installed wheel.

The four descriptive `*_example.py` modules are executable examples. Exact
mathematical predicates live in the `normal_forms.domain` modules;
infrastructure modules provide only filesystem, SQLite, and YAML adapters.

AuthorityEffect: None.

```

## `atlas/archive/080_simplex_normal_forms_source/dag/derivation_dag.json`

- original: `atlas/archive/080_simplex_normal_forms_source/dag/derivation_dag.json`
- sha256: `4ffb33e32f98e16e8383dbabc87469b0db0baa6db7dcaaa6b68ee833e89ff922`
- words: 2530

```json
{
  "schema_version": "1.1.0",
  "title": "Simplex Normal Forms derivation DAG",
  "description": "BQNF slice in this file. Corpus obligations and prose records are the files in corpus_nodes. The checker composes them into one acyclic graph. Archive papers are provenance and are not proof dependencies. AuthorityEffect: None. certified_implies_authorized: false.",
  "authority_effect": "None",
  "certified_implies_authorized": false,
  "statuses": {
    "PROVED_LEAN": "A named Lean 4 theorem states the claim in the recorded scope, and lake build of lean4/ completed with zero sorry.",
    "TESTED_RUST": "Checked by a named Rust test on the shared finite fixtures.",
    "TESTED_PYTHON": "Checked by a named Python test against the existing simulator, on a different representation from the cochain checker.",
    "EMPIRICAL": "Measured in a recorded run that is not a theorem and not one of the named tests.",
    "PROSE_ONLY": "A documented source fact with no Lean theorem and no Rust or Python test.",
    "OPEN": "Declared or intended, and neither proved nor tested here.",
    "ARCHIVED_UNREPLAYED": "A pinned external comparison whose replay was not run for this record."
  },
  "claim_correspondence_vocabulary": {
    "AUTHOR_MATCHED": "The statement was written against the cited theorem by the author of this pass. It is not an independent review.",
    "NOT_APPLICABLE": "No Lean theorem is cited for this node."
  },
  "proof_existence_vs_correspondence": "lean_proof_status records whether the cited proof elaborated. claim_correspondence records whether the prose was matched to that theorem. status is the Atlas label. A contract's declared status stays in contract.declared_status. Replay outcome stays in the receipt.",
  "counts": {
    "ARCHIVED_UNREPLAYED": 2,
    "OPEN": 62,
    "PROSE_ONLY": 43,
    "PROVED_LEAN": 13,
    "TESTED_RUST": 1
  },
  "corpus_nodes": [
    "dag/derivations/corpus/01-classical/nodes.json",
    "dag/derivations/corpus/02-change/nodes.json",
    "dag/derivations/corpus/03-observation/nodes.json",
    "dag/derivations/corpus/04-evidence/nodes.json",
    "dag/derivations/corpus/05-derivation/nodes.json",
    "dag/derivations/corpus/05-measure/nodes.json",
    "dag/derivations/corpus/05-adjunct/nodes.json",
    "dag/derivations/corpus/06-representation/nodes.json",
    "dag/derivations/corpus/07-physics-cdt/nodes.json",
    "dag/derivations/corpus/08-physics-rest/nodes.json",
    "dag/derivations/corpus/09-docs/nodes.json",
    "dag/derivations/corpus/10-web-overnight/nodes.json"
  ],
  "nodes": [
    {
      "id": "bqnf.repair_residual_zero",
      "statement": "For every integer potential α and every edge e, the repair residual of ω = d₀α is zero on e.",
      "assumptions": ["V is any type", "an edge has a source and a target", "cochains take values in Int", "d₀α(e) = α(tgt) − α(src)", "residual(α, ω, e) = ω(e) − d₀α(e)"],
      "scope": "One edge at a time. This does not quantify over faces, cycles, or application aggregates.",
      "status": "PROVED_LEAN",
      "lean_proof_status": "elaborated",
      "claim_correspondence": "AUTHOR_MATCHED",
      "contract_declared_status": null,
      "replay_receipt": "dag/derivations/bqnf/receipts/lean_build.json",
      "lean_theorems": ["Atlas.Bqnf.residual_zero_of_exact"],
      "rust_tests": [],
      "python_tests": [],
      "depends_on": [],
      "archive_refs": ["atlas/archive/03-change-boundary-quotient-and-evidence.md"],
      "sources": ["lean4/SimplexNf/BqnfSlice.lean"],
      "source_anchors": [{"repository": "https://github.com/dbccpage/simplex-normal-forms.git", "path": "lean4/SimplexNf/BqnfSlice.lean", "sha256": "2653882e5663d902fcd68909089c3abf7411f6e3b59288024dd70db446c4d341"}],
      "contract_map": {"contract_id": "nf.change.bqnf", "obligation_ids": ["bqnf.boundary_exactness", "bqnf.boundary_repair_soundness"], "discharges_obligation": false},
      "notes": "A narrower exactness fact. It does not discharge the contract obligations."
    },
    {
      "id": "bqnf.circulation_of_coboundary",
      "statement": "On the oriented 3-cycle with vertices a, b, and c, the circulation of d₀α is zero for every integer potential α.",
      "assumptions": ["vertices are the inductive type V3 with constructors a, b, and c", "circulation is the sum of the three oriented edges a→b, b→c, and c→a"],
      "scope": "One fixed 3-cycle. Not an arbitrary closed walk.",
      "status": "PROVED_LEAN",
      "lean_proof_status": "elaborated",
      "claim_correspondence": "AUTHOR_MATCHED",
      "contract_declared_status": null,
      "replay_receipt": "dag/derivations/bqnf/receipts/lean_build.json",
      "lean_theorems": ["Atlas.Bqnf.circulation_of_coboundary"],
      "rust_tests": [],
      "python_tests": [],
      "depends_on": [],
      "archive_refs": ["atlas/archive/06-simplicial-physical-and-motion-contracts.md"],
      "sources": ["lean4/SimplexNf/BqnfSlice.lean"],
      "source_anchors": [{"repository": "https://github.com/dbccpage/simplex-normal-forms.git", "path": "lean4/SimplexNf/BqnfSlice.lean", "sha256": "2653882e5663d902fcd68909089c3abf7411f6e3b59288024dd70db446c4d341"}],
      "notes": ""
    },
    {
      "id": "bqnf.nonzero_circulation_obstruction",
      "statement": "If the circulation of ω on that 3-cycle is nonzero, no integer potential makes the repair residual zero on every edge.",
      "assumptions": ["the circulation of every coboundary on this cycle is zero", "a zero residual on an edge means the edge weight equals the potential difference"],
      "scope": "The same fixed 3-cycle as bqnf.circulation_of_coboundary. A zero-circulation balanced defect is not an instance of this obstruction.",
      "status": "PROVED_LEAN",
      "lean_proof_status": "elaborated",
      "claim_correspondence": "AUTHOR_MATCHED",
      "contract_declared_status": null,
      "replay_receipt": "dag/derivations/bqnf/receipts/lean_build.json",
      "lean_theorems": ["Atlas.Bqnf.nonzero_circulation_rules_out_potential"],
      "rust_tests": [],
      "python_tests": [],
      "depends_on": ["bqnf.circulation_of_coboundary"],
      "archive_refs": ["atlas/archive/06-simplicial-physical-and-motion-contracts.md"],
      "sources": ["lean4/SimplexNf/BqnfSlice.lean"],
      "source_anchors": [{"repository": "https://github.com/dbccpage/simplex-normal-forms.git", "path": "lean4/SimplexNf/BqnfSlice.lean", "sha256": "2653882e5663d902fcd68909089c3abf7411f6e3b59288024dd70db446c4d341"}],
      "notes": "The proof rewrites a zero residual into equality with d₀α and then uses circulation of a coboundary."
    },
    {
      "id": "bqnf.d1_d0",
      "statement": "Where a face is declared as three edges that chain head to tail, d₁(d₀α) = 0.",
      "assumptions": ["the face supplies three edges", "the target of each edge is the source of the next", "the third edge returns to the source of the first", "d₁ sums the three edge values"],
      "scope": "Faces that meet the chaining hypotheses. Undeclared faces are outside the theorem.",
      "status": "PROVED_LEAN",
      "lean_proof_status": "elaborated",
      "claim_correspondence": "AUTHOR_MATCHED",
      "contract_declared_status": null,
      "replay_receipt": "dag/derivations/bqnf/receipts/lean_build.json",
      "lean_theorems": ["Atlas.Bqnf.d1_d0_of_declared_face"],
      "rust_tests": [],
      "python_tests": [],
      "depends_on": [],
      "archive_refs": ["atlas/archive/06-simplicial-physical-and-motion-contracts.md"],
      "sources": ["lean4/SimplexNf/BqnfSlice.lean"],
      "source_anchors": [{"repository": "https://github.com/dbccpage/simplex-normal-forms.git", "path": "lean4/SimplexNf/BqnfSlice.lean", "sha256": "2653882e5663d902fcd68909089c3abf7411f6e3b59288024dd70db446c4d341"}],
      "notes": "This identity is not a hypothesis of the grouped SUM theorem."
    },
    {
      "id": "bqnf.sum_update_agrees_with_recompute",
      "statement": "Appending one integer row (region, amount) increases that region's groupSum by amount, which is the same change as recomputing the SUM of the extended list.",
      "assumptions": ["a row is a pair of a String group key and an Int amount", "groupSum adds the amount when the key matches and adds zero otherwise", "groupSum of a concatenation is the sum of the groupSums"],
      "scope": "Lists of integer rows and one group key. The proof does not mention d₀ or d₁. It does not cover MIN, MAX, floats, or SQL state.",
      "status": "PROVED_LEAN",
      "lean_proof_status": "elaborated",
      "claim_correspondence": "AUTHOR_MATCHED",
      "contract_declared_status": null,
      "replay_receipt": "dag/derivations/bqnf/receipts/lean_build.json",
      "lean_theorems": ["Atlas.Bqnf.insert_agrees_with_recomputed_group_sum", "Atlas.Bqnf.groupSum_append"],
      "rust_tests": [],
      "python_tests": [],
      "depends_on": [],
      "archive_refs": ["atlas/archive/03-change-boundary-quotient-and-evidence.md"],
      "sources": ["lean4/SimplexNf/BqnfSlice.lean"],
      "source_anchors": [{"repository": "https://github.com/dbccpage/simplex-normal-forms.git", "path": "lean4/SimplexNf/BqnfSlice.lean", "sha256": "2653882e5663d902fcd68909089c3abf7411f6e3b59288024dd70db446c4d341"}],
      "notes": "Application-level SUM agreement has its own assumptions. The cochain identity does not establish it."
    },
    {
      "id": "bqnf.d1_d0_does_not_determine_group_sum",
      "statement": "For the same potential and chained face on V3, face nilpotence holds and two one-row sales lists give distinct North group sums.",
      "assumptions": ["the face-chaining hypotheses of bqnf.d1_d0", "groupSum on the two stated integer sales lists"],
      "scope": "Two explicit singleton lists in the Lean integer SUM model with the same face and potential.",
      "status": "PROVED_LEAN",
      "lean_proof_status": "elaborated",
      "claim_correspondence": "AUTHOR_MATCHED",
      "contract_declared_status": null,
      "replay_receipt": "dag/derivations/bqnf/receipts/lean_build.json",
      "lean_theorems": ["Atlas.Bqnf.d1_d0_does_not_determine_group_sum"],
      "rust_tests": [],
      "python_tests": [],
      "depends_on": ["bqnf.d1_d0"],
      "archive_refs": ["atlas/archive/08-parity-across-implementations.md"],
      "sources": ["lean4/SimplexNf/BqnfSlice.lean"],
      "source_anchors": [{"repository": "https://github.com/dbccpage/simplex-normal-forms.git", "path": "lean4/SimplexNf/BqnfSlice.lean", "sha256": "2653882e5663d902fcd68909089c3abf7411f6e3b59288024dd70db446c4d341"}],
      "notes": "The SUM agreement claim does not depend on this node or on bqnf.d1_d0."
    },
    {
      "id": "bqnf.rust_exactness_checker",
      "statement": "On each shared fixture, the checker returns either a potential that an independent edge check accepts, or a closed sequence of oriented edge indices whose independent signed sum equals the reported nonzero circulation. The disconnected fixture keeps an independent additive constant on the second component.",
      "assumptions": ["vertices are a finite index set", "each edge carries one i64 weight", "overflow is an error", "the checker does not read faces"],
      "scope": "The five fixtures in dag/derivations/bqnf/fixtures/cochain_cases.json: zero defect, nonzero exact defect, unfilled cycle with weights 1,1,1, filled triangle with weights 1,0,0, and two exact components. Targeted tests also exercise parallel edges, antiparallel edges, self-loops, and malformed witnesses.",
      "status": "TESTED_RUST",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "replay_receipt": "dag/derivations/bqnf/receipts/rust_checker.json",
      "lean_theorems": [],
      "rust_tests": ["zero_defect_returns_checkable_potential", "exact_defect_returns_checkable_potential", "unfilled_cycle_has_nonzero_circulation", "filled_triangle_closure_violation_is_a_nonzero_cycle", "disconnected_components_have_independent_constants", "parallel_edges_and_loops_have_checkable_obstructions", "witness_verifiers_reject_invalid_edges"],
      "python_tests": [],
      "depends_on": [],
      "archive_refs": ["atlas/archive/08-parity-across-implementations.md"],
      "sources": ["code/rust/src/lib.rs", "code/rust/tests/bqnf_checker.rs", "dag/derivations/bqnf/fixtures/cochain_cases.json"],
      "source_anchors": [{"repository": "https://github.com/dbccpage/simplex-normal-forms.git", "path": "code/rust/src/lib.rs", "sha256": "eb040fbeb40ebbb1f8caaf7ae1965dadaacc1cd9f3a80acf1d612d3594fe0f16"}],
      "notes": "Finite checks. They do not replace the Lean statements and they do not replay the 249-case fixture."
    },
    {
      "id": "bqnf.simulator_replay",
      "statement": "Inside the sales relation grouped by region with aggregate SUM(amount), each supported insert, update, and preserve case from the shared fixture agrees with an independent recomputation of total_sales and sale_count. A delete whose before-image is absent or unmatched leaves that state unchanged.",
      "assumptions": ["the boundary is the one in simulator_cases.json", "amounts are integers", "the 2026-11-15 adapter called web.app.simulate_bqnf_stream with use_cochain=False", "that module is no longer in this tree", "the recomputation does not read the simulator cache"],
      "scope": "Preserve outside the relation, two inserts, one update of a matching before-image, one unmatched before-image, and one absent before-image. Not a cochain witness and not the 249-case Rust parity fixture.",
      "status": "ARCHIVED_UNREPLAYED",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "replay_receipt": "dag/derivations/bqnf/receipts/python_simulator.json",
      "lean_theorems": [],
      "rust_tests": [],
      "python_tests": [],
      "depends_on": [],
      "archive_refs": ["atlas/archive/03-change-boundary-quotient-and-evidence.md", "atlas/archive/07-studio-ir-and-recorded-evidence.md"],
      "sources": ["code/python/replay_bqnf.py", "dag/derivations/bqnf/fixtures/simulator_cases.json"],
      "source_anchors": [{"repository": "https://github.com/dbccpage/simplex-normal-forms.git", "path": "code/python/replay_bqnf.py", "sha256": "ef60ceb96001ec4c9917972ca267375b5e7b432af96d4c4ee9ce02fa84865dd9"}],
      "notes": "The 2026-11-15 receipt recorded 3 passed against web.app. That module is no longer in this tree, so the row is not a live replay. Simulator rows and exact cochain checks are different evidence."
    },
    {
      "id": "bqnf.obligation.boundary_exactness",
      "statement": "The contract declares obligation bqnf.boundary_exactness at section 6.1 with status theorem_shaped. This row tracks that declaration. It does not supply the section 6.1 proof.",
      "assumptions": ["the obligation text is the declaration in the contract file"],
      "scope": "nf.change.bqnf as declared. The slice theorems are narrower and are not prerequisites of this row.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "theorem_shaped",
      "lean_theorems": [],
      "rust_tests": [],
      "python_tests": [],
      "depends_on": [],
      "archive_refs": ["atlas/archive/03-change-boundary-quotient-and-evidence.md"],
      "sources": ["normal_forms/nf.change.bqnf.yaml"],
      "source_anchors": [{"repository": "https://github.com/dbccpage/simplex-normal-forms.git", "path": "normal_forms/nf.change.bqnf.yaml", "sha256": "f47e759812bcca29e7cc2aada782f8d0e76bf8774726fc744f5301cf176a8451"}],
      "contract": {
        "id": "nf.change.bqnf",
        "path": "normal_forms/nf.change.bqnf.yaml",
        "obligation_id": "bqnf.boundary_exactness",
        "section": "6.1",
        "declared_status": "theorem_shaped",
        "theory_status": "proposed",
        "contract_status": "draft",
        "verification_status": "absent"
      },
      "notes": "Mapped claims do not discharge this obligation."
    },
    {
      "id": "bqnf.obligation.boundary_repair_soundness",
      "statement": "The contract declares obligation bqnf.boundary_repair_soundness at section 6.2 with status theorem_shaped. This row tracks that declaration. It does not supply the section 6.2 proof.",
      "assumptions": ["the obligation text is the declaration in the contract file"],
      "scope": "nf.change.bqnf as declared. Repair soundness for the admitted SPJA fragment remains open.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "theorem_shaped",
      "lean_theorems": [],
      "rust_tests": [],
      "python_tests": [],
      "depends_on": [],
      "archive_refs": ["atlas/archive/03-change-boundary-quotient-and-evidence.md"],
      "sources": ["normal_forms/nf.change.bqnf.yaml"],
      "source_anchors": [{"repository": "https://github.com/dbccpage/simplex-normal-forms.git", "path": "normal_forms/nf.change.bqnf.yaml", "sha256": "f47e759812bcca29e7cc2aada782f8d0e76bf8774726fc744f5301cf176a8451"}],
      "contract": {
        "id": "nf.change.bqnf",
        "path": "normal_forms/nf.change.bqnf.yaml",
        "obligation_id": "bqnf.boundary_repair_soundness",
        "section": "6.2",
        "declared_status": "theorem_shaped",
        "theory_status": "proposed",
        "contract_status": "draft",
        "verification_status": "absent"
      },
      "notes": "Mapped claims do not discharge this obligation."
    },
    {
      "id": "src.disagreement.bigquery_wording",
      "statement": "The developer skill expands BQNF as BigQuery Normal Form and describes append-only deduplication. The contract nf.change.bqnf names Boundary-Quotient Normal Form. The skill sentence is a source disagreement, not the contract definition.",
      "assumptions": ["both texts are quoted from the pinned files"],
      "scope": "Wording only. No theorem or test is claimed.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "lean_theorems": [],
      "rust_tests": [],
      "python_tests": [],
      "depends_on": [],
      "archive_refs": ["atlas/archive/03-change-boundary-quotient-and-evidence.md", "atlas/archive/08-parity-across-implementations.md"],
      "sources": ["omega_engine_operads/skills/techne-code-normal-forms-developer/SKILL.md", "normal_forms/nf.change.bqnf.yaml"],
      "source_anchors": [{"repository": "https://github.com/dbccpage/anomalon.git", "commit": "703dd6de38ecd1b244f19811f2957f781538e687", "path": "omega_engine_operads/skills/techne-code-normal-forms-developer/SKILL.md", "identifier": "BigQuery Normal Form (BQNF)"}],
      "notes": "Provenance. Not a proof dependency of any BQNF claim."
    },
    {
      "id": "evidence.frozen_python_rust_v1",
      "statement": "anomalon holds a frozen Python-to-Rust comparison of 249 cases. This record pins the fixture hash, the case breakdown, and the two test names. The comparison was not replayed against the current Simplex implementation.",
      "assumptions": ["the fixture bytes hashed here are the bytes at the pinned anomalon commit", "the source_commit field inside the fixture is the prefix eb5b7d675"],
      "scope": "relational 177, relational_raw 8, dpo 26, bqnf 16, micnf 12, tsnf 10. Not the Simplex simulator replay.",
      "status": "ARCHIVED_UNREPLAYED",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "replay_receipt": "dag/derivations/bqnf/receipts/frozen_python_rust_v1.json",
      "lean_theorems": [],
      "rust_tests": [],
      "python_tests": [],
      "depends_on": [],
      "archive_refs": ["atlas/archive/08-parity-across-implementations.md"],
      "sources": ["omega_engine/crates_rs/tests/omega_solvers/fixtures/python_normal_forms_v1.json", "omega_engine/crates_rs/tests/omega_solvers/normal_forms_parity.rs"],
      "source_anchors": [{"repository": "https://github.com/dbccpage/anomalon.git", "commit": "703dd6de38ecd1b244f19811f2957f781538e687", "path": "omega_engine/crates_rs/tests/omega_solvers/fixtures/python_normal_forms_v1.json", "sha256": "18167a50d5cdea8cd24c0c7c09c88e4e6e7865baec2ff241d1b02592aed7ebfc", "fixture_source_commit": "eb5b7d675e20b23a0af0f374d9f37e7f92078e75", "tests": ["every_captured_case_matches", "empty_payloads_are_refused_not_dropped"]}],
      "notes": "Separate from bqnf.simulator_replay."
    },
    {
      "id": "ext.bqnf.witnessed_difference",
      "statement": "An irreflexive witnessed relation separates its endpoints: a proof of R x y with no z related to itself yields x ≠ y.",
      "assumptions": ["R is irreflexive"],
      "scope": "The vendored theorem distinct_of_witnessed_difference. Not a contract obligation.",
      "status": "PROVED_LEAN",
      "lean_proof_status": "elaborated",
      "claim_correspondence": "AUTHOR_MATCHED",
      "contract_declared_status": null,
      "replay_receipt": "dag/derivations/bqnf/receipts/lean_build.json",
      "lean_theorems": ["ResearchPrograms.NormalForms.BQNF.distinct_of_witnessed_difference"],
      "rust_tests": [],
      "python_tests": [],
      "depends_on": [],
      "archive_refs": ["atlas/archive/06-simplicial-physical-and-motion-contracts.md"],
      "sources": ["lean4/SimplexNf/ExternalBqnf.lean"],
      "source_anchors": [{"repository": "https://github.com/dbccpage/anomalon.git", "commit": "703dd6de38ecd1b244f19811f2957f781538e687", "path": "lean4/research_programs/normal_forms/BQNF.lean", "vendored_path": "lean4/SimplexNf/ExternalBqnf.lean", "vendored_sha256": "655384d082205acd89190bfdfffce093e7dcd41830e13b4f2a16f9f5a747790e"}],
      "notes": "Axiom print: no axioms. The source header says elaboration was not observed in the original edit."
    },
    {
      "id": "ext.bqnf.d1_d0_cancellation",
      "statement": "For an integer 0-cochain f and a triangle t in the vendored development, d₁(d₀ f) t = 0.",
      "assumptions": ["the triangle type and coboundary of ResearchPrograms.NormalForms.BQNF"],
      "scope": "The vendored theorem d1_d0_cancellation. Papers 06 and 08 previously cited only this declaration. The file contains the other groups below.",
      "status": "PROVED_LEAN",
      "lean_proof_status": "elaborated",
      "claim_correspondence": "AUTHOR_MATCHED",
      "contract_declared_status": null,
      "replay_receipt": "dag/derivations/bqnf/receipts/lean_build.json",
      "lean_theorems": ["ResearchPrograms.NormalForms.BQNF.d1_d0_cancellation"],
      "rust_tests": [],
      "python_tests": [],
      "depends_on": [],
      "archive_refs": ["atlas/archive/06-simplicial-physical-and-motion-contracts.md"],
      "sources": ["lean4/SimplexNf/ExternalBqnf.lean"],
      "source_anchors": [{"repository": "https://github.com/dbccpage/anomalon.git", "commit": "703dd6de38ecd1b244f19811f2957f781538e687", "path": "lean4/research_programs/normal_forms/BQNF.lean", "vendored_path": "lean4/SimplexNf/ExternalBqnf.lean", "vendored_sha256": "655384d082205acd89190bfdfffce093e7dcd41830e13b4f2a16f9f5a747790e"}],
      "notes": "Axioms: propext, Quot.sound."
    },
    {
      "id": "ext.bqnf.repair_laws",
      "statement": "Repair by a potential composes by adding potentials, the zero potential is the identity repair, repair preserves d₁, and repairing an exact cochain by its own potential yields zero.",
      "assumptions": ["repair subtracts d₀α from a 1-cochain", "the triangle used by repair_preserves_d1 is the vendored triangle"],
      "scope": "repair_composition, repair_identity, repair_preserves_d1, and exact_repair_vanishes in the vendored file.",
      "status": "PROVED_LEAN",
      "lean_proof_status": "elaborated",
      "claim_correspondence": "AUTHOR_MATCHED",
      "contract_declared_status": null,
      "replay_receipt": "dag/derivations/bqnf/receipts/lean_build.json",
      "lean_theorems": ["ResearchPrograms.NormalForms.BQNF.repair_composition", "ResearchPrograms.NormalForms.BQNF.repair_identity", "ResearchPrograms.NormalForms.BQNF.repair_preserves_d1", "ResearchPrograms.NormalForms.BQNF.exact_repair_vanishes"],
      "rust_tests": [],
      "python_tests": [],
      "depends_on": [],
      "archive_refs": ["atlas/archive/06-simplicial-physical-and-motion-contracts.md"],
      "sources": ["lean4/SimplexNf/ExternalBqnf.lean"],
      "source_anchors": [{"repository": "https://github.com/dbccpage/anomalon.git", "commit": "703dd6de38ecd1b244f19811f2957f781538e687", "path": "lean4/research_programs/normal_forms/BQNF.lean", "vendored_path": "lean4/SimplexNf/ExternalBqnf.lean", "vendored_sha256": "655384d082205acd89190bfdfffce093e7dcd41830e13b4f2a16f9f5a747790e"}],
      "notes": "Axioms on the printed repair theorems: propext, Quot.sound."
    },
    {
      "id": "ext.bqnf.circulation_obstruction",
      "statement": "Coboundaries have circulation zero on the vendored 3-cycle, circulation is unchanged by repair, and a cochain with nonzero circulation is not repaired to zero by any potential.",
      "assumptions": ["the vendored Cycle3Vertex and circulation"],
      "scope": "circulation_coboundary_zero, circulation_invariant_under_repairs, and non_exact_circulation_unrepairable.",
      "status": "PROVED_LEAN",
      "lean_proof_status": "elaborated",
      "claim_correspondence": "AUTHOR_MATCHED",
      "contract_declared_status": null,
      "replay_receipt": "dag/derivations/bqnf/receipts/lean_build.json",
      "lean_theorems": ["ResearchPrograms.NormalForms.BQNF.circulation_coboundary_zero", "ResearchPrograms.NormalForms.BQNF.circulation_invariant_under_repairs", "ResearchPrograms.NormalForms.BQNF.non_exact_circulation_unrepairable"],
      "rust_tests": [],
      "python_tests": [],
      "depends_on": [],
      "archive_refs": ["atlas/archive/06-simplicial-physical-and-motion-contracts.md"],
      "sources": ["lean4/SimplexNf/ExternalBqnf.lean"],
      "source_anchors": [{"repository": "https://github.com/dbccpage/anomalon.git", "commit": "703dd6de38ecd1b244f19811f2957f781538e687", "path": "lean4/research_programs/normal_forms/BQNF.lean", "vendored_path": "lean4/SimplexNf/ExternalBqnf.lean", "vendored_sha256": "655384d082205acd89190bfdfffce093e7dcd41830e13b4f2a16f9f5a747790e"}],
      "notes": "Axioms: propext, Quot.sound. Not a dependency of the contract obligation rows."
    },
    {
      "id": "ext.bqnf.scalar_mean_insufficiency",
      "statement": "Two histories can share the scalar mean 3. After inserting 9 their updated means are distinct, so no function of the old mean and the inserted value agrees with both outcomes.",
      "assumptions": ["History A starts at sum 6 and count 2", "History B starts at sum 9 and count 3", "means are rational pairs with positive denominator"],
      "scope": "history_a_mean_initial, history_b_mean_initial, updated_means_distinct, and report_insufficiency_scalar_mean. An example, not the sales simulator.",
      "status": "PROVED_LEAN",
      "lean_proof_status": "elaborated",
      "claim_correspondence": "AUTHOR_MATCHED",
      "contract_declared_status": null,
      "replay_receipt": "dag/derivations/bqnf/receipts/lean_build.json",
      "lean_theorems": ["ResearchPrograms.NormalForms.BQNF.history_a_mean_initial", "ResearchPrograms.NormalForms.BQNF.history_b_mean_initial", "ResearchPrograms.NormalForms.BQNF.updated_means_distinct", "ResearchPrograms.NormalForms.BQNF.report_insufficiency_scalar_mean"],
      "rust_tests": [],
      "python_tests": [],
      "depends_on": [],
      "archive_refs": ["atlas/archive/06-simplicial-physical-and-motion-contracts.md"],
      "sources": ["lean4/SimplexNf/ExternalBqnf.lean"],
      "source_anchors": [{"repository": "https://github.com/dbccpage/anomalon.git", "commit": "703dd6de38ecd1b244f19811f2957f781538e687", "path": "lean4/research_programs/normal_forms/BQNF.lean", "vendored_path": "lean4/SimplexNf/ExternalBqnf.lean", "vendored_sha256": "655384d082205acd89190bfdfffce093e7dcd41830e13b4f2a16f9f5a747790e"}],
      "notes": "report_insufficiency_scalar_mean depends on axioms propext and Quot.sound. The two initial-mean equalities were not separately printed; they elaborated with the file."
    },
    {
      "id": "ext.bqnf.sum_count_examples",
      "statement": "The pair (sum, count) separates the two histories. Insert, update, and delete on those concrete states match the stated results, and deleting from the empty state is refused.",
      "assumptions": ["SumCountState stores an Int sum and a Nat count", "delete on count zero returns refusedEmpty", "the equalities are the concrete ones in the vendored theorems"],
      "scope": "extended_representation_separates_fibers, extended_insert_sound_hist_a, extended_insert_sound_hist_b, extended_update_sound, extended_delete_sound, and empty_sum_count_delete_is_refused. Finite examples, not the grouped-list SUM theorem in Atlas.Bqnf.",
      "status": "PROVED_LEAN",
      "lean_proof_status": "elaborated",
      "claim_correspondence": "AUTHOR_MATCHED",
      "contract_declared_status": null,
      "replay_receipt": "dag/derivations/bqnf/receipts/lean_build.json",
      "lean_theorems": ["ResearchPrograms.NormalForms.BQNF.extended_representation_separates_fibers", "ResearchPrograms.NormalForms.BQNF.extended_insert_sound_hist_a", "ResearchPrograms.NormalForms.BQNF.extended_insert_sound_hist_b", "ResearchPrograms.NormalForms.BQNF.extended_update_sound", "ResearchPrograms.NormalForms.BQNF.extended_delete_sound", "ResearchPrograms.NormalForms.BQNF.empty_sum_count_delete_is_refused"],
      "rust_tests": [],
      "python_tests": [],
      "depends_on": [],
      "archive_refs": ["atlas/archive/06-simplicial-physical-and-motion-contracts.md"],
      "sources": ["lean4/SimplexNf/ExternalBqnf.lean"],
      "source_anchors": [{"repository": "https://github.com/dbccpage/anomalon.git", "commit": "703dd6de38ecd1b244f19811f2957f781538e687", "path": "lean4/research_programs/normal_forms/BQNF.lean", "vendored_path": "lean4/SimplexNf/ExternalBqnf.lean", "vendored_sha256": "655384d082205acd89190bfdfffce093e7dcd41830e13b4f2a16f9f5a747790e"}],
      "notes": "The printed insert, update, delete, and empty-delete theorems use no axioms. extended_insert_sound_hist_b and extended_representation_separates_fibers elaborated with the file and were not in the axiom print list."
    },
    {
      "id": "ext.bqnf.route_examples",
      "statement": "The vendored router preserves a zero defect, leaves zero circulation unresolved, keeps a balanced defect of weights 1, −1, 0 after the zero potential, sends nonzero circulation with an extension flag to the extended regime, and otherwise retains that circulation.",
      "assumptions": ["route_transition is the case split in the vendored file", "balanced_defect is 1, −1, 0 on the three cycle edges", "zero circulation is not treated as a certificate that the zero potential repairs the cochain"],
      "scope": "zero_defect_preserves, exact_zero_circulation_is_not_the_zero_potential, balanced_edge_values, balanced_defect_has_zero_circulation, zero_potential_does_not_cancel_balanced_defect, obstruction_routes_to_extension, and unextended_obstruction_retains_remainder.",
      "status": "PROVED_LEAN",
      "lean_proof_status": "elaborated",
      "claim_correspondence": "AUTHOR_MATCHED",
      "contract_declared_status": null,
      "replay_receipt": "dag/derivations/bqnf/receipts/lean_build.json",
      "lean_theorems": ["ResearchPrograms.NormalForms.BQNF.zero_defect_preserves", "ResearchPrograms.NormalForms.BQNF.exact_zero_circulation_is_not_the_zero_potential", "ResearchPrograms.NormalForms.BQNF.balanced_edge_values", "ResearchPrograms.NormalForms.BQNF.balanced_defect_has_zero_circulation", "ResearchPrograms.NormalForms.BQNF.zero_potential_does_not_cancel_balanced_defect", "ResearchPrograms.NormalForms.BQNF.obstruction_routes_to_extension", "ResearchPrograms.NormalForms.BQNF.unextended_obstruction_retains_remainder"],
      "rust_tests": [],
      "python_tests": [],
      "depends_on": [],
      "archive_refs": ["atlas/archive/06-simplicial-physical-and-motion-contracts.md"],
      "sources": ["lean4/SimplexNf/ExternalBqnf.lean"],
      "source_anchors": [{"repository": "https://github.com/dbccpage/anomalon.git", "commit": "703dd6de38ecd1b244f19811f2957f781538e687", "path": "lean4/research_programs/normal_forms/BQNF.lean", "vendored_path": "lean4/SimplexNf/ExternalBqnf.lean", "vendored_sha256": "655384d082205acd89190bfdfffce093e7dcd41830e13b4f2a16f9f5a747790e"}],
      "notes": "Printed axioms: zero_defect_preserves has none; the two route theorems use propext. The balanced theorems elaborated with the file and were not in the axiom print list."
    }
  ],
  "edges": [
    {"from": "bqnf.circulation_of_coboundary", "to": "bqnf.nonzero_circulation_obstruction"},
    {"from": "bqnf.d1_d0", "to": "bqnf.d1_d0_does_not_determine_group_sum"}
  ]
}

```

## `atlas/archive/080_simplex_normal_forms_source/dag/derivations/bqnf/counterexamples.json`

- original: `atlas/archive/080_simplex_normal_forms_source/dag/derivations/bqnf/counterexamples.json`
- sha256: `75cbf787a34a2004dca56eee52279c19defc5978bed2bf35271032a65450e6fd`
- words: 178

```json
{
  "schema": "simplex.bqnf.counterexamples.v1",
  "authority_effect": "None",
  "items": [
    {
      "id": "unfilled_cycle_weights_1_1_1",
      "role": "obstruction fixture",
      "weights": [1, 1, 1],
      "faces": [],
      "circulation": "nonzero",
      "claim": "bqnf.nonzero_circulation_obstruction",
      "fixture": "dag/derivations/bqnf/fixtures/cochain_cases.json#unfilled_cycle_nonzero_circulation"
    },
    {
      "id": "filled_triangle_weights_1_0_0",
      "role": "closure violation on a declared face",
      "weights": [1, 0, 0],
      "faces": [[0, 1, 2]],
      "face_sum": "nonzero",
      "claim": "bqnf.rust_exactness_checker",
      "fixture": "dag/derivations/bqnf/fixtures/cochain_cases.json#filled_triangle_closure_violation"
    },
    {
      "id": "balanced_weights_1_minus1_0",
      "role": "not an obstruction",
      "weights": [1, -1, 0],
      "circulation": 0,
      "why_not_used": "Zero circulation means this defect is not the nonzero-circulation fixture. The vendored theorem zero_potential_does_not_cancel_balanced_defect shows the zero potential leaves the weight-1 edge unchanged.",
      "claim": "ext.bqnf.route_examples"
    },
    {
      "id": "scalar_mean_two_histories",
      "role": "a scalar mean does not determine the updated mean",
      "history_a": {"sum": 6, "count": 2, "after_insert_9": "15/3"},
      "history_b": {"sum": 9, "count": 3, "after_insert_9": "18/4"},
      "claim": "ext.bqnf.scalar_mean_insufficiency"
    },
    {
      "id": "missing_before_image",
      "role": "refusal leaves simulator state unchanged",
      "cases": ["missing_before_image_unmatched", "missing_before_image_absent"],
      "claim": "bqnf.simulator_replay",
      "fixture": "dag/derivations/bqnf/fixtures/simulator_cases.json"
    },
    {
      "id": "nilpotence_does_not_name_the_group_sum",
      "role": "separation of d1 d0 from grouped SUM",
      "witness": "the same chained face and potential give face nilpotence, while the singleton North rows of amounts 0 and 1 give distinct group sums",
      "claim": "bqnf.d1_d0_does_not_determine_group_sum"
    }
  ]
}

```

## `atlas/archive/080_simplex_normal_forms_source/dag/derivations/bqnf/lean_signatures.json`

- original: `atlas/archive/080_simplex_normal_forms_source/dag/derivations/bqnf/lean_signatures.json`
- sha256: `8306f61d2f6855b4d3bace7ecb3e7d2b5b4c0ff9608b54804603bb804b6e6604`
- words: 313

```json
{
  "schema": "simplex.bqnf.lean_signatures.v1",
  "authority_effect": "None",
  "toolchain": "leanprover/lean4:v4.35.0",
  "replay_receipt": "dag/derivations/bqnf/receipts/lean_build.json",
  "modules": [
    {
      "module": "Atlas.Bqnf",
      "source": "lean4/SimplexNf/BqnfSlice.lean",
      "sha256": "2653882e5663d902fcd68909089c3abf7411f6e3b59288024dd70db446c4d341",
      "declarations": [
        {"name": "residual_zero_of_exact", "claim": "bqnf.repair_residual_zero", "axioms": ["propext"]},
        {"name": "circulation_of_coboundary", "claim": "bqnf.circulation_of_coboundary", "axioms": ["propext", "Quot.sound"]},
        {"name": "nonzero_circulation_rules_out_potential", "claim": "bqnf.nonzero_circulation_obstruction", "axioms": ["propext", "Quot.sound"]},
        {"name": "d1_d0_of_declared_face", "claim": "bqnf.d1_d0", "axioms": ["propext", "Quot.sound"]},
        {"name": "groupSum_append", "claim": "bqnf.sum_update_agrees_with_recompute", "axioms": "not printed; elaborated with the module"},
        {"name": "insert_agrees_with_recomputed_group_sum", "claim": "bqnf.sum_update_agrees_with_recompute", "axioms": ["propext", "Quot.sound"]},
        {"name": "d1_d0_does_not_determine_group_sum", "claim": "bqnf.d1_d0_does_not_determine_group_sum", "axioms": ["propext", "Quot.sound"]}
      ]
    },
    {
      "module": "ResearchPrograms.NormalForms.BQNF",
      "source": "lean4/SimplexNf/ExternalBqnf.lean",
      "sha256": "655384d082205acd89190bfdfffce093e7dcd41830e13b4f2a16f9f5a747790e",
      "origin": {
        "repository": "https://github.com/dbccpage/anomalon.git",
        "commit": "703dd6de38ecd1b244f19811f2957f781538e687",
        "path": "lean4/research_programs/normal_forms/BQNF.lean",
        "header": "Elaboration not observed in this edit."
      },
      "declarations": [
        {"name": "distinct_of_witnessed_difference", "claim": "ext.bqnf.witnessed_difference", "axioms": []},
        {"name": "d1_d0_cancellation", "claim": "ext.bqnf.d1_d0_cancellation", "axioms": ["propext", "Quot.sound"]},
        {"name": "repair_composition", "claim": "ext.bqnf.repair_laws", "axioms": ["propext", "Quot.sound"]},
        {"name": "repair_identity", "claim": "ext.bqnf.repair_laws", "axioms": ["propext", "Quot.sound"]},
        {"name": "repair_preserves_d1", "claim": "ext.bqnf.repair_laws", "axioms": ["propext", "Quot.sound"]},
        {"name": "exact_repair_vanishes", "claim": "ext.bqnf.repair_laws", "axioms": ["propext", "Quot.sound"]},
        {"name": "circulation_coboundary_zero", "claim": "ext.bqnf.circulation_obstruction", "axioms": ["propext", "Quot.sound"]},
        {"name": "circulation_invariant_under_repairs", "claim": "ext.bqnf.circulation_obstruction", "axioms": ["propext", "Quot.sound"]},
        {"name": "non_exact_circulation_unrepairable", "claim": "ext.bqnf.circulation_obstruction", "axioms": ["propext", "Quot.sound"]},
        {"name": "history_a_mean_initial", "claim": "ext.bqnf.scalar_mean_insufficiency", "axioms": "not printed; elaborated with the module"},
        {"name": "history_b_mean_initial", "claim": "ext.bqnf.scalar_mean_insufficiency", "axioms": "not printed; elaborated with the module"},
        {"name": "updated_means_distinct", "claim": "ext.bqnf.scalar_mean_insufficiency", "axioms": "not printed; elaborated with the module"},
        {"name": "report_insufficiency_scalar_mean", "claim": "ext.bqnf.scalar_mean_insufficiency", "axioms": ["propext", "Quot.sound"]},
        {"name": "extended_representation_separates_fibers", "claim": "ext.bqnf.sum_count_examples", "axioms": "not printed; elaborated with the module"},
        {"name": "extended_insert_sound_hist_a", "claim": "ext.bqnf.sum_count_examples", "axioms": []},
        {"name": "extended_insert_sound_hist_b", "claim": "ext.bqnf.sum_count_examples", "axioms": "not printed; elaborated with the module"},
        {"name": "extended_update_sound", "claim": "ext.bqnf.sum_count_examples", "axioms": []},
        {"name": "extended_delete_sound", "claim": "ext.bqnf.sum_count_examples", "axioms": []},
        {"name": "empty_sum_count_delete_is_refused", "claim": "ext.bqnf.sum_count_examples", "axioms": []},
        {"name": "zero_defect_preserves", "claim": "ext.bqnf.route_examples", "axioms": []},
        {"name": "exact_zero_circulation_is_not_the_zero_potential", "claim": "ext.bqnf.route_examples", "axioms": "not printed; elaborated with the module"},
        {"name": "balanced_edge_values", "claim": "ext.bqnf.route_examples", "axioms": "not printed; elaborated with the module"},
        {"name": "balanced_defect_has_zero_circulation", "claim": "ext.bqnf.route_examples", "axioms": "not printed; elaborated with the module"},
        {"name": "zero_potential_does_not_cancel_balanced_defect", "claim": "ext.bqnf.route_examples", "axioms": "not printed; elaborated with the module"},
        {"name": "obstruction_routes_to_extension", "claim": "ext.bqnf.route_examples", "axioms": ["propext"]},
        {"name": "unextended_obstruction_retains_remainder", "claim": "ext.bqnf.route_examples", "axioms": ["propext"]}
      ]
    }
  ]
}

```

## `atlas/archive/080_simplex_normal_forms_source/dag/derivations/bqnf/obligation_map.json`

- original: `atlas/archive/080_simplex_normal_forms_source/dag/derivations/bqnf/obligation_map.json`
- sha256: `8a0db76348f12ce16017f7fa70b7319b2d1ed41547623d87c97b8d26b900db3c`
- words: 108

```json
{
  "schema": "simplex.bqnf.obligation_map.v1",
  "authority_effect": "None",
  "contract_id": "nf.change.bqnf",
  "contract_path": "normal_forms/nf.change.bqnf.yaml",
  "contract_sha256": "f47e759812bcca29e7cc2aada782f8d0e76bf8774726fc744f5301cf176a8451",
  "theory_status": "proposed",
  "contract_status": "draft",
  "verification_status": "absent",
  "note": "One contract maps to several claims. A mapped claim does not discharge an obligation. Archive citations are provenance and are not edges in the derivation DAG.",
  "obligations": [
    {
      "obligation_id": "bqnf.boundary_exactness",
      "section": "6.1",
      "declared_status": "theorem_shaped",
      "claim_id": "bqnf.obligation.boundary_exactness",
      "atlas_status": "OPEN",
      "related_claims": [
        "bqnf.repair_residual_zero",
        "bqnf.circulation_of_coboundary",
        "bqnf.nonzero_circulation_obstruction",
        "bqnf.d1_d0",
        "ext.bqnf.d1_d0_cancellation",
        "ext.bqnf.circulation_obstruction"
      ],
      "discharged": false
    },
    {
      "obligation_id": "bqnf.boundary_repair_soundness",
      "section": "6.2",
      "declared_status": "theorem_shaped",
      "claim_id": "bqnf.obligation.boundary_repair_soundness",
      "atlas_status": "OPEN",
      "related_claims": [
        "bqnf.repair_residual_zero",
        "bqnf.sum_update_agrees_with_recompute",
        "bqnf.simulator_replay",
        "ext.bqnf.repair_laws",
        "ext.bqnf.sum_count_examples"
      ],
      "discharged": false
    }
  ],
  "source_disagreement": {
    "claim_id": "src.disagreement.bigquery_wording",
    "wording": "BigQuery Normal Form",
    "contract_name": "Boundary-Quotient Normal Form",
    "is_proof_dependency": false
  }
}

```

## `atlas/archive/080_simplex_normal_forms_source/dag/derivations/bqnf/fixtures/cochain_cases.json`

- original: `atlas/archive/080_simplex_normal_forms_source/dag/derivations/bqnf/fixtures/cochain_cases.json`
- sha256: `b783229178c0b746b740bf980ced640a231dbedf617ff3e578ee5607d93b946f`
- words: 170

```json
{
  "schema": "simplex.bqnf.cochain_cases.v1",
  "authority_effect": "None",
  "scope": "Finite directed graphs with one i64 weight on each edge. A face lists edge indexes oriented with its boundary. The checker decides exactness and does not read faces.",
  "cases": [
    {
      "id": "zero_defect",
      "vertices": ["a", "b"],
      "edges": [{"src": "a", "tgt": "b", "weight": 0}],
      "faces": [],
      "expect": "potential"
    },
    {
      "id": "nonzero_exact_defect",
      "vertices": ["a", "b"],
      "edges": [{"src": "a", "tgt": "b", "weight": 4}],
      "faces": [],
      "expect": "potential"
    },
    {
      "id": "unfilled_cycle_nonzero_circulation",
      "vertices": ["a", "b", "c"],
      "edges": [
        {"src": "a", "tgt": "b", "weight": 1},
        {"src": "b", "tgt": "c", "weight": 1},
        {"src": "c", "tgt": "a", "weight": 1}
      ],
      "faces": [],
      "expect": "cycle"
    },
    {
      "id": "filled_triangle_closure_violation",
      "vertices": ["a", "b", "c"],
      "edges": [
        {"src": "a", "tgt": "b", "weight": 1},
        {"src": "b", "tgt": "c", "weight": 0},
        {"src": "c", "tgt": "a", "weight": 0}
      ],
      "faces": [[0, 1, 2]],
      "expect": "cycle"
    },
    {
      "id": "disconnected_exact_components",
      "vertices": ["a", "b", "c", "d"],
      "edges": [
        {"src": "a", "tgt": "b", "weight": 2},
        {"src": "c", "tgt": "d", "weight": 5}
      ],
      "faces": [],
      "expect": "potential"
    }
  ]
}

```

## `atlas/archive/080_simplex_normal_forms_source/dag/derivations/bqnf/fixtures/simulator_cases.json`

- original: `atlas/archive/080_simplex_normal_forms_source/dag/derivations/bqnf/fixtures/simulator_cases.json`
- sha256: `f3f4a9919900b7eef202c81ae9dbcd7d6fec255e4b8ecc3c4ce36344ff74c555`
- words: 174

```json
{
  "schema": "simplex.bqnf.simulator_cases.v1",
  "authority_effect": "None",
  "scope": "One sales relation grouped by region, attributes region and amount, aggregate SUM(amount), no predicate. Amounts are integers carried as JSON numbers. This is not an exact cochain instance.",
  "boundary": {
    "relations": ["sales"],
    "attributes": ["region", "amount"],
    "predicates": [],
    "groups": ["region"],
    "aggregates": ["SUM(amount)"]
  },
  "cases": [
    {
      "id": "preserve_outside_relation",
      "initial_sales": [{"region": "North", "amount": 10}],
      "events": [
        {"op": "INSERT", "relation": "other", "new": {"region": "North", "amount": 4}}
      ]
    },
    {
      "id": "insert_matches_recompute",
      "initial_sales": [{"region": "North", "amount": 10}],
      "events": [
        {"op": "INSERT", "relation": "sales", "new": {"region": "North", "amount": 5}},
        {"op": "INSERT", "relation": "sales", "new": {"region": "South", "amount": 7}}
      ]
    },
    {
      "id": "update_matches_recompute",
      "initial_sales": [{"region": "North", "amount": 10}, {"region": "North", "amount": 3}],
      "events": [
        {
          "op": "UPDATE",
          "relation": "sales",
          "old": {"region": "North", "amount": 10},
          "new": {"region": "North", "amount": 15}
        }
      ]
    },
    {
      "id": "missing_before_image_unmatched",
      "initial_sales": [{"region": "North", "amount": 10}],
      "events": [
        {
          "op": "DELETE",
          "relation": "sales",
          "old": {"region": "North", "amount": 99}
        }
      ]
    },
    {
      "id": "missing_before_image_absent",
      "initial_sales": [{"region": "North", "amount": 10}],
      "events": [
        {"op": "DELETE", "relation": "sales"}
      ]
    }
  ]
}

```

## `atlas/archive/080_simplex_normal_forms_source/dag/derivations/bqnf/receipts/frozen_python_rust_v1.json`

- original: `atlas/archive/080_simplex_normal_forms_source/dag/derivations/bqnf/receipts/frozen_python_rust_v1.json`
- sha256: `522714db1828087dbb3fc33eaf3327ada3ea1e2f39bf9d6d026e670bc691a4e4`
- words: 67

```json
{
  "input_sha256": {
    "omega_engine/crates_rs/tests/omega_solvers/fixtures/python_normal_forms_v1.json": "18167a50d5cdea8cd24c0c7c09c88e4e6e7865baec2ff241d1b02592aed7ebfc"
  },
  "revision": "703dd6de38ecd1b244f19811f2957f781538e687",
  "repository": "https://github.com/dbccpage/anomalon.git",
  "path": "omega_engine/crates_rs/tests/omega_solvers/fixtures/python_normal_forms_v1.json",
  "bytes": 191004,
  "freeze": "python-pfp-normal-forms-and-finite-dpo-v1",
  "fixture_source_commit_field": "eb5b7d675",
  "fixture_source_commit": "eb5b7d675e20b23a0af0f374d9f37e7f92078e75",
  "cases": {
    "total": 249,
    "relational": 177,
    "relational_raw": 8,
    "dpo": 26,
    "bqnf": 16,
    "micnf": 12,
    "tsnf": 10
  },
  "tests": [
    "every_captured_case_matches",
    "empty_payloads_are_refused_not_dropped"
  ],
  "test_path": "omega_engine/crates_rs/tests/omega_solvers/normal_forms_parity.rs",
  "toolchain": "not run",
  "command": "not run; cargo test of normal_forms_parity.rs was not executed for this record",
  "result": "not_replayed",
  "replayed": "2026-11-15",
  "distinct_from": "dag/derivations/bqnf/receipts/python_simulator.json"
}

```

## `atlas/archive/080_simplex_normal_forms_source/dag/derivations/bqnf/receipts/lean_build.json`

- original: `atlas/archive/080_simplex_normal_forms_source/dag/derivations/bqnf/receipts/lean_build.json`
- sha256: `070c8c108dd2022a1fb77a05f0d51b77fc9c0e228784ce5d7dafe13a3c3e90d1`
- words: 146

```json
{
  "input_sha256": {
    "lean4/SimplexNf/ExternalBqnf.lean": "655384d082205acd89190bfdfffce093e7dcd41830e13b4f2a16f9f5a747790e",
    "lean4/SimplexNf/BqnfSlice.lean": "2653882e5663d902fcd68909089c3abf7411f6e3b59288024dd70db446c4d341",
    "lean4/SimplexNf/Axioms.lean": "44271aa4feb7e4aac750cf7cbefa6e197bb7e971f630bb4adc1dcf33654ff2bb",
    "lean4/SimplexNf.lean": "20afd352500956d1e0c2d9f7a3fdba3b756303e362d5839a9175d3b4704d2a66",
    "lean4/lakefile.toml": "b86ecfccb364241535abe3fd5146080520b0718709870c0a8fa4851acd80f5d2",
    "lean4/lean-toolchain": "ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c"
  },
  "revision": "703dd6de38ecd1b244f19811f2957f781538e687",
  "revision_role": "anomalon commit of the vendored ExternalBqnf.lean source. In-repo Lean inputs are bound by input_sha256.",
  "toolchain": "leanprover/lean4:v4.35.0 (Lean 4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Lake 5.0.0-src+eb6cafb)",
  "command": "cd lean4 && lake build",
  "result": "pass",
  "replayed": "2026-11-15",
  "sorry": 0,
  "observed": "Build completed successfully (6 jobs).",
  "header_of_vendored_source": "The copied file header still says elaboration was not observed in that edit. This receipt is the later replay of those bytes.",
  "axioms": {
    "Atlas.Bqnf.residual_zero_of_exact": ["propext"],
    "Atlas.Bqnf.circulation_of_coboundary": ["propext", "Quot.sound"],
    "Atlas.Bqnf.nonzero_circulation_rules_out_potential": ["propext", "Quot.sound"],
    "Atlas.Bqnf.d1_d0_of_declared_face": ["propext", "Quot.sound"],
    "Atlas.Bqnf.insert_agrees_with_recomputed_group_sum": ["propext", "Quot.sound"],
    "Atlas.Bqnf.d1_d0_does_not_determine_group_sum": ["propext", "Quot.sound"],
    "ResearchPrograms.NormalForms.BQNF.distinct_of_witnessed_difference": [],
    "ResearchPrograms.NormalForms.BQNF.d1_d0_cancellation": ["propext", "Quot.sound"],
    "ResearchPrograms.NormalForms.BQNF.repair_composition": ["propext", "Quot.sound"],
    "ResearchPrograms.NormalForms.BQNF.repair_identity": ["propext", "Quot.sound"],
    "ResearchPrograms.NormalForms.BQNF.repair_preserves_d1": ["propext", "Quot.sound"],
    "ResearchPrograms.NormalForms.BQNF.exact_repair_vanishes": ["propext", "Quot.sound"],
    "ResearchPrograms.NormalForms.BQNF.circulation_coboundary_zero": ["propext", "Quot.sound"],
    "ResearchPrograms.NormalForms.BQNF.circulation_invariant_under_repairs": ["propext", "Quot.sound"],
    "ResearchPrograms.NormalForms.BQNF.non_exact_circulation_unrepairable": ["propext", "Quot.sound"],
    "ResearchPrograms.NormalForms.BQNF.report_insufficiency_scalar_mean": ["propext", "Quot.sound"],
    "ResearchPrograms.NormalForms.BQNF.extended_insert_sound_hist_a": [],
    "ResearchPrograms.NormalForms.BQNF.extended_update_sound": [],
    "ResearchPrograms.NormalForms.BQNF.extended_delete_sound": [],
    "ResearchPrograms.NormalForms.BQNF.empty_sum_count_delete_is_refused": [],
    "ResearchPrograms.NormalForms.BQNF.zero_defect_preserves": [],
    "ResearchPrograms.NormalForms.BQNF.obstruction_routes_to_extension": ["propext"],
    "ResearchPrograms.NormalForms.BQNF.unextended_obstruction_retains_remainder": ["propext"]
  }
}

```

## `atlas/archive/080_simplex_normal_forms_source/dag/derivations/bqnf/receipts/python_simulator.json`

- original: `atlas/archive/080_simplex_normal_forms_source/dag/derivations/bqnf/receipts/python_simulator.json`
- sha256: `a8ef8b746754dabb2bec34d30b9b018dfc9a51195db77c64238b2793ba874f92`
- words: 72

```json
{
  "input_sha256": {
    "code/python/replay_bqnf.py": "ef60ceb96001ec4c9917972ca267375b5e7b432af96d4c4ee9ce02fa84865dd9",
    "dag/derivations/bqnf/fixtures/simulator_cases.json": "f3f4a9919900b7eef202c81ae9dbcd7d6fec255e4b8ecc3c4ce36344ff74c555"
  },
  "revision": "content-addressed",
  "revision_role": "The adapter and fixture are bound by input_sha256. This receipt is not the frozen Python-to-Rust comparison.",
  "toolchain": "Python 3.12.10",
  "command": "python -m pytest code/python/test_replay_bqnf.py -q",
  "result": "not_replayed",
  "replayed": "2026-11-15",
  "observed": "Not replayed after web/app.py left the tree. The 2026-11-15 run recorded 3 passed.",
  "implementation": "web.app.simulate_bqnf_stream with use_cochain=False",
  "comparison": "independent integer multiset SUM and COUNT over the initial rows and events"
}

```

## `atlas/archive/080_simplex_normal_forms_source/dag/derivations/bqnf/receipts/rust_checker.json`

- original: `atlas/archive/080_simplex_normal_forms_source/dag/derivations/bqnf/receipts/rust_checker.json`
- sha256: `54927a9decb69a67e5572406c2013b386990eb7133c25634b4d9a1232db10b8d`
- words: 61

```json
{
  "input_sha256": {
    "code/rust/src/lib.rs": "eb040fbeb40ebbb1f8caaf7ae1965dadaacc1cd9f3a80acf1d612d3594fe0f16",
    "code/rust/tests/bqnf_checker.rs": "852b8352ee5ce76680213da64d90d85a2fe3d878f2fbf4ac594dc548bad0fdf6",
    "dag/derivations/bqnf/fixtures/cochain_cases.json": "b783229178c0b746b740bf980ced640a231dbedf617ff3e578ee5607d93b946f"
  },
  "revision": "content-addressed",
  "revision_role": "The checker and fixtures are bound by input_sha256. This receipt does not name a Simplex commit that contains itself.",
  "toolchain": "rustc 1.99.0 (b940084d7 2026-09-28); cargo 1.99.0 (5f94df478 2026-08-27)",
  "command": "cd code/rust && cargo test --test bqnf_checker",
  "result": "pass",
  "replayed": "2026-11-15",
  "observed": "7 passed; 0 failed; 0 ignored"
}

```

## `atlas/archive/080_simplex_normal_forms_source/dag/derivations/corpus/01-classical/nodes.json`

- original: `atlas/archive/080_simplex_normal_forms_source/dag/derivations/corpus/01-classical/nodes.json`
- sha256: `a910e8abdc73b4129304c90f2a99db96a1ac45c02c77387e20f890821e6b2d3a`
- words: 2072

```json
{
  "slice": "01-classical",
  "nodes": [
    {
      "id": "obl.1nf.set_semantics_and_domain_admissibility",
      "statement": "The contract nf.classical.1nf declares this obligation 1nf.set_semantics_and_domain_admissibility with status theorem_shaped. A 1NF relvar is a set of tuples over the declared scalar domains, with identity given by a candidate key. Domain scalarity is the schema's operator declaration.",
      "assumptions": [
        "the obligation text is the declaration in the contract file"
      ],
      "scope": "nf.classical.1nf as declared. Atlas status stays OPEN.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "theorem_shaped",
      "archive_refs": [
        "atlas/archive/02-classical-relational-normal-forms.md"
      ],
      "sources": [
        "normal_forms/nf.classical.1nf.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.1nf.yaml",
          "sha256": "69eb5a893fac9cc95b4a775e4977df6a3cba3e7083052187102ac040c2a1a170"
        }
      ],
      "notes": "The declaration does not discharge the obligation. definition.chain implied_by 2NF, 3NF, EKNF, BCNF, 4NF, ETNF, 5NF, 6NF. That is a declared chain, not a depends_on edge.",
      "contract": {
        "id": "nf.classical.1nf",
        "path": "normal_forms/nf.classical.1nf.yaml",
        "obligation_id": "1nf.set_semantics_and_domain_admissibility",
        "section": null,
        "declared_status": "theorem_shaped",
        "theory_status": "established",
        "contract_status": "active",
        "verification_status": "absent"
      }
    },
    {
      "id": "obl.2nf.partial_dependency_elimination",
      "statement": "The contract nf.classical.2nf declares this obligation 2nf.partial_dependency_elimination with status theorem_shaped. Membership is first normal form plus the absence of a non-prime attribute that depends on a proper subset of a candidate key. The Heath split on that dependency is lossless.",
      "assumptions": [
        "the obligation text is the declaration in the contract file"
      ],
      "scope": "nf.classical.2nf as declared. Atlas status stays OPEN.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "theorem_shaped",
      "archive_refs": [
        "atlas/archive/02-classical-relational-normal-forms.md"
      ],
      "sources": [
        "normal_forms/nf.classical.2nf.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.2nf.yaml",
          "sha256": "14645ca2ef5a5fc70befd0736c15ffffa5ecf25c467545bde2097665dc8a8c93"
        }
      ],
      "notes": "The declaration does not discharge the obligation. definition.chain requires 1NF and implied_by 3NF, EKNF, BCNF, 4NF, ETNF, 5NF, 6NF. That is a declared chain, not a depends_on edge.",
      "contract": {
        "id": "nf.classical.2nf",
        "path": "normal_forms/nf.classical.2nf.yaml",
        "obligation_id": "2nf.partial_dependency_elimination",
        "section": null,
        "declared_status": "theorem_shaped",
        "theory_status": "established",
        "contract_status": "active",
        "verification_status": "absent"
      }
    },
    {
      "id": "obl.3nf.zaniolo_membership",
      "statement": "The contract nf.classical.3nf declares this obligation 3nf.zaniolo_membership with status theorem_shaped. Under functional dependencies, Codd's transitive-dependence condition and Zaniolo's superkey-or-prime condition define the same schemas. The Lean checker is_3nf_compliant implements the second condition on a caller-supplied list of non-trivial dependencies.",
      "assumptions": [
        "the obligation text is the declaration in the contract file"
      ],
      "scope": "nf.classical.3nf as declared. Atlas status stays OPEN.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "theorem_shaped",
      "archive_refs": [
        "atlas/archive/02-classical-relational-normal-forms.md"
      ],
      "sources": [
        "normal_forms/nf.classical.3nf.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.3nf.yaml",
          "sha256": "ac77c49bb812ab75af1a64b3a1bba7ef9af41055ac2ccd2c0212a188040be866"
        }
      ],
      "notes": "The declaration does not discharge the obligation. definition.chain requires 1NF, 2NF and implied_by EKNF, BCNF, 4NF, ETNF, 5NF, 6NF. That is a declared chain, not a depends_on edge. identity.verification_status is executable and stays on contract.verification_status. It does not discharge the obligation. A checker or theorem named inside the declared text is not a lean_theorems entry and does not discharge the obligation.",
      "contract": {
        "id": "nf.classical.3nf",
        "path": "normal_forms/nf.classical.3nf.yaml",
        "obligation_id": "3nf.zaniolo_membership",
        "section": null,
        "declared_status": "theorem_shaped",
        "theory_status": "established",
        "contract_status": "active",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.4nf.fagin_multivalued_dependency_theorem",
      "statement": "The contract nf.classical.4nf declares this obligation 4nf.fagin_multivalued_dependency_theorem with status theorem_shaped. Every non-trivial multivalued dependency has a superkey determinant. The Fagin split on a violating multivalued dependency is lossless.",
      "assumptions": [
        "the obligation text is the declaration in the contract file"
      ],
      "scope": "nf.classical.4nf as declared. Atlas status stays OPEN.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "theorem_shaped",
      "archive_refs": [
        "atlas/archive/02-classical-relational-normal-forms.md"
      ],
      "sources": [
        "normal_forms/nf.classical.4nf.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.4nf.yaml",
          "sha256": "6a8c48bbc0fc838860a6c4e0f5414a29650f6adbcb0e57dd4f3221bf60ce5496"
        }
      ],
      "notes": "The declaration does not discharge the obligation. definition.chain requires BCNF and implied_by ETNF, 5NF, 6NF. That is a declared chain, not a depends_on edge.",
      "contract": {
        "id": "nf.classical.4nf",
        "path": "normal_forms/nf.classical.4nf.yaml",
        "obligation_id": "4nf.fagin_multivalued_dependency_theorem",
        "section": null,
        "declared_status": "theorem_shaped",
        "theory_status": "established",
        "contract_status": "active",
        "verification_status": "absent"
      }
    },
    {
      "id": "obl.5nf.fagin_project_join_theorem",
      "statement": "The contract nf.classical.5nf declares this obligation 5nf.fagin_project_join_theorem with status theorem_shaped. Fifth normal form means every non-trivial join dependency implied by the constraints is logically implied by the candidate keys. The superkey component screen defines SKNF and is strictly weaker than 5NF. Constraints that are not join dependencies remain the subject of domain-key normal form.",
      "assumptions": [
        "the obligation text is the declaration in the contract file"
      ],
      "scope": "nf.classical.5nf as declared. Atlas status stays OPEN.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "theorem_shaped",
      "archive_refs": [
        "atlas/archive/02-classical-relational-normal-forms.md"
      ],
      "sources": [
        "normal_forms/nf.classical.5nf.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.5nf.yaml",
          "sha256": "4228db4a7081412018f5d1048afa6e5973d31643d0a8ba732d4c842a10c3764f"
        }
      ],
      "notes": "The declaration does not discharge the obligation. definition.chain requires SKNF, RFNF, ETNF, 4NF, BCNF and implied_by 6NF. That is a declared chain, not a depends_on edge.",
      "contract": {
        "id": "nf.classical.5nf",
        "path": "normal_forms/nf.classical.5nf.yaml",
        "obligation_id": "5nf.fagin_project_join_theorem",
        "section": null,
        "declared_status": "theorem_shaped",
        "theory_status": "established",
        "contract_status": "active",
        "verification_status": "absent"
      }
    },
    {
      "id": "obl.6nf.trivial_jd_characterization",
      "statement": "The contract nf.classical.6nf declares this obligation 6nf.trivial_jd_characterization with status theorem_shaped. A relvar is in sixth normal form when every join dependency it satisfies is trivial.",
      "assumptions": [
        "the obligation text is the declaration in the contract file"
      ],
      "scope": "nf.classical.6nf as declared. Atlas status stays OPEN.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "theorem_shaped",
      "archive_refs": [
        "atlas/archive/02-classical-relational-normal-forms.md"
      ],
      "sources": [
        "normal_forms/nf.classical.6nf.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.6nf.yaml",
          "sha256": "b2b99b3891e0cd9363fddc4a7e7e23c9403f3f88478a1e6cf5cd856160ee62d8"
        }
      ],
      "notes": "The declaration does not discharge the obligation. definition.chain requires 5NF and implied_by an empty list. That is a declared chain, not a depends_on edge. identity.verification_status is executable and stays on contract.verification_status. It does not discharge the obligation.",
      "contract": {
        "id": "nf.classical.6nf",
        "path": "normal_forms/nf.classical.6nf.yaml",
        "obligation_id": "6nf.trivial_jd_characterization",
        "section": null,
        "declared_status": "theorem_shaped",
        "theory_status": "established",
        "contract_status": "active",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.bcnf.functional_dependency_superkey_condition",
      "statement": "The contract nf.classical.bcnf declares this obligation bcnf.functional_dependency_superkey_condition with status theorem_shaped. Every non-trivial functional dependency has a superkey determinant. The Lean theorem bcnf_implies_3nf shows that a list passing the Boyce-Codd checker also passes the third-normal-form checker. Dependency preservation across a decomposition is a separate obligation and can fail.",
      "assumptions": [
        "the obligation text is the declaration in the contract file"
      ],
      "scope": "nf.classical.bcnf as declared. Atlas status stays OPEN.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "theorem_shaped",
      "archive_refs": [
        "atlas/archive/02-classical-relational-normal-forms.md"
      ],
      "sources": [
        "normal_forms/nf.classical.bcnf.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.bcnf.yaml",
          "sha256": "21af08d54b5ffbfe8cc133d3b5c77cc449a1a5fbb0bdf11297b9f258459d9912"
        }
      ],
      "notes": "The declaration does not discharge the obligation. definition.chain requires 1NF, 2NF, 3NF, EKNF and implied_by 4NF, ETNF, 5NF, 6NF. That is a declared chain, not a depends_on edge. A checker or theorem named inside the declared text is not a lean_theorems entry and does not discharge the obligation.",
      "contract": {
        "id": "nf.classical.bcnf",
        "path": "normal_forms/nf.classical.bcnf.yaml",
        "obligation_id": "bcnf.functional_dependency_superkey_condition",
        "section": null,
        "declared_status": "theorem_shaped",
        "theory_status": "established",
        "contract_status": "active",
        "verification_status": "absent"
      }
    },
    {
      "id": "obl.dknf.fagin_ultimate_normal_form",
      "statement": "The contract nf.classical.dknf declares this obligation dknf.fagin_ultimate_normal_form with status theorem_shaped. Fagin's theorem: a schema in which every constraint follows from domains and keys has no insertion or deletion anomaly expressible by those constraints. Membership for an arbitrary constraint language is not a decision procedure. The source table's enclosure phrase names this consequence relation, not an algorithm that always produces the form.",
      "assumptions": [
        "the obligation text is the declaration in the contract file"
      ],
      "scope": "nf.classical.dknf as declared. Atlas status stays OPEN.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "theorem_shaped",
      "archive_refs": [
        "atlas/archive/02-classical-relational-normal-forms.md"
      ],
      "sources": [
        "normal_forms/nf.classical.dknf.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.dknf.yaml",
          "sha256": "d64ff4d2511da923a7803046d0b178d0884ad8eb249c8c24988536ad2d53b55e"
        }
      ],
      "notes": "The declaration does not discharge the obligation. definition.chain has no requires and no implied_by. Its keys (implies_when_join_dependencies_are_constraints, does_not_imply, not_implied_by) are not a depends_on edge.",
      "contract": {
        "id": "nf.classical.dknf",
        "path": "normal_forms/nf.classical.dknf.yaml",
        "obligation_id": "dknf.fagin_ultimate_normal_form",
        "section": null,
        "declared_status": "theorem_shaped",
        "theory_status": "established",
        "contract_status": "active",
        "verification_status": "absent"
      }
    },
    {
      "id": "obl.eknf.subsumption_of_3nf",
      "statement": "The contract nf.classical.eknf declares this obligation eknf.subsumption_of_3nf with status theorem_shaped. Every relvar in EKNF is in 3NF, and every relvar in BCNF is in EKNF",
      "assumptions": [
        "the obligation text is the declaration in the contract file"
      ],
      "scope": "nf.classical.eknf as declared. Atlas status stays OPEN.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "theorem_shaped",
      "archive_refs": [
        "atlas/archive/02-classical-relational-normal-forms.md"
      ],
      "sources": [
        "normal_forms/nf.classical.eknf.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.eknf.yaml",
          "sha256": "36500f1d58decebb533532a94ed87abafdc756830b7e128b1cb3fac4e6dad808"
        }
      ],
      "notes": "The declaration does not discharge the obligation. definition.chain requires 3NF and implied_by BCNF, 4NF, ETNF, 5NF, 6NF, with strict_gap_below BCNF and strict_gap_above 3NF. That is a declared chain, not a depends_on edge.",
      "contract": {
        "id": "nf.classical.eknf",
        "path": "normal_forms/nf.classical.eknf.yaml",
        "obligation_id": "eknf.subsumption_of_3nf",
        "section": null,
        "declared_status": "theorem_shaped",
        "theory_status": "established",
        "contract_status": "draft",
        "verification_status": "absent"
      }
    },
    {
      "id": "obl.etnf.between_4nf_and_5nf",
      "statement": "The contract nf.classical.etnf declares this obligation etnf.between_4nf_and_5nf with status theorem_shaped. For functional and join dependencies, essential tuple normal form holds exactly when every implied non-trivial join dependency has at least one superkey component. Fifth normal form implies this form, and this form implies fourth normal form. Both inclusions are strict in the literature. This tree does not prove those inclusions.",
      "assumptions": [
        "the obligation text is the declaration in the contract file"
      ],
      "scope": "nf.classical.etnf as declared. Atlas status stays OPEN.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "theorem_shaped",
      "archive_refs": [
        "atlas/archive/02-classical-relational-normal-forms.md"
      ],
      "sources": [
        "normal_forms/nf.classical.etnf.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.etnf.yaml",
          "sha256": "4f781fac968f2da49961ac589470adddf68b3b5bbc64aa78b789fbb58ea06609"
        }
      ],
      "notes": "The declaration does not discharge the obligation. definition.chain requires 4NF, BCNF and implied_by RFNF, SKNF, 5NF, 6NF, with strict_gap_below 5NF and strict_gap_above 4NF. That is a declared chain, not a depends_on edge.",
      "contract": {
        "id": "nf.classical.etnf",
        "path": "normal_forms/nf.classical.etnf.yaml",
        "obligation_id": "etnf.between_4nf_and_5nf",
        "section": null,
        "declared_status": "theorem_shaped",
        "theory_status": "established",
        "contract_status": "active",
        "verification_status": "absent"
      }
    },
    {
      "id": "obl.nf2.nest_unnest_algebraic_isomorphism",
      "statement": "The contract nf.classical.nf2 declares this obligation nf2.nest_unnest_algebraic_isomorphism with status theorem_shaped. On partitioned normal form, nest and unnest are inverse. Outside that class, unnest need not be inverted by nest.",
      "assumptions": [
        "the obligation text is the declaration in the contract file"
      ],
      "scope": "nf.classical.nf2 as declared. Atlas status stays OPEN.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "theorem_shaped",
      "archive_refs": [
        "atlas/archive/02-classical-relational-normal-forms.md"
      ],
      "sources": [
        "normal_forms/nf.classical.nf2.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.nf2.yaml",
          "sha256": "841ed95a49d2038f0f1c2d0420e4545b6a9a2a57c37acbbd91fa2862a124ba4b"
        }
      ],
      "notes": "The declaration does not discharge the obligation. definition.chain has no requires and no implied_by. Its keys (orthogonal_to) are not a depends_on edge.",
      "contract": {
        "id": "nf.classical.nf2",
        "path": "normal_forms/nf.classical.nf2.yaml",
        "obligation_id": "nf2.nest_unnest_algebraic_isomorphism",
        "section": null,
        "declared_status": "theorem_shaped",
        "theory_status": "proposed",
        "contract_status": "draft",
        "verification_status": "absent"
      }
    },
    {
      "id": "src.classical.etnf_inclusion_verb",
      "statement": "wiki/nf.classical.etnf.md embeds obligation etnf.between_4nf_and_5nf ending with this tree does not support those inclusions. normal_forms/nf.classical.etnf.yaml ends the same obligation with this tree does not prove those inclusions. The two sources disagree on that verb. Neither sentence discharges the obligation.",
      "assumptions": [
        "both texts are quoted from the pinned files"
      ],
      "scope": "Wording of one embedded obligation. No theorem or test is claimed.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/02-classical-relational-normal-forms.md"
      ],
      "sources": [
        "normal_forms/nf.classical.etnf.yaml",
        "wiki/nf.classical.etnf.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.etnf.yaml",
          "sha256": "4f781fac968f2da49961ac589470adddf68b3b5bbc64aa78b789fbb58ea06609"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.classical.etnf.md",
          "sha256": "e747d082f56d5cca89c3159cbf9d282f38bf1d6a4889ca2fa6317aa96f559a0f"
        }
      ],
      "notes": "The wiki embed is not the contract text. This disagreement does not discharge obl.etnf.between_4nf_and_5nf and is not a depends_on edge."
    },
    {
      "id": "src.classical.wiki_native_implemented",
      "statement": "Ten wiki deep-dives set Evidential Grade to NATIVE IMPLEMENTED and say the form was Verified in a tests/normal_forms Python file: test_tranche3_advanced_relational_nfs.py for 0nf, 1nf, 2nf, 3nf, 6nf, bcnf, dknf, and eknf; test_relational_confluence_and_4nf_mvd.py for 4nf; test_pjnf_5nf_join_dependency_chase.py for 5nf; and test_normal_forms.py as a second cite on 1nf. Those paths are not in this checkout. YAML verification_status is executable for nf.classical.0nf, nf.classical.3nf, and nf.classical.6nf, and absent for nf.classical.1nf, nf.classical.2nf, nf.classical.4nf, nf.classical.5nf, nf.classical.bcnf, nf.classical.dknf, and nf.classical.eknf. The wiki grade is not the contract verification_status.",
      "assumptions": [
        "both texts are quoted from the pinned files"
      ],
      "scope": "Verification label only. The cited tests/normal_forms paths are not files in this checkout. No theorem or test is claimed.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/02-classical-relational-normal-forms.md"
      ],
      "sources": [
        "wiki/nf.classical.0nf.md",
        "normal_forms/nf.classical.0nf.yaml",
        "wiki/nf.classical.1nf.md",
        "normal_forms/nf.classical.1nf.yaml",
        "wiki/nf.classical.2nf.md",
        "normal_forms/nf.classical.2nf.yaml",
        "wiki/nf.classical.3nf.md",
        "normal_forms/nf.classical.3nf.yaml",
        "wiki/nf.classical.4nf.md",
        "normal_forms/nf.classical.4nf.yaml",
        "wiki/nf.classical.5nf.md",
        "normal_forms/nf.classical.5nf.yaml",
        "wiki/nf.classical.6nf.md",
        "normal_forms/nf.classical.6nf.yaml",
        "wiki/nf.classical.bcnf.md",
        "normal_forms/nf.classical.bcnf.yaml",
        "wiki/nf.classical.dknf.md",
        "normal_forms/nf.classical.dknf.yaml",
        "wiki/nf.classical.eknf.md",
        "normal_forms/nf.classical.eknf.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.classical.0nf.md",
          "sha256": "0a6c18f1d15426ebf4965561594fe487bd2d36e1602e259902d1dd5dde5b558f"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.0nf.yaml",
          "sha256": "102a6c8f157d59a0e93bf7e585954c29f401778a9fba313d2d0c164bb7f2ba0e"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.classical.1nf.md",
          "sha256": "8f20fa4d9153d48031b3dcaed3561af15050afa98e5af0d906c31dc56b4d0476"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.1nf.yaml",
          "sha256": "69eb5a893fac9cc95b4a775e4977df6a3cba3e7083052187102ac040c2a1a170"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.classical.2nf.md",
          "sha256": "072970580b84e922e24c56e08e80a643495244cc4119477cc26cc7dfa360e9d1"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.2nf.yaml",
          "sha256": "14645ca2ef5a5fc70befd0736c15ffffa5ecf25c467545bde2097665dc8a8c93"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.classical.3nf.md",
          "sha256": "b645ef2f89b432d61fb950989cd7a39772bddfcaed5061abf59496ff3cdc9cff"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.3nf.yaml",
          "sha256": "ac77c49bb812ab75af1a64b3a1bba7ef9af41055ac2ccd2c0212a188040be866"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.classical.4nf.md",
          "sha256": "8ed97a8d3f3c1cd26b9ec61148337802c00757ea17f61bdbd14b5c44ce630c65"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.4nf.yaml",
          "sha256": "6a8c48bbc0fc838860a6c4e0f5414a29650f6adbcb0e57dd4f3221bf60ce5496"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.classical.5nf.md",
          "sha256": "a08ee3ffb4cbc00b7327c56d26f9de0bebd30a7135417e77c898385cc02cdcaf"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.5nf.yaml",
          "sha256": "4228db4a7081412018f5d1048afa6e5973d31643d0a8ba732d4c842a10c3764f"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.classical.6nf.md",
          "sha256": "7d313361cc14482ffd2f50b76c83d04a03e63d22b50c1274d76689830814c70a"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.6nf.yaml",
          "sha256": "b2b99b3891e0cd9363fddc4a7e7e23c9403f3f88478a1e6cf5cd856160ee62d8"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.classical.bcnf.md",
          "sha256": "bb9041c29b2c7a723deba41b535d3b6cc7ce5deabd1769e7a0713b31caddd6cf"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.bcnf.yaml",
          "sha256": "21af08d54b5ffbfe8cc133d3b5c77cc449a1a5fbb0bdf11297b9f258459d9912"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.classical.dknf.md",
          "sha256": "65b755849b2f4e5d60ba486a6a61e23776001401a91f9e8e46bd071881e2b6b9"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.dknf.yaml",
          "sha256": "d64ff4d2511da923a7803046d0b178d0884ad8eb249c8c24988536ad2d53b55e"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.classical.eknf.md",
          "sha256": "2c89c492b81843eacaccf788cb03d45374da6fa335b87a543b44749b6cd20018"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.eknf.yaml",
          "sha256": "36500f1d58decebb533532a94ed87abafdc756830b7e128b1cb3fac4e6dad808"
        }
      ],
      "notes": "A wiki grade does not discharge any classical obligation and is not a depends_on edge. executable stays on contract.verification_status."
    }
  ]
}

```

## `atlas/archive/080_simplex_normal_forms_source/dag/derivations/corpus/02-change/nodes.json`

- original: `atlas/archive/080_simplex_normal_forms_source/dag/derivations/corpus/02-change/nodes.json`
- sha256: `99dab92aa08b23c0e1aef21428d8cb3ad111bccc7dae9ee178edcdf5527543da`
- words: 1698

```json
{
  "slice": "02-change",
  "nodes": [
    {
      "id": "obl.gbqnf.stokes_nilpotence_identity",
      "statement": "The contract declares obligation gbqnf.stokes_nilpotence_identity with status upstream_theorem and section lean4/Derivation/BoundaryCancellation.lean.",
      "assumptions": [
        "the obligation text is the declaration in the contract file"
      ],
      "scope": "nf.coda.gbqnf as declared. upstream_theorem is the contract label for this obligation, not an elaborated proof in this repository.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "upstream_theorem",
      "archive_refs": [
        "atlas/archive/03-change-boundary-quotient-and-evidence.md"
      ],
      "sources": [
        "normal_forms/nf.coda.gbqnf.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.coda.gbqnf.yaml",
          "sha256": "5e7ce89c5733dff420b8e5e0cd228c3343a063f92e00877de07277ca8ee9d725"
        }
      ],
      "notes": "Mapped slice claims do not discharge this obligation. A declared chain is not a depends_on edge. The contract ref is 19L57G1. That ref is not an edge. Contract verification_status executable does not close this row.",
      "contract": {
        "id": "nf.coda.gbqnf",
        "path": "normal_forms/nf.coda.gbqnf.yaml",
        "obligation_id": "gbqnf.stokes_nilpotence_identity",
        "section": "lean4/Derivation/BoundaryCancellation.lean",
        "declared_status": "upstream_theorem",
        "theory_status": "established",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.gbqnf.coboundary_repair_soundness",
      "statement": "The contract declares obligation gbqnf.coboundary_repair_soundness with status upstream_theorem. An exact defect (omega = d0 alpha) preserves target state invariants under incremental repair.",
      "assumptions": [
        "the obligation text is the declaration in the contract file"
      ],
      "scope": "nf.coda.gbqnf as declared. The second sentence is the contract statement, whitespace collapsed. It is not a checked repair theorem in this repository.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "upstream_theorem",
      "archive_refs": [
        "atlas/archive/03-change-boundary-quotient-and-evidence.md"
      ],
      "sources": [
        "normal_forms/nf.coda.gbqnf.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.coda.gbqnf.yaml",
          "sha256": "5e7ce89c5733dff420b8e5e0cd228c3343a063f92e00877de07277ca8ee9d725"
        }
      ],
      "notes": "Mapped slice claims do not discharge this obligation. A declared chain is not a depends_on edge. The contract gives no section. The contract ref is coda_all_universe/mssn_sn_tower/lean/normal_forms_core.lean. That ref is not an edge. Contract verification_status executable does not close this row.",
      "contract": {
        "id": "nf.coda.gbqnf",
        "path": "normal_forms/nf.coda.gbqnf.yaml",
        "obligation_id": "gbqnf.coboundary_repair_soundness",
        "section": null,
        "declared_status": "upstream_theorem",
        "theory_status": "established",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.mssn.bqnf.nilpotence",
      "statement": "The contract declares obligation mssn.bqnf.nilpotence with status theorem_shaped and section 13.3 (the explicitly declared triangle face).",
      "assumptions": [
        "the obligation text is the declaration in the contract file"
      ],
      "scope": "nf.mssn.bqnf as declared. The pinned carrier in the contract is 4 vertices, 5 edges, and 1 face. This row does not adopt a nilpotence proof.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "theorem_shaped",
      "archive_refs": [
        "atlas/archive/03-change-boundary-quotient-and-evidence.md"
      ],
      "sources": [
        "normal_forms/nf.mssn.bqnf.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.mssn.bqnf.yaml",
          "sha256": "a3554aac51ac5dbe621b63f754561a6dfe519b671e153309d72156f4e7748f1e"
        }
      ],
      "notes": "Mapped slice claims do not discharge this obligation. A declared chain is not a depends_on edge. The contract ref is omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/000_pre_genesis_to_mssn/paper.md. That ref is not an edge. The invariant writes d1 . d0 == 0 and a validation criterion writes d1 . d2 == 0. This row does not choose between those readings. Contract verification_status executable does not close this row.",
      "contract": {
        "id": "nf.mssn.bqnf",
        "path": "normal_forms/nf.mssn.bqnf.yaml",
        "obligation_id": "mssn.bqnf.nilpotence",
        "section": "13.3 (the explicitly declared triangle face)",
        "declared_status": "theorem_shaped",
        "theory_status": "proposed",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.mssn.bqnf.exactness_solvability",
      "statement": "The contract declares obligation mssn.bqnf.exactness_solvability with status theorem_shaped and section 13 (finite examples; general exact-solver obligations remain separate).",
      "assumptions": [
        "the obligation text is the declaration in the contract file"
      ],
      "scope": "nf.mssn.bqnf as declared. The section text keeps general exact-solver obligations separate from the finite examples. This row does not solve exactness.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "theorem_shaped",
      "archive_refs": [
        "atlas/archive/03-change-boundary-quotient-and-evidence.md"
      ],
      "sources": [
        "normal_forms/nf.mssn.bqnf.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.mssn.bqnf.yaml",
          "sha256": "a3554aac51ac5dbe621b63f754561a6dfe519b671e153309d72156f4e7748f1e"
        }
      ],
      "notes": "Mapped slice claims do not discharge this obligation. A declared chain is not a depends_on edge. The contract ref is omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/000_pre_genesis_to_mssn/paper.md. That ref is not an edge. Contract verification_status executable does not close this row.",
      "contract": {
        "id": "nf.mssn.bqnf",
        "path": "normal_forms/nf.mssn.bqnf.yaml",
        "obligation_id": "mssn.bqnf.exactness_solvability",
        "section": "13 (finite examples; general exact-solver obligations remain separate)",
        "declared_status": "theorem_shaped",
        "theory_status": "proposed",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.mssn.bqnf.receipt_unverified_firewall",
      "statement": "The contract declares obligation mssn.bqnf.receipt_unverified_firewall with status theorem_shaped and section Source and wire boundaries.",
      "assumptions": [
        "the obligation text is the declaration in the contract file"
      ],
      "scope": "nf.mssn.bqnf as declared. This row tracks the declared firewall obligation. It does not certify a receipt.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "theorem_shaped",
      "archive_refs": [
        "atlas/archive/03-change-boundary-quotient-and-evidence.md"
      ],
      "sources": [
        "normal_forms/nf.mssn.bqnf.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.mssn.bqnf.yaml",
          "sha256": "a3554aac51ac5dbe621b63f754561a6dfe519b671e153309d72156f4e7748f1e"
        }
      ],
      "notes": "Mapped slice claims do not discharge this obligation. A declared chain is not a depends_on edge. The contract ref is ow/omega_engine_pfp_v0.2/grammar/README.md. That ref is not an edge. Contract verification_status executable does not close this row.",
      "contract": {
        "id": "nf.mssn.bqnf",
        "path": "normal_forms/nf.mssn.bqnf.yaml",
        "obligation_id": "mssn.bqnf.receipt_unverified_firewall",
        "section": "Source and wire boundaries",
        "declared_status": "theorem_shaped",
        "theory_status": "proposed",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "src.change.wiki_nonclaim_wording",
      "statement": "Wiki pages label an embedded block as the canonical YAML, but five sentences differ from the contract files. nf.change.bqnf says does not prove transport of compiled shapes and does not guarantee global multi-master replica consistency; the wiki says does not support transport and does not ensure under declared assumptions global multi-master replica consistency. nf.coda.gbqnf, nf.mssn.bqnf, and nf.evidence.cdc say does not guarantee where the wiki says does not ensure under declared assumptions. nf.change.bqnf_fermion_sign says exactness are proved; the wiki says exactness are supported. The embedded copies of nf.change.rational_quotient and nf.change.sign_switching match the contract files.",
      "assumptions": [
        "the compared sentences are the non_claims or withdrawal lines in the pinned contract files and in the wiki canonical YAML blocks"
      ],
      "scope": "Those sentences only. Not a proof dependency and not a discharge of any obligation.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/03-change-boundary-quotient-and-evidence.md"
      ],
      "sources": [
        "normal_forms/nf.change.bqnf.yaml",
        "wiki/nf.change.bqnf.md",
        "normal_forms/nf.coda.gbqnf.yaml",
        "wiki/nf.coda.gbqnf.md",
        "normal_forms/nf.mssn.bqnf.yaml",
        "wiki/nf.mssn.bqnf.md",
        "normal_forms/nf.evidence.cdc.yaml",
        "wiki/nf.evidence.cdc.md",
        "normal_forms/nf.change.bqnf_fermion_sign.yaml",
        "wiki/nf.change.bqnf_fermion_sign.md",
        "normal_forms/nf.change.rational_quotient.yaml",
        "wiki/nf.change.rational_quotient.md",
        "normal_forms/nf.change.sign_switching.yaml",
        "wiki/nf.change.sign_switching.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.change.bqnf.yaml",
          "sha256": "f47e759812bcca29e7cc2aada782f8d0e76bf8774726fc744f5301cf176a8451"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.change.bqnf.md",
          "sha256": "d89510ffeccfc99fa72a8d6cf45fb2f290ff974fde45192e30c7daaf886b4f83"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.coda.gbqnf.yaml",
          "sha256": "5e7ce89c5733dff420b8e5e0cd228c3343a063f92e00877de07277ca8ee9d725"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.coda.gbqnf.md",
          "sha256": "be863c741e039e1182d013f3059b042ff21328e3db7162b17274996986c2bbc5"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.mssn.bqnf.yaml",
          "sha256": "a3554aac51ac5dbe621b63f754561a6dfe519b671e153309d72156f4e7748f1e"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.mssn.bqnf.md",
          "sha256": "1152af953aafedbebab551fc4228689ac98c66afd71315246c30a78e7a76c682"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.evidence.cdc.yaml",
          "sha256": "908a93af16ff63b8027c52b6e169fc6b358939371f758768ed6c915a5c6b2bb7"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.evidence.cdc.md",
          "sha256": "cbf73bf1b59f6798bc9b226e07bf71014fa40bdbb447231ad993ea4070aaa727"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.change.bqnf_fermion_sign.yaml",
          "sha256": "7b02e391414833790bf544f5e111fea1a6b42198e7d3c66e4094f255e8d6d848"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.change.bqnf_fermion_sign.md",
          "sha256": "564ad963403b50aca46153cf4df548109f47f3dfedebd3e3042aafbf4189614f"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.change.rational_quotient.yaml",
          "sha256": "d6d86273e2156bd4db38e1f3b6a7e0e8125bf7df71c17096106228f5fe668191"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.change.rational_quotient.md",
          "sha256": "e30fd7e092bf15b27cbd0f4bb22b7415560acb81bcbf0bd19135fae114e93ce7"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.change.sign_switching.yaml",
          "sha256": "669306a959b8c0351e24998f515093fb53a715be7b011ee461e6c76961de969a"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.change.sign_switching.md",
          "sha256": "fcb394d68455f3c51ca704cb392eea59adaa4192dcb910407ba62bfcef8aeafd"
        }
      ],
      "notes": "Provenance only. This row is not an obligation. Mapped slice claims do not discharge the open obligations. A declared chain is not a depends_on edge. The word proved in the fermion-sign withdrawal is the contract wording under comparison. It is not an atlas status.",
      "contract": null
    },
    {
      "id": "src.change.bqnf_example_complexity",
      "statement": "The worked example on wiki/nf.change.bqnf.md writes omega = d0(alpha) in Q1 = C1/im(d0) and calls the output an O(1) incremental cache repair with no table scan. The contract says the defect is exact when omega = d0 alpha, equivalently when its class in Q1 = C1 / im(d0) is zero, and it states neither an O(1) bound nor a scan-free repair. Atlas paper 03 says the cited simulator tests are not a general stream-complexity bound.",
      "assumptions": [
        "the worked-example table is the text on wiki/nf.change.bqnf.md",
        "the exactness sentence is definition.formal_statement in normal_forms/nf.change.bqnf.yaml",
        "atlas paper 03 says the cited simulator tests are not a general stream-complexity bound"
      ],
      "scope": "The worked-example table only. The contract definition is not changed by that table.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/03-change-boundary-quotient-and-evidence.md"
      ],
      "sources": [
        "wiki/nf.change.bqnf.md",
        "normal_forms/nf.change.bqnf.yaml",
        "atlas/archive/03-change-boundary-quotient-and-evidence.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.change.bqnf.md",
          "sha256": "d89510ffeccfc99fa72a8d6cf45fb2f290ff974fde45192e30c7daaf886b4f83"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.change.bqnf.yaml",
          "sha256": "f47e759812bcca29e7cc2aada782f8d0e76bf8774726fc744f5301cf176a8451"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "atlas/archive/03-change-boundary-quotient-and-evidence.md",
          "sha256": "57016b8af4daacd7f95b5949f36df5d1923b5f4512d27d1de07da99ef5effb0a"
        }
      ],
      "notes": "Not a proof dependency. This row is not an obligation. Mapped slice claims do not discharge the open obligations. A declared chain is not a depends_on edge.",
      "contract": null
    },
    {
      "id": "src.change.mssn_treatise_subject",
      "statement": "The deep-dive on wiki/nf.mssn.bqnf.md describes CDC incremental view maintenance, a Quarantine route, SQL Server and PostgreSQL certificate tables, evidential grade NATIVE IMPLEMENTED, and tests test_bqnf_cdc_property.py and test_chase_algebra_and_bqnf_streaming.py. The contract nf.mssn.bqnf is a pinned K0 cycle-repair form with 4 vertices, 5 edges, and 1 face, theory_status proposed, contract_status draft, and verification_status executable. Its terminal routes do not include Quarantine. Those test paths are not in this repository. Atlas paper 03 records the homology contract, not the treatise.",
      "assumptions": [
        "the deep-dive and the contract identity, definition, and terminal_routes are the pinned texts",
        "a repository search finds those test paths only in the wiki pages"
      ],
      "scope": "The deep-dive treatise on wiki/nf.mssn.bqnf.md. The page metadata and the embedded YAML otherwise follow the homology contract, apart from the non-claim wording recorded separately.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/03-change-boundary-quotient-and-evidence.md"
      ],
      "sources": [
        "wiki/nf.mssn.bqnf.md",
        "normal_forms/nf.mssn.bqnf.yaml",
        "atlas/archive/03-change-boundary-quotient-and-evidence.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.mssn.bqnf.md",
          "sha256": "1152af953aafedbebab551fc4228689ac98c66afd71315246c30a78e7a76c682"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.mssn.bqnf.yaml",
          "sha256": "a3554aac51ac5dbe621b63f754561a6dfe519b671e153309d72156f4e7748f1e"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "atlas/archive/03-change-boundary-quotient-and-evidence.md",
          "sha256": "57016b8af4daacd7f95b5949f36df5d1923b5f4512d27d1de07da99ef5effb0a"
        }
      ],
      "notes": "Not a proof dependency. This row is not an obligation. Mapped slice claims do not discharge the open obligations. A declared chain is not a depends_on edge. verification_status executable does not close the MSSN obligations.",
      "contract": null
    },
    {
      "id": "src.change.cdc_treatise_subject",
      "statement": "The deep-dive on wiki/nf.evidence.cdc.md names the form CDC-NF, sets data posture In Motion, marks evidential grade NATIVE IMPLEMENTED, and describes LSN monotonicity, tombstones, compaction, and routes Reject and Repair. The contract nf.evidence.cdc is CDCEF, data_posture at_rest, verification_status absent, with an empty proof_obligations list and routes EvidenceComplete, EvidenceMissing, and Refuse. The same page metadata table matches the contract on posture and routes. The cited test file is not in this repository. Atlas paper 03 records the evidence form, not stream compaction.",
      "assumptions": [
        "the deep-dive and the contract identity, data_posture, and terminal_routes are the pinned texts",
        "a repository search finds the cited test path only in the wiki pages"
      ],
      "scope": "The deep-dive treatise on wiki/nf.evidence.cdc.md. No obligation node is invented from it. proof_obligations is empty.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/03-change-boundary-quotient-and-evidence.md"
      ],
      "sources": [
        "wiki/nf.evidence.cdc.md",
        "normal_forms/nf.evidence.cdc.yaml",
        "atlas/archive/03-change-boundary-quotient-and-evidence.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.evidence.cdc.md",
          "sha256": "cbf73bf1b59f6798bc9b226e07bf71014fa40bdbb447231ad993ea4070aaa727"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.evidence.cdc.yaml",
          "sha256": "908a93af16ff63b8027c52b6e169fc6b358939371f758768ed6c915a5c6b2bb7"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "atlas/archive/03-change-boundary-quotient-and-evidence.md",
          "sha256": "57016b8af4daacd7f95b5949f36df5d1923b5f4512d27d1de07da99ef5effb0a"
        }
      ],
      "notes": "Not a proof dependency. This row is not an obligation. Mapped slice claims do not discharge the open obligations. A declared chain is not a depends_on edge. An empty obligation list stays empty.",
      "contract": null
    }
  ]
}

```

## `atlas/archive/080_simplex_normal_forms_source/dag/derivations/corpus/03-observation/nodes.json`

- original: `atlas/archive/080_simplex_normal_forms_source/dag/derivations/corpus/03-observation/nodes.json`
- sha256: `a3101b84ec43d6e5e38818f53452591468c8a8626810c673a604aa136a752561`
- words: 905

```json
{
  "slice": "03-observation",
  "nodes": [
    {
      "id": "obl.eqnf.claim_hygiene_invariant",
      "statement": "The contract nf.coda.eqnf declares this proof obligation, whitespace collapsed: id eqnf.claim_hygiene_invariant, status declared_upstream, ref AGENTS.md, section Claim Hygiene Rule.",
      "assumptions": [
        "the obligation text is the declaration in the contract file"
      ],
      "scope": "nf.coda.eqnf proof_obligations entry eqnf.claim_hygiene_invariant only. The upstream ref AGENTS.md is not evaluated in this slice.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "declared_upstream",
      "archive_refs": [
        "atlas/archive/04-observation-authority-and-refusal.md"
      ],
      "sources": [
        "normal_forms/nf.coda.eqnf.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.coda.eqnf.yaml",
          "sha256": "11c595f44694d4fad182638f632132e261247d6e8c30adf1bc723f7de964175e"
        }
      ],
      "notes": "The declaration does not discharge the obligation. certified_implies_authorized remains false. verification_status executable does not change the atlas status. The ref and section chain fields are not depends_on edges.",
      "contract": {
        "id": "nf.coda.eqnf",
        "path": "normal_forms/nf.coda.eqnf.yaml",
        "obligation_id": "eqnf.claim_hygiene_invariant",
        "section": "Claim Hygiene Rule",
        "declared_status": "declared_upstream",
        "theory_status": "established",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.narnf.boxed_law_two",
      "statement": "The contract nf.epistemic.nar_nf declares this proof obligation, whitespace collapsed: id narnf.boxed_law_two, status upstream_theorem, ref 002_s_n, section sn.md.",
      "assumptions": [
        "the obligation text is the declaration in the contract file"
      ],
      "scope": "nf.epistemic.nar_nf proof_obligations entry narnf.boxed_law_two only. The upstream ref 002_s_n section sn.md is not evaluated in this slice.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "upstream_theorem",
      "archive_refs": [
        "atlas/archive/04-observation-authority-and-refusal.md"
      ],
      "sources": [
        "normal_forms/nf.epistemic.nar_nf.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.epistemic.nar_nf.yaml",
          "sha256": "791b83b265df928cea444c1b9d5583065e1cd63a30855ae0be8cee8d50bc2d80"
        }
      ],
      "notes": "The declaration does not discharge the obligation. certified_implies_authorized remains false. verification_status executable does not change the atlas status. The ref and section chain fields are not depends_on edges.",
      "contract": {
        "id": "nf.epistemic.nar_nf",
        "path": "normal_forms/nf.epistemic.nar_nf.yaml",
        "obligation_id": "narnf.boxed_law_two",
        "section": "sn.md",
        "declared_status": "upstream_theorem",
        "theory_status": "established",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "src.observation.certified_does_not_authorize",
      "statement": "wiki/Observer-Relative-Ontology.md states AuthorityEffect: None (certified_implies_authorized: false) and states that Authority Normal Form together with the terminal partition enforce that every contract evaluation has AuthorityEffect: None and certified_implies_authorized: false. normal_forms/nf.epistemic.authority.yaml lists the non-claim certified does not imply authorized, and sets authorized_by null and certified_implies_authorized false. The other contracts in this slice set the same authorization pair. Certification does not authorize.",
      "assumptions": [
        "the wall is the text in the pinned local files"
      ],
      "scope": "Hygiene claim only. Not a theorem and not a test. Not a depends_on edge for any node.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/04-observation-authority-and-refusal.md"
      ],
      "sources": [
        "wiki/Observer-Relative-Ontology.md",
        "normal_forms/nf.epistemic.authority.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/Observer-Relative-Ontology.md",
          "sha256": "3248641e425b7536f1067cf7bd993b27802cad786096178b124206b3c23a31d5"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.epistemic.authority.yaml",
          "sha256": "2b04e6f7068f1854510ddb287b7dea9b3f62dd03bc7e85581dc72a3890b182e2"
        }
      ],
      "notes": "Do not use this node as a dependency of anything. The declaration of the wall does not authorize. certified_implies_authorized remains false. AuthorityEffect: None. Hashes for the other slice contracts are in manifest.json. Each of their authorization blocks sets authorized_by null and certified_implies_authorized false."
    },
    {
      "id": "src.observation.eqnf_sources_disagree",
      "statement": "wiki/Observer-Relative-Ontology.md says nf.coda.eqnf requires every observation map to respect an epistemic equivalence kernel and routes a sub-quotient leak to KernelViolationRefusal. wiki/nf.coda.eqnf.md section Epistemic Claim Quadrant says EQNF supports canonical factor uniqueness on declared kernels. normal_forms/nf.coda.eqnf.yaml excludes authority laundering, ungrounded hype verbs, promotion of implementation tests to universal mathematical theorems, and arbitrary breaking of tied minimal models, and its terminals are Accept, WeakenClaim, StripHypeVerbs, RetainTie, and Refuse. KernelViolationRefusal is not a declared terminal. atlas/archive/04-observation-authority-and-refusal.md calls the same contract the Symbol Game four-point hygiene quad. The treatise embed also rewrites universal mathematical theorems as canonical mathematical theorems and rewrites the contract hype-verb list. README.md likewise names epistemic quotient kernels for EQNF. These sources disagree. The contract file is the declaration.",
      "assumptions": [
        "both the guide and the contract are quoted from the pinned local files"
      ],
      "scope": "Wording and terminal names for nf.coda.eqnf only. Not an obligation and not a depends_on edge.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/04-observation-authority-and-refusal.md"
      ],
      "sources": [
        "wiki/Observer-Relative-Ontology.md",
        "wiki/nf.coda.eqnf.md",
        "normal_forms/nf.coda.eqnf.yaml",
        "atlas/archive/04-observation-authority-and-refusal.md",
        "README.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/Observer-Relative-Ontology.md",
          "sha256": "3248641e425b7536f1067cf7bd993b27802cad786096178b124206b3c23a31d5"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.coda.eqnf.md",
          "sha256": "b95c9bc7eea359034179a2099538a5822fb15e28fdef771a15f530010cc0a8e9"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.coda.eqnf.yaml",
          "sha256": "11c595f44694d4fad182638f632132e261247d6e8c30adf1bc723f7de964175e"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "atlas/archive/04-observation-authority-and-refusal.md",
          "sha256": "3d789f0e7004fd6a74f77f52b3d1297be20a52c714cf0d2103e41f7cfcf9f26e"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "README.md",
          "sha256": "fdb6633be121a4bbe9471ea33af33d923341e7de7b5284805fdcc36a27f3248c"
        }
      ],
      "notes": "Source disagreement only. The obligation id eqnf.claim_hygiene_invariant inside the treatise embed still matches the contract and stays on obl.eqnf.claim_hygiene_invariant. This node does not depend on src.observation.certified_does_not_authorize. verification_status executable does not choose either wording. certified_implies_authorized remains false."
    },
    {
      "id": "src.observation.freshness_poset_not_declared",
      "statement": "wiki/Observer-Relative-Ontology.md states a monotonicity functor law for nf.epistemic.freshness: if a more stringent observer admits a packet as AuthorizedFresh (Preserve), every less stringent observer on the same chain also admits it. normal_forms/nf.epistemic.freshness.yaml declares terminals Fresh, Stale, LagExceeded, Invalidate, and Refuse, with proof_obligations empty, theory_status proposed, and verification_status absent. AuthorizedFresh is not a declared terminal. wiki/nf.epistemic.freshness.md lists the contract terminals. atlas/archive/04-observation-authority-and-refusal.md says the narrow claim does not cover a theorem that observer posets are monotone in every implementation. The guide's law is not a declared obligation. The label AuthorizedFresh is not an authorization.",
      "assumptions": [
        "the guide and the freshness contract are quoted from the pinned local files"
      ],
      "scope": "Observer-guide wording against nf.epistemic.freshness. Not an obligation and not a depends_on edge.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/04-observation-authority-and-refusal.md"
      ],
      "sources": [
        "wiki/Observer-Relative-Ontology.md",
        "normal_forms/nf.epistemic.freshness.yaml",
        "wiki/nf.epistemic.freshness.md",
        "atlas/archive/04-observation-authority-and-refusal.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/Observer-Relative-Ontology.md",
          "sha256": "3248641e425b7536f1067cf7bd993b27802cad786096178b124206b3c23a31d5"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.epistemic.freshness.yaml",
          "sha256": "bb6e4d6b29f3850cef40ebaff7827c63255cef3dfa3cad821814747c02e5e0fa"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.epistemic.freshness.md",
          "sha256": "403eae3d84e11f3204c05890ff74e50cf2f0fbd80d5512ecb92c187bfd39fc37"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "atlas/archive/04-observation-authority-and-refusal.md",
          "sha256": "3d789f0e7004fd6a74f77f52b3d1297be20a52c714cf0d2103e41f7cfcf9f26e"
        }
      ],
      "notes": "The guide conflicts with the contract. Empty proof_obligations is not filled from the guide. certified_implies_authorized remains false. This node does not depend on src.observation.certified_does_not_authorize. Chain fields are not depends_on edges."
    }
  ]
}

```

## `atlas/archive/080_simplex_normal_forms_source/dag/derivations/corpus/04-evidence/nodes.json`

- original: `atlas/archive/080_simplex_normal_forms_source/dag/derivations/corpus/04-evidence/nodes.json`
- sha256: `043c8d6885bb5646017ec780c6e97d937149fd0f8f6ce8ddab49357f12f22791`
- words: 1685

```json
{
  "slice": "04-evidence",
  "nodes": [
    {
      "id": "obl.efnf.permission_soundness_precondition",
      "statement": "Contract nf.security.efnf declares obligation efnf.permission_soundness_precondition. The YAML entry has no statement field. Its note reads: Independent verification that pi_U correctly implements declared authorization policy.",
      "assumptions": [
        "the obligation text is the declaration in normal_forms/nf.security.efnf.yaml",
        "the entry has status open_proof_obligation, a note, and no statement field"
      ],
      "scope": "nf.security.efnf obligation efnf.permission_soundness_precondition as declared. Atlas status stays OPEN. verification_status executable does not close this row.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "open_proof_obligation",
      "archive_refs": [
        "atlas/archive/04-observation-authority-and-refusal.md"
      ],
      "sources": [
        "normal_forms/nf.security.efnf.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.security.efnf.yaml",
          "sha256": "bd2e381985867ecd46706b2b275c4566943f9673374e1a309cf8584917dd3bf0"
        }
      ],
      "notes": "The declaration does not discharge the obligation. Loss-ledger or refusal text is not a proof dependency. The note is not promoted to a theorem.",
      "contract": {
        "id": "nf.security.efnf",
        "path": "normal_forms/nf.security.efnf.yaml",
        "obligation_id": "efnf.permission_soundness_precondition",
        "section": null,
        "declared_status": "open_proof_obligation",
        "theory_status": "proposed",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.efnf.typed_commutation_square",
      "statement": "Contract nf.security.efnf declares obligation efnf.typed_commutation_square. pi_{U, t+1} o Delta_t = Delta_{U, t} o pi_{U, t} holds on all valid transitions under verified sound projections.",
      "assumptions": [
        "the obligation text is the declaration in normal_forms/nf.security.efnf.yaml"
      ],
      "scope": "nf.security.efnf obligation efnf.typed_commutation_square as declared. This row does not prove the commutation square. verification_status executable does not close this row.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "theorem_shaped",
      "archive_refs": [
        "atlas/archive/04-observation-authority-and-refusal.md"
      ],
      "sources": [
        "normal_forms/nf.security.efnf.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.security.efnf.yaml",
          "sha256": "bd2e381985867ecd46706b2b275c4566943f9673374e1a309cf8584917dd3bf0"
        }
      ],
      "notes": "The declaration does not discharge the obligation. Loss-ledger or refusal text is not a proof dependency.",
      "contract": {
        "id": "nf.security.efnf",
        "path": "normal_forms/nf.security.efnf.yaml",
        "obligation_id": "efnf.typed_commutation_square",
        "section": null,
        "declared_status": "theorem_shaped",
        "theory_status": "proposed",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.sql_totality.semantic_nf4_nf5_nf6",
      "statement": "Contract nf.operational.schema-totality declares obligation sql_totality.semantic_nf4_nf5_nf6. Declare complete semantic domains, MVDs, and JDs before stronger normalization certification.",
      "assumptions": [
        "the obligation text is the declaration in normal_forms/nf.operational.schema-totality.yaml",
        "identity.status is active",
        "theory_status, contract_status, and verification_status are absent from the identity block"
      ],
      "scope": "nf.operational.schema-totality obligation sql_totality.semantic_nf4_nf5_nf6 as declared. Declared key projections are not semantic 4NF, 5NF, or 6NF. A missing verification_status is not executable.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "open",
      "archive_refs": [
        "atlas/archive/04-observation-authority-and-refusal.md"
      ],
      "sources": [
        "normal_forms/nf.operational.schema-totality.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.operational.schema-totality.yaml",
          "sha256": "8caf072425236915d783fb22979b09c0bbe300041cbc6d6b76d634085f019819"
        }
      ],
      "notes": "The declaration does not discharge the obligation. Loss-ledger or refusal text is not a proof dependency. The wiki status table is not this obligation.",
      "contract": {
        "id": "nf.operational.schema-totality",
        "path": "normal_forms/nf.operational.schema-totality.yaml",
        "obligation_id": "sql_totality.semantic_nf4_nf5_nf6",
        "section": null,
        "declared_status": "open",
        "theory_status": null,
        "contract_status": null,
        "verification_status": null
      }
    },
    {
      "id": "src.evidence.hodge_failure_wording",
      "statement": "normal_forms/nf.ddc.hodge_canonical.yaml diagnoses a nonzero curl as exact repair impossible. The canonical YAML copied in wiki/nf.ddc.hodge_canonical.md says exact repair inadmissible in this model. The two files disagree on that diagnosis sentence.",
      "assumptions": [
        "both sentences are taken from the pinned local files",
        "the rest of the embedded YAML matches the contract"
      ],
      "scope": "One failure-mode diagnosis. No Hodge decomposition is claimed.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/04-observation-authority-and-refusal.md"
      ],
      "sources": [
        "normal_forms/nf.ddc.hodge_canonical.yaml",
        "wiki/nf.ddc.hodge_canonical.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.ddc.hodge_canonical.yaml",
          "sha256": "7af7bf5778c041584f0df72f869b0d7f1843f1c42033239f00c1cbe9b18acd10"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.ddc.hodge_canonical.md",
          "sha256": "af7f9931c7a1daff74370edfe9ec9aa1cf707d09d0b05a3c2d6b1d6f40b02643"
        }
      ],
      "notes": "The declaration does not discharge the obligation. Loss-ledger or refusal text is not a proof dependency. This row only records the wording disagreement.",
      "contract": {
        "id": "nf.ddc.hodge_canonical",
        "path": "normal_forms/nf.ddc.hodge_canonical.yaml",
        "obligation_id": null,
        "section": null,
        "declared_status": null,
        "theory_status": "established",
        "contract_status": "active",
        "verification_status": "executable"
      }
    },
    {
      "id": "src.evidence.lnlf_treatise_reconstruction",
      "statement": "The foundational treatise block in wiki/nf.ddc.lift_ledger.md says projection composed with LAMBDA recovers the coarse state identically on the supported subspace. normal_forms/nf.ddc.lift_ledger.yaml says the intermediate-state sequence is reconstructed from step adjacency, with step[i].after equal to step[i+1].before. The embedded canonical YAML matches the contract.",
      "assumptions": [
        "the treatise sentence and the contract lossless-join sentence are both in the pinned local files"
      ],
      "scope": "Reconstruction wording only. The lift-ledger contract has no proof_obligations entry, and this row does not add one.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/04-observation-authority-and-refusal.md"
      ],
      "sources": [
        "normal_forms/nf.ddc.lift_ledger.yaml",
        "wiki/nf.ddc.lift_ledger.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.ddc.lift_ledger.yaml",
          "sha256": "9494b76f86e2d32abd5e04b6374eead8a8d9096bf3c828858533a443cbfaf6af"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.ddc.lift_ledger.md",
          "sha256": "7ceb8d5c95531b95f74b2e84dda6ac12aaf704d67e8af29cef183988369531e2"
        }
      ],
      "notes": "The declaration does not discharge the obligation. Loss-ledger or refusal text is not a proof dependency. The treatise is not a proof of the contract reconstruction.",
      "contract": {
        "id": "nf.ddc.lift_ledger",
        "path": "normal_forms/nf.ddc.lift_ledger.yaml",
        "obligation_id": null,
        "section": null,
        "declared_status": null,
        "theory_status": "established",
        "contract_status": "active",
        "verification_status": "executable"
      }
    },
    {
      "id": "src.evidence.llnf_treatise_reconstruction",
      "statement": "The foundational treatise block in wiki/nf.ddc.loss_ledger.md says the original state is bounded within a declared l1 ball centered at the projected state. normal_forms/nf.ddc.loss_ledger.yaml says the original vector is losslessly reconstructed by concatenating the projected vector and the dropped tail. The embedded canonical YAML matches the contract.",
      "assumptions": [
        "the treatise sentence and the contract lossless-join sentence are both in the pinned local files"
      ],
      "scope": "Reconstruction wording for nf.ddc.loss_ledger only. This is not nf.evidence.loss_ledger, and it is not a proof that the tail is recovered.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/04-observation-authority-and-refusal.md"
      ],
      "sources": [
        "normal_forms/nf.ddc.loss_ledger.yaml",
        "wiki/nf.ddc.loss_ledger.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.ddc.loss_ledger.yaml",
          "sha256": "2e4ad9af96720c444621d28761ebfaa65cb772bc6ae6b70939a5b259756aa017"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.ddc.loss_ledger.md",
          "sha256": "d92f1ee78ca5e3dd6f9b4ae9d27fbe7c8e4b50ade4f3a93b8e6930286d348052"
        }
      ],
      "notes": "The declaration does not discharge the obligation. Loss-ledger or refusal text is not a proof dependency. A loss scalar is not this reconstruction sentence.",
      "contract": {
        "id": "nf.ddc.loss_ledger",
        "path": "normal_forms/nf.ddc.loss_ledger.yaml",
        "obligation_id": null,
        "section": null,
        "declared_status": null,
        "theory_status": "established",
        "contract_status": "active",
        "verification_status": "executable"
      }
    },
    {
      "id": "src.evidence.tpnf_treatise_axes",
      "statement": "The foundational treatise block in wiki/nf.ddc.terminal_partition.md says the preserved invariant is a partition into SUCCESS, REFUSAL, HALT, and ABORT with can_continue == 0. normal_forms/nf.ddc.terminal_partition.yaml says four-axis separation DiagnosticClass != RoutingTerminal != ExtensionStatus != AuthorityStatus and a 9-way CanContinue_n predicate. The embedded canonical YAML matches the contract.",
      "assumptions": [
        "the treatise sentence and the contract formal statement are both in the pinned local files"
      ],
      "scope": "Axis names and the continuation predicate. AuthorityEffect remains None. The treatise is not a grant of authority.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/04-observation-authority-and-refusal.md"
      ],
      "sources": [
        "normal_forms/nf.ddc.terminal_partition.yaml",
        "wiki/nf.ddc.terminal_partition.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.ddc.terminal_partition.yaml",
          "sha256": "425e520fbeb9ab514aabd3305046582403562f0c7f0888ac5a5dc8afb2a892ca"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.ddc.terminal_partition.md",
          "sha256": "f138ada1c62fa3553c9adefdf383ebc6af55e3d3d3010212619f4c43f5c08566"
        }
      ],
      "notes": "The declaration does not discharge the obligation. Loss-ledger or refusal text is not a proof dependency. Executable verification_status does not make the treatise the contract.",
      "contract": {
        "id": "nf.ddc.terminal_partition",
        "path": "normal_forms/nf.ddc.terminal_partition.yaml",
        "obligation_id": null,
        "section": null,
        "declared_status": null,
        "theory_status": "established",
        "contract_status": "active",
        "verification_status": "executable"
      }
    },
    {
      "id": "src.evidence.trace_merkle_nonclaim",
      "statement": "normal_forms/nf.ddc.trace_merkle.yaml says a valid tape does not prove truth of outside prose. The canonical YAML copied in wiki/nf.ddc.trace_merkle.md says a valid tape does not support truth of outside prose.",
      "assumptions": [
        "both sentences are the non-claim in the pinned local files"
      ],
      "scope": "One non-claim sentence. A Merkle tape is not evidence that outside prose is true.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/04-observation-authority-and-refusal.md"
      ],
      "sources": [
        "normal_forms/nf.ddc.trace_merkle.yaml",
        "wiki/nf.ddc.trace_merkle.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.ddc.trace_merkle.yaml",
          "sha256": "f2e857454b54d9e863c92e2cfe7dd850a69f6e7b6d1caf244eb3ac20554e5eb9"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.ddc.trace_merkle.md",
          "sha256": "a6c236cf2d3f3a40845662e2c0661a4a9a7a19dc1c96d078c3975b565781629f"
        }
      ],
      "notes": "The declaration does not discharge the obligation. Loss-ledger or refusal text is not a proof dependency. The wording disagreement is not a replay theorem.",
      "contract": {
        "id": "nf.ddc.trace_merkle",
        "path": "normal_forms/nf.ddc.trace_merkle.yaml",
        "obligation_id": null,
        "section": null,
        "declared_status": null,
        "theory_status": "established",
        "contract_status": "active",
        "verification_status": "executable"
      }
    },
    {
      "id": "src.evidence.provenance_nonclaim",
      "statement": "normal_forms/nf.evidence.provenance.yaml says the form does not guarantee that privacy or security policies are satisfied by provenance annotations alone. The canonical YAML copied in wiki/nf.evidence.provenance.md says it does not ensure under declared assumptions that those policies are satisfied by provenance annotations alone. Contract verification_status is absent.",
      "assumptions": [
        "both sentences are the non-claim in the pinned local files",
        "the wiki metadata table also says verification_status absent"
      ],
      "scope": "One non-claim sentence. Provenance annotations are not a privacy or security proof.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/04-observation-authority-and-refusal.md"
      ],
      "sources": [
        "normal_forms/nf.evidence.provenance.yaml",
        "wiki/nf.evidence.provenance.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.evidence.provenance.yaml",
          "sha256": "8ccff449680e35348961f983d82e6c9fc8b8b802bc25bec13349ed52bbe66587"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.evidence.provenance.md",
          "sha256": "7b30152ba48db955352bfdff2a22ebf5b64f7036e05c8e4571569af22e8df230"
        }
      ],
      "notes": "The declaration does not discharge the obligation. Loss-ledger or refusal text is not a proof dependency. verification_status absent is not a certification.",
      "contract": {
        "id": "nf.evidence.provenance",
        "path": "normal_forms/nf.evidence.provenance.yaml",
        "obligation_id": null,
        "section": null,
        "declared_status": null,
        "theory_status": "proposed",
        "contract_status": "draft",
        "verification_status": "absent"
      }
    },
    {
      "id": "src.evidence.efnf_leak_nonclaim",
      "statement": "normal_forms/nf.security.efnf.yaml says commutation failure does not automatically prove an information leak. The canonical YAML copied in wiki/nf.security.efnf.md says commutation failure does not automatically support an information leak.",
      "assumptions": [
        "both sentences are the non-claim in the pinned local files"
      ],
      "scope": "One non-claim sentence. It does not decide whether a commutation failure is a leak, and it does not close the two EFNF obligations.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/04-observation-authority-and-refusal.md"
      ],
      "sources": [
        "normal_forms/nf.security.efnf.yaml",
        "wiki/nf.security.efnf.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.security.efnf.yaml",
          "sha256": "bd2e381985867ecd46706b2b275c4566943f9673374e1a309cf8584917dd3bf0"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.security.efnf.md",
          "sha256": "2e9f2f36c81df2d92b22770c34f941f5cbe69aade8c627010327d9c2fcac0b10"
        }
      ],
      "notes": "The declaration does not discharge the obligation. Loss-ledger or refusal text is not a proof dependency. verification_status executable does not close obl.efnf.typed_commutation_square or obl.efnf.permission_soundness_precondition.",
      "contract": {
        "id": "nf.security.efnf",
        "path": "normal_forms/nf.security.efnf.yaml",
        "obligation_id": null,
        "section": null,
        "declared_status": null,
        "theory_status": "proposed",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "src.evidence.schema_totality_status",
      "statement": "wiki/nf.operational.schema-totality.md labels Theory Status established and Verification Status executable. normal_forms/nf.operational.schema-totality.yaml does not declare theory_status or verification_status. The wiki canonical YAML also rewrites the non-claim from does not prove that an externally supplied verifier verdict is true to does not support that an externally supplied verifier verdict is true.",
      "assumptions": [
        "the wiki summary table and the contract identity block are the pinned local texts",
        "a missing verification_status is not executable"
      ],
      "scope": "Status labels and one non-claim sentence for nf.operational.schema-totality. No semantic normal-form certification is claimed.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/04-observation-authority-and-refusal.md"
      ],
      "sources": [
        "normal_forms/nf.operational.schema-totality.yaml",
        "wiki/nf.operational.schema-totality.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.operational.schema-totality.yaml",
          "sha256": "8caf072425236915d783fb22979b09c0bbe300041cbc6d6b76d634085f019819"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.operational.schema-totality.md",
          "sha256": "d790b7e5fd83e7e09f2060092c20ed45b0b2ac6488f495effed132f352771e4f"
        }
      ],
      "notes": "The declaration does not discharge the obligation. Loss-ledger or refusal text is not a proof dependency. The wiki label does not fill the absent verification_status and does not close obl.sql_totality.semantic_nf4_nf5_nf6.",
      "contract": {
        "id": "nf.operational.schema-totality",
        "path": "normal_forms/nf.operational.schema-totality.yaml",
        "obligation_id": null,
        "section": null,
        "declared_status": null,
        "theory_status": null,
        "contract_status": null,
        "verification_status": null
      }
    }
  ]
}

```

## `atlas/archive/080_simplex_normal_forms_source/dag/derivations/corpus/05-adjunct/nodes.json`

- original: `atlas/archive/080_simplex_normal_forms_source/dag/derivations/corpus/05-adjunct/nodes.json`
- sha256: `1596b16ef81535f5408a6a0f7fbb5c6a1cf7f11a7b9dcea6a12c00306a93611c`
- words: 549

```json
{
  "slice": "05-adjunct",
  "nodes": [
    {
      "id": "obl.wdnf.support_size_floor",
      "statement": "The contract declares obligation wdnf.support_size_floor.",
      "assumptions": [
        "The node records the contract proof_obligations item and does not discharge it.",
        "certified_implies_authorized is false on the contract."
      ],
      "scope": "Contract nf.wdp.wdnf, family derivation, obligation wdnf.support_size_floor. Section is levels/level_00_admitted_cut.md. This node does not discharge the obligation.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "upstream_theorem",
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "normal_forms/nf.wdp.wdnf.yaml",
        "wiki/nf.wdp.wdnf.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.wdp.wdnf.yaml",
          "sha256": "728b5f4bc3e4a512f963898352c075b6d0dabe6ca134785fec4ff736d6c9d029"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.wdp.wdnf.md",
          "sha256": "782d5368037036d53600c35feced419bba886fef298b156d146fc874af7cfdec"
        }
      ],
      "notes": "Contract identity status is draft. theory_status is established. contract_status is draft. verification_status is executable. verification_status executable does not change atlas status. Declared status upstream_theorem does not mean this DAG has a proof. Atlas status is OPEN. The YAML item has no statement field. Upstream ref is 070_witnessed_difference_programme_wdp. That ref is a pointer, not a proof artifact in this DAG.",
      "contract": {
        "id": "nf.wdp.wdnf",
        "path": "normal_forms/nf.wdp.wdnf.yaml",
        "obligation_id": "wdnf.support_size_floor",
        "section": "levels/level_00_admitted_cut.md",
        "declared_status": "upstream_theorem",
        "theory_status": "established",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.pfnf.base_retraction_invariance",
      "statement": "The contract declares obligation pfnf.base_retraction_invariance.",
      "assumptions": [
        "The node records the contract proof_obligations item and does not discharge it.",
        "certified_implies_authorized is false on the contract."
      ],
      "scope": "Contract nf.pfp.pfnf, family coda, obligation pfnf.base_retraction_invariance. Section is 0_how_to_play_the_symbol_game. This node does not discharge the obligation.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "upstream_theorem",
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "normal_forms/nf.pfp.pfnf.yaml",
        "wiki/nf.pfp.pfnf.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.pfp.pfnf.yaml",
          "sha256": "ccae38f7aaae7585002e9590763abc159dae67e694096f74252c148eb647b9cc"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.pfp.pfnf.md",
          "sha256": "2e34fb109492ac4fd8c1e68f0e11745cb3bde80467d25906f361d327c78da29c"
        }
      ],
      "notes": "Contract identity status is draft. theory_status is established. contract_status is draft. verification_status is executable. verification_status executable does not change atlas status. Declared status upstream_theorem does not mean this DAG has a proof. Atlas status is OPEN. The YAML item has no statement field. Upstream ref is 030_the_symbol_game_proposal_fidelity_protocol_pfp. That ref is a pointer, not a proof artifact in this DAG.",
      "contract": {
        "id": "nf.pfp.pfnf",
        "path": "normal_forms/nf.pfp.pfnf.yaml",
        "obligation_id": "pfnf.base_retraction_invariance",
        "section": "0_how_to_play_the_symbol_game",
        "declared_status": "upstream_theorem",
        "theory_status": "established",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.bridge.lossless_relvar_encoding",
      "statement": "The contract declares obligation bridge.lossless_relvar_encoding. Bridging WIR into a relvar preserves all adjacency facts and introduces zero spurious tuples.",
      "assumptions": [
        "The node records the contract proof_obligations item and does not discharge it.",
        "certified_implies_authorized is false on the contract."
      ],
      "scope": "Contract nf.bridge.wir_relvar, family bridge, obligation bridge.lossless_relvar_encoding. Section is null. This node does not discharge the obligation.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "theorem_shaped",
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "normal_forms/nf.bridge.wir_relvar.yaml",
        "wiki/nf.bridge.wir_relvar.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.bridge.wir_relvar.yaml",
          "sha256": "ec7d913216a6378b0ba3aa5d1e65c1928287a8df33617194df451862bd7bd6f3"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.bridge.wir_relvar.md",
          "sha256": "45e9722d08ac05925d9ff130cd7d2b91111b0f6e548aa78b68c6d9c52b713159"
        }
      ],
      "notes": "Contract identity status is draft. theory_status is proposed. contract_status is draft. verification_status is absent. verification_status absent does not change atlas status. Declared status theorem_shaped does not mean this DAG has a proof. Atlas status is OPEN. The YAML statement is copied with whitespace collapsed and is not treated as proved. The YAML item has no ref field. The matching wiki page repeats this obligation statement. One validation_criteria line differs: the wiki says the candidate key ensures under declared assumptions that there are no duplicate directed edges, while the YAML says guarantees. That difference is not a second obligation.",
      "contract": {
        "id": "nf.bridge.wir_relvar",
        "path": "normal_forms/nf.bridge.wir_relvar.yaml",
        "obligation_id": "bridge.lossless_relvar_encoding",
        "section": null,
        "declared_status": "theorem_shaped",
        "theory_status": "proposed",
        "contract_status": "draft",
        "verification_status": "absent"
      }
    }
  ]
}

```

## `atlas/archive/080_simplex_normal_forms_source/dag/derivations/corpus/05-derivation/nodes.json`

- original: `atlas/archive/080_simplex_normal_forms_source/dag/derivations/corpus/05-derivation/nodes.json`
- sha256: `ddf0f947139762bb4cfec8f7a77693a1d9bdb4302e165f153f36ca23aa29e87a`
- words: 2799

```json
{
  "slice": "05-derivation",
  "nodes": [
    {
      "id": "obl.aonf.two_rule_at_an_active_obstruction",
      "statement": "The contract declares obligation aonf.two_rule_at_an_active_obstruction.",
      "assumptions": [
        "The node records the contract proof_obligations item and does not discharge it.",
        "certified_implies_authorized is false on the contract."
      ],
      "scope": "Contract nf.derivation.aonf, family derivation, obligation aonf.two_rule_at_an_active_obstruction. Section is lean4/Derivation/PrimitivePassage.lean. This node does not discharge the obligation.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "upstream_theorem",
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "normal_forms/nf.derivation.aonf.yaml",
        "wiki/nf.derivation.aonf.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.derivation.aonf.yaml",
          "sha256": "8377bd3c904f665b018531d029c166e7b222a1a37c68dd0c840638d6a2cb96be"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.derivation.aonf.md",
          "sha256": "0dde04e2ae6bcc92d7abafffccd78be5796ea1478e773f79e650a807bbbee65d"
        }
      ],
      "notes": "Contract identity status is draft. theory_status is established. contract_status is draft. verification_status is executable. verification_status executable does not change atlas status. Declared status upstream_theorem does not mean this DAG has a proof. Atlas status is OPEN. The YAML item has no statement field. Upstream ref is 19L57G1. That ref is a pointer, not a proof artifact in this DAG. Items in this contract are recorded in YAML list order. declared order, not a depends_on edge.",
      "contract": {
        "id": "nf.derivation.aonf",
        "path": "normal_forms/nf.derivation.aonf.yaml",
        "obligation_id": "aonf.two_rule_at_an_active_obstruction",
        "section": "lean4/Derivation/PrimitivePassage.lean",
        "declared_status": "upstream_theorem",
        "theory_status": "established",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.aonf.proposal_is_not_execution",
      "statement": "The contract declares obligation aonf.proposal_is_not_execution.",
      "assumptions": [
        "The node records the contract proof_obligations item and does not discharge it.",
        "certified_implies_authorized is false on the contract."
      ],
      "scope": "Contract nf.derivation.aonf, family derivation, obligation aonf.proposal_is_not_execution. Section is lean4/Derivation/PrimitivePassage.lean. This node does not discharge the obligation.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "upstream_theorem",
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "normal_forms/nf.derivation.aonf.yaml",
        "wiki/nf.derivation.aonf.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.derivation.aonf.yaml",
          "sha256": "8377bd3c904f665b018531d029c166e7b222a1a37c68dd0c840638d6a2cb96be"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.derivation.aonf.md",
          "sha256": "0dde04e2ae6bcc92d7abafffccd78be5796ea1478e773f79e650a807bbbee65d"
        }
      ],
      "notes": "Contract identity status is draft. theory_status is established. contract_status is draft. verification_status is executable. verification_status executable does not change atlas status. Declared status upstream_theorem does not mean this DAG has a proof. Atlas status is OPEN. The YAML item has no statement field. Upstream ref is 19L57G1. That ref is a pointer, not a proof artifact in this DAG. Items in this contract are recorded in YAML list order. declared order, not a depends_on edge.",
      "contract": {
        "id": "nf.derivation.aonf",
        "path": "normal_forms/nf.derivation.aonf.yaml",
        "obligation_id": "aonf.proposal_is_not_execution",
        "section": "lean4/Derivation/PrimitivePassage.lean",
        "declared_status": "upstream_theorem",
        "theory_status": "established",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.aonf.extension_resolves",
      "statement": "The contract declares obligation aonf.extension_resolves.",
      "assumptions": [
        "The node records the contract proof_obligations item and does not discharge it.",
        "certified_implies_authorized is false on the contract."
      ],
      "scope": "Contract nf.derivation.aonf, family derivation, obligation aonf.extension_resolves. Section is lean4/Derivation/PrimitivePassage.lean. This node does not discharge the obligation.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "upstream_theorem",
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "normal_forms/nf.derivation.aonf.yaml",
        "wiki/nf.derivation.aonf.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.derivation.aonf.yaml",
          "sha256": "8377bd3c904f665b018531d029c166e7b222a1a37c68dd0c840638d6a2cb96be"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.derivation.aonf.md",
          "sha256": "0dde04e2ae6bcc92d7abafffccd78be5796ea1478e773f79e650a807bbbee65d"
        }
      ],
      "notes": "Contract identity status is draft. theory_status is established. contract_status is draft. verification_status is executable. verification_status executable does not change atlas status. Declared status upstream_theorem does not mean this DAG has a proof. Atlas status is OPEN. The YAML item has no statement field. Upstream ref is 19L57G1. That ref is a pointer, not a proof artifact in this DAG. Items in this contract are recorded in YAML list order. declared order, not a depends_on edge.",
      "contract": {
        "id": "nf.derivation.aonf",
        "path": "normal_forms/nf.derivation.aonf.yaml",
        "obligation_id": "aonf.extension_resolves",
        "section": "lean4/Derivation/PrimitivePassage.lean",
        "declared_status": "upstream_theorem",
        "theory_status": "established",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.aonf.refusal_inert_terminal_absorbing",
      "statement": "The contract declares obligation aonf.refusal_inert_terminal_absorbing.",
      "assumptions": [
        "The node records the contract proof_obligations item and does not discharge it.",
        "certified_implies_authorized is false on the contract."
      ],
      "scope": "Contract nf.derivation.aonf, family derivation, obligation aonf.refusal_inert_terminal_absorbing. Section is lean4/Derivation/PrimitivePassage.lean. This node does not discharge the obligation.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "upstream_theorem",
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "normal_forms/nf.derivation.aonf.yaml",
        "wiki/nf.derivation.aonf.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.derivation.aonf.yaml",
          "sha256": "8377bd3c904f665b018531d029c166e7b222a1a37c68dd0c840638d6a2cb96be"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.derivation.aonf.md",
          "sha256": "0dde04e2ae6bcc92d7abafffccd78be5796ea1478e773f79e650a807bbbee65d"
        }
      ],
      "notes": "Contract identity status is draft. theory_status is established. contract_status is draft. verification_status is executable. verification_status executable does not change atlas status. Declared status upstream_theorem does not mean this DAG has a proof. Atlas status is OPEN. The YAML item has no statement field. Upstream ref is 19L57G1. That ref is a pointer, not a proof artifact in this DAG. Items in this contract are recorded in YAML list order. declared order, not a depends_on edge.",
      "contract": {
        "id": "nf.derivation.aonf",
        "path": "normal_forms/nf.derivation.aonf.yaml",
        "obligation_id": "aonf.refusal_inert_terminal_absorbing",
        "section": "lean4/Derivation/PrimitivePassage.lean",
        "declared_status": "upstream_theorem",
        "theory_status": "established",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.aonf.station_order_is_supplied_not_derived",
      "statement": "The contract declares obligation aonf.station_order_is_supplied_not_derived.",
      "assumptions": [
        "The node records the contract proof_obligations item and does not discharge it.",
        "certified_implies_authorized is false on the contract."
      ],
      "scope": "Contract nf.derivation.aonf, family derivation, obligation aonf.station_order_is_supplied_not_derived. Section is paper/primitive_difference_passage.md. This node does not discharge the obligation.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "declared_upstream",
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "normal_forms/nf.derivation.aonf.yaml",
        "wiki/nf.derivation.aonf.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.derivation.aonf.yaml",
          "sha256": "8377bd3c904f665b018531d029c166e7b222a1a37c68dd0c840638d6a2cb96be"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.derivation.aonf.md",
          "sha256": "0dde04e2ae6bcc92d7abafffccd78be5796ea1478e773f79e650a807bbbee65d"
        }
      ],
      "notes": "Contract identity status is draft. theory_status is established. contract_status is draft. verification_status is executable. verification_status executable does not change atlas status. Declared status declared_upstream still leaves the atlas status OPEN. The YAML item has no statement field. Upstream ref is 19L57G1. That ref is a pointer, not a proof artifact in this DAG. Items in this contract are recorded in YAML list order. declared order, not a depends_on edge.",
      "contract": {
        "id": "nf.derivation.aonf",
        "path": "normal_forms/nf.derivation.aonf.yaml",
        "obligation_id": "aonf.station_order_is_supplied_not_derived",
        "section": "paper/primitive_difference_passage.md",
        "declared_status": "declared_upstream",
        "theory_status": "established",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.apnf.indist_equivalence_theorem",
      "statement": "The contract declares obligation apnf.indist_equivalence_theorem.",
      "assumptions": [
        "The node records the contract proof_obligations item and does not discharge it.",
        "certified_implies_authorized is false on the contract."
      ],
      "scope": "Contract nf.derivation.apnf, family derivation, obligation apnf.indist_equivalence_theorem. Section is lean4/Derivation/Apartness.lean. This node does not discharge the obligation.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "upstream_theorem",
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "normal_forms/nf.derivation.apnf.yaml",
        "wiki/nf.derivation.apnf.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.derivation.apnf.yaml",
          "sha256": "fb00664ee3db10faeaf93e0220deab6c3a7e83d7b591b85f7478ddb88e65cbc2"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.derivation.apnf.md",
          "sha256": "5907024264fc0d92431aff1dde02c86b6be94354fd42a07459638a70798b1dfe"
        }
      ],
      "notes": "Contract identity status is draft. theory_status is established. contract_status is draft. verification_status is absent. verification_status absent does not change atlas status. Declared status upstream_theorem does not mean this DAG has a proof. Atlas status is OPEN. The YAML item has no statement field. Upstream ref is https://github.com/dbccpage/19L57G1/blob/f1d56c010e6ba10a3b9418bd7cc5953c067250f2/lean4/Derivation/Apartness.lean. That ref is a pointer, not a proof artifact in this DAG. Items in this contract are recorded in YAML list order. declared order, not a depends_on edge.",
      "contract": {
        "id": "nf.derivation.apnf",
        "path": "normal_forms/nf.derivation.apnf.yaml",
        "obligation_id": "apnf.indist_equivalence_theorem",
        "section": "lean4/Derivation/Apartness.lean",
        "declared_status": "upstream_theorem",
        "theory_status": "established",
        "contract_status": "draft",
        "verification_status": "absent"
      }
    },
    {
      "id": "obl.apnf.minimal_countermodel_exhaustion",
      "statement": "The contract declares obligation apnf.minimal_countermodel_exhaustion.",
      "assumptions": [
        "The node records the contract proof_obligations item and does not discharge it.",
        "certified_implies_authorized is false on the contract."
      ],
      "scope": "Contract nf.derivation.apnf, family derivation, obligation apnf.minimal_countermodel_exhaustion. Section is finite relation-table exhaustion; inspect the source enumeration bound. This node does not discharge the obligation.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "finite_computation",
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "normal_forms/nf.derivation.apnf.yaml",
        "wiki/nf.derivation.apnf.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.derivation.apnf.yaml",
          "sha256": "fb00664ee3db10faeaf93e0220deab6c3a7e83d7b591b85f7478ddb88e65cbc2"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.derivation.apnf.md",
          "sha256": "5907024264fc0d92431aff1dde02c86b6be94354fd42a07459638a70798b1dfe"
        }
      ],
      "notes": "Contract identity status is draft. theory_status is established. contract_status is draft. verification_status is absent. verification_status absent does not change atlas status. Declared status finite_computation names an upstream enumeration, which is not a Python test of this node. Atlas status is OPEN. The YAML item has no statement field. Upstream ref is https://github.com/dbccpage/19L57G1/blob/f1d56c010e6ba10a3b9418bd7cc5953c067250f2/code/derivation/apartness.py. That ref is a pointer, not a proof artifact in this DAG. Items in this contract are recorded in YAML list order. declared order, not a depends_on edge.",
      "contract": {
        "id": "nf.derivation.apnf",
        "path": "normal_forms/nf.derivation.apnf.yaml",
        "obligation_id": "apnf.minimal_countermodel_exhaustion",
        "section": "finite relation-table exhaustion; inspect the source enumeration bound",
        "declared_status": "finite_computation",
        "theory_status": "established",
        "contract_status": "draft",
        "verification_status": "absent"
      }
    },
    {
      "id": "obl.obnf.identification_always_collides",
      "statement": "The contract declares obligation obnf.identification_always_collides.",
      "assumptions": [
        "The node records the contract proof_obligations item and does not discharge it.",
        "certified_implies_authorized is false on the contract."
      ],
      "scope": "Contract nf.derivation.obnf, family derivation, obligation obnf.identification_always_collides. Section is paper/primitive_difference.md S3. This node does not discharge the obligation.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "upstream_theorem",
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "normal_forms/nf.derivation.obnf.yaml",
        "wiki/nf.derivation.obnf.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.derivation.obnf.yaml",
          "sha256": "1b45675af3eeecf88ba638754507bdcf178c2352e7f97ef540160b3ce5c3108e"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.derivation.obnf.md",
          "sha256": "2b324915765d8014dd58cc2323f2156b0adf0212073e53191a562fc465fc03e1"
        }
      ],
      "notes": "Contract identity status is draft. theory_status is established. contract_status is draft. verification_status is executable. verification_status executable does not change atlas status. Declared status upstream_theorem does not mean this DAG has a proof. Atlas status is OPEN. The YAML item has no statement field. Upstream ref is 19L57G1. That ref is a pointer, not a proof artifact in this DAG. Items in this contract are recorded in YAML list order. declared order, not a depends_on edge.",
      "contract": {
        "id": "nf.derivation.obnf",
        "path": "normal_forms/nf.derivation.obnf.yaml",
        "obligation_id": "obnf.identification_always_collides",
        "section": "paper/primitive_difference.md S3",
        "declared_status": "upstream_theorem",
        "theory_status": "established",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.obnf.collision_becomes_obstruction_under_irreflexivity",
      "statement": "The contract declares obligation obnf.collision_becomes_obstruction_under_irreflexivity.",
      "assumptions": [
        "The node records the contract proof_obligations item and does not discharge it.",
        "certified_implies_authorized is false on the contract."
      ],
      "scope": "Contract nf.derivation.obnf, family derivation, obligation obnf.collision_becomes_obstruction_under_irreflexivity. Section is paper/primitive_difference.md S3. This node does not discharge the obligation.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "upstream_theorem",
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "normal_forms/nf.derivation.obnf.yaml",
        "wiki/nf.derivation.obnf.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.derivation.obnf.yaml",
          "sha256": "1b45675af3eeecf88ba638754507bdcf178c2352e7f97ef540160b3ce5c3108e"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.derivation.obnf.md",
          "sha256": "2b324915765d8014dd58cc2323f2156b0adf0212073e53191a562fc465fc03e1"
        }
      ],
      "notes": "Contract identity status is draft. theory_status is established. contract_status is draft. verification_status is executable. verification_status executable does not change atlas status. Declared status upstream_theorem does not mean this DAG has a proof. Atlas status is OPEN. The YAML item has no statement field. Upstream ref is 19L57G1. That ref is a pointer, not a proof artifact in this DAG. Items in this contract are recorded in YAML list order. declared order, not a depends_on edge.",
      "contract": {
        "id": "nf.derivation.obnf",
        "path": "normal_forms/nf.derivation.obnf.yaml",
        "obligation_id": "obnf.collision_becomes_obstruction_under_irreflexivity",
        "section": "paper/primitive_difference.md S3",
        "declared_status": "upstream_theorem",
        "theory_status": "established",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.pdnf.irreflexivity_forces_distinctness",
      "statement": "The contract declares obligation pdnf.irreflexivity_forces_distinctness.",
      "assumptions": [
        "The node records the contract proof_obligations item and does not discharge it.",
        "certified_implies_authorized is false on the contract."
      ],
      "scope": "Contract nf.derivation.pdnf, family derivation, obligation pdnf.irreflexivity_forces_distinctness. Section is lean4/Derivation/PrimDiff.lean. This node does not discharge the obligation.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "upstream_theorem",
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "normal_forms/nf.derivation.pdnf.yaml",
        "wiki/nf.derivation.pdnf.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.derivation.pdnf.yaml",
          "sha256": "8970da903b8504d18b06c7b6dc87dcd0833efb68530ab1ae834c5f2c168abb9e"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.derivation.pdnf.md",
          "sha256": "663d0f19e7f7420fb11edc332488d2e2ece5f0ee10b75daedc87bc709640c664"
        }
      ],
      "notes": "Contract identity status is draft. theory_status is established. contract_status is draft. verification_status is executable. verification_status executable does not change atlas status. Declared status upstream_theorem does not mean this DAG has a proof. Atlas status is OPEN. The YAML item has no statement field. Upstream ref is 19L57G1. That ref is a pointer, not a proof artifact in this DAG. The contract non_claim says it does not close the upstream open obligations recorded under proof_obligations. Items in this contract are recorded in YAML list order. declared order, not a depends_on edge.",
      "contract": {
        "id": "nf.derivation.pdnf",
        "path": "normal_forms/nf.derivation.pdnf.yaml",
        "obligation_id": "pdnf.irreflexivity_forces_distinctness",
        "section": "lean4/Derivation/PrimDiff.lean",
        "declared_status": "upstream_theorem",
        "theory_status": "established",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.pdnf.no_witness_on_subsingleton",
      "statement": "The contract declares obligation pdnf.no_witness_on_subsingleton.",
      "assumptions": [
        "The node records the contract proof_obligations item and does not discharge it.",
        "certified_implies_authorized is false on the contract."
      ],
      "scope": "Contract nf.derivation.pdnf, family derivation, obligation pdnf.no_witness_on_subsingleton. Section is lean4/Derivation/PrimDiff.lean. This node does not discharge the obligation.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "upstream_theorem",
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "normal_forms/nf.derivation.pdnf.yaml",
        "wiki/nf.derivation.pdnf.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.derivation.pdnf.yaml",
          "sha256": "8970da903b8504d18b06c7b6dc87dcd0833efb68530ab1ae834c5f2c168abb9e"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.derivation.pdnf.md",
          "sha256": "663d0f19e7f7420fb11edc332488d2e2ece5f0ee10b75daedc87bc709640c664"
        }
      ],
      "notes": "Contract identity status is draft. theory_status is established. contract_status is draft. verification_status is executable. verification_status executable does not change atlas status. Declared status upstream_theorem does not mean this DAG has a proof. Atlas status is OPEN. The YAML item has no statement field. Upstream ref is 19L57G1. That ref is a pointer, not a proof artifact in this DAG. The contract non_claim says it does not close the upstream open obligations recorded under proof_obligations. Items in this contract are recorded in YAML list order. declared order, not a depends_on edge.",
      "contract": {
        "id": "nf.derivation.pdnf",
        "path": "normal_forms/nf.derivation.pdnf.yaml",
        "obligation_id": "pdnf.no_witness_on_subsingleton",
        "section": "lean4/Derivation/PrimDiff.lean",
        "declared_status": "upstream_theorem",
        "theory_status": "established",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.pdnf.two_element_realization_classification",
      "statement": "The contract declares obligation pdnf.two_element_realization_classification.",
      "assumptions": [
        "The node records the contract proof_obligations item and does not discharge it.",
        "certified_implies_authorized is false on the contract."
      ],
      "scope": "Contract nf.derivation.pdnf, family derivation, obligation pdnf.two_element_realization_classification. Section is lean4/Derivation/PrimDiff.lean. This node does not discharge the obligation.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "upstream_theorem",
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "normal_forms/nf.derivation.pdnf.yaml",
        "wiki/nf.derivation.pdnf.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.derivation.pdnf.yaml",
          "sha256": "8970da903b8504d18b06c7b6dc87dcd0833efb68530ab1ae834c5f2c168abb9e"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.derivation.pdnf.md",
          "sha256": "663d0f19e7f7420fb11edc332488d2e2ece5f0ee10b75daedc87bc709640c664"
        }
      ],
      "notes": "Contract identity status is draft. theory_status is established. contract_status is draft. verification_status is executable. verification_status executable does not change atlas status. Declared status upstream_theorem does not mean this DAG has a proof. Atlas status is OPEN. The YAML item has no statement field. Upstream ref is 19L57G1. That ref is a pointer, not a proof artifact in this DAG. The contract non_claim says it does not close the upstream open obligations recorded under proof_obligations. Items in this contract are recorded in YAML list order. declared order, not a depends_on edge.",
      "contract": {
        "id": "nf.derivation.pdnf",
        "path": "normal_forms/nf.derivation.pdnf.yaml",
        "obligation_id": "pdnf.two_element_realization_classification",
        "section": "lean4/Derivation/PrimDiff.lean",
        "declared_status": "upstream_theorem",
        "theory_status": "established",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.pdnf.horn_axiom_lattice_classification",
      "statement": "The contract declares obligation pdnf.horn_axiom_lattice_classification.",
      "assumptions": [
        "The node records the contract proof_obligations item and does not discharge it.",
        "certified_implies_authorized is false on the contract."
      ],
      "scope": "Contract nf.derivation.pdnf, family derivation, obligation pdnf.horn_axiom_lattice_classification. Section is S9. This node does not discharge the obligation.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "open_upstream",
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "normal_forms/nf.derivation.pdnf.yaml",
        "wiki/nf.derivation.pdnf.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.derivation.pdnf.yaml",
          "sha256": "8970da903b8504d18b06c7b6dc87dcd0833efb68530ab1ae834c5f2c168abb9e"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.derivation.pdnf.md",
          "sha256": "663d0f19e7f7420fb11edc332488d2e2ece5f0ee10b75daedc87bc709640c664"
        }
      ],
      "notes": "Contract identity status is draft. theory_status is established. contract_status is draft. verification_status is executable. verification_status executable does not change atlas status. Declared status open_upstream agrees that the contract leaves the item open. Atlas status is OPEN. The YAML item has no statement field. Upstream ref is 19L57G1. That ref is a pointer, not a proof artifact in this DAG. The contract non_claim says it does not close the upstream open obligations recorded under proof_obligations. Items in this contract are recorded in YAML list order. declared order, not a depends_on edge.",
      "contract": {
        "id": "nf.derivation.pdnf",
        "path": "normal_forms/nf.derivation.pdnf.yaml",
        "obligation_id": "pdnf.horn_axiom_lattice_classification",
        "section": "S9",
        "declared_status": "open_upstream",
        "theory_status": "established",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.pdnf.morphism_class_initiality",
      "statement": "The contract declares obligation pdnf.morphism_class_initiality.",
      "assumptions": [
        "The node records the contract proof_obligations item and does not discharge it.",
        "certified_implies_authorized is false on the contract."
      ],
      "scope": "Contract nf.derivation.pdnf, family derivation, obligation pdnf.morphism_class_initiality. Section is S9. This node does not discharge the obligation.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "open_upstream",
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "normal_forms/nf.derivation.pdnf.yaml",
        "wiki/nf.derivation.pdnf.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.derivation.pdnf.yaml",
          "sha256": "8970da903b8504d18b06c7b6dc87dcd0833efb68530ab1ae834c5f2c168abb9e"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.derivation.pdnf.md",
          "sha256": "663d0f19e7f7420fb11edc332488d2e2ece5f0ee10b75daedc87bc709640c664"
        }
      ],
      "notes": "Contract identity status is draft. theory_status is established. contract_status is draft. verification_status is executable. verification_status executable does not change atlas status. Declared status open_upstream agrees that the contract leaves the item open. Atlas status is OPEN. The YAML item has no statement field. Upstream ref is 19L57G1. That ref is a pointer, not a proof artifact in this DAG. The contract non_claim says it does not close the upstream open obligations recorded under proof_obligations. Items in this contract are recorded in YAML list order. declared order, not a depends_on edge.",
      "contract": {
        "id": "nf.derivation.pdnf",
        "path": "normal_forms/nf.derivation.pdnf.yaml",
        "obligation_id": "pdnf.morphism_class_initiality",
        "section": "S9",
        "declared_status": "open_upstream",
        "theory_status": "established",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.pdnf.proof_relevant_witness_types",
      "statement": "The contract declares obligation pdnf.proof_relevant_witness_types.",
      "assumptions": [
        "The node records the contract proof_obligations item and does not discharge it.",
        "certified_implies_authorized is false on the contract."
      ],
      "scope": "Contract nf.derivation.pdnf, family derivation, obligation pdnf.proof_relevant_witness_types. Section is S9. This node does not discharge the obligation.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "open_upstream",
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "normal_forms/nf.derivation.pdnf.yaml",
        "wiki/nf.derivation.pdnf.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.derivation.pdnf.yaml",
          "sha256": "8970da903b8504d18b06c7b6dc87dcd0833efb68530ab1ae834c5f2c168abb9e"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.derivation.pdnf.md",
          "sha256": "663d0f19e7f7420fb11edc332488d2e2ece5f0ee10b75daedc87bc709640c664"
        }
      ],
      "notes": "Contract identity status is draft. theory_status is established. contract_status is draft. verification_status is executable. verification_status executable does not change atlas status. Declared status open_upstream agrees that the contract leaves the item open. Atlas status is OPEN. The YAML item has no statement field. Upstream ref is 19L57G1. That ref is a pointer, not a proof artifact in this DAG. The contract non_claim says it does not close the upstream open obligations recorded under proof_obligations. Items in this contract are recorded in YAML list order. declared order, not a depends_on edge.",
      "contract": {
        "id": "nf.derivation.pdnf",
        "path": "normal_forms/nf.derivation.pdnf.yaml",
        "obligation_id": "pdnf.proof_relevant_witness_types",
        "section": "S9",
        "declared_status": "open_upstream",
        "theory_status": "established",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    }
  ]
}

```

## `atlas/archive/080_simplex_normal_forms_source/dag/derivations/corpus/05-measure/nodes.json`

- original: `atlas/archive/080_simplex_normal_forms_source/dag/derivations/corpus/05-measure/nodes.json`
- sha256: `20504c80f1a082a2ec8782e2bce14f73c72575f4839890d978e8cc106c4145cf`
- words: 1760

```json
{
  "slice": "05-measure",
  "nodes": [
    {
      "id": "obl.rpnf.replay_is_deterministic",
      "statement": "The contract declares obligation rpnf.replay_is_deterministic.",
      "assumptions": [
        "The node records the contract proof_obligations item and does not discharge it.",
        "certified_implies_authorized is false on the contract."
      ],
      "scope": "Contract nf.derivation.rpnf, family derivation, obligation rpnf.replay_is_deterministic. Section is lean4/Derivation/PrimitivePassage.lean. This node does not discharge the obligation.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "upstream_theorem",
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "normal_forms/nf.derivation.rpnf.yaml",
        "wiki/nf.derivation.rpnf.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.derivation.rpnf.yaml",
          "sha256": "9963dca8a01c7a92c5a22035a1412fc20f650461a7dad4d1c2101e7732e1c99b"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.derivation.rpnf.md",
          "sha256": "4bc7978600a8538df513691f646e3991d2b83bbd80fa9f9c83ed7e8cd0f42510"
        }
      ],
      "notes": "Contract identity status is draft. theory_status is established. contract_status is draft. verification_status is executable. verification_status executable does not change atlas status. Declared status upstream_theorem does not mean this DAG has a proof. Atlas status is OPEN. The YAML item has no statement field. Upstream ref is 19L57G1. That ref is a pointer, not a proof artifact in this DAG. Items in this contract are recorded in YAML list order. declared order, not a depends_on edge.",
      "contract": {
        "id": "nf.derivation.rpnf",
        "path": "normal_forms/nf.derivation.rpnf.yaml",
        "obligation_id": "rpnf.replay_is_deterministic",
        "section": "lean4/Derivation/PrimitivePassage.lean",
        "declared_status": "upstream_theorem",
        "theory_status": "established",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.rpnf.presentation_is_not_admission",
      "statement": "The contract declares obligation rpnf.presentation_is_not_admission.",
      "assumptions": [
        "The node records the contract proof_obligations item and does not discharge it.",
        "certified_implies_authorized is false on the contract."
      ],
      "scope": "Contract nf.derivation.rpnf, family derivation, obligation rpnf.presentation_is_not_admission. Section is paper/paper.md. This node does not discharge the obligation.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "upstream_theorem",
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "normal_forms/nf.derivation.rpnf.yaml",
        "wiki/nf.derivation.rpnf.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.derivation.rpnf.yaml",
          "sha256": "9963dca8a01c7a92c5a22035a1412fc20f650461a7dad4d1c2101e7732e1c99b"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.derivation.rpnf.md",
          "sha256": "4bc7978600a8538df513691f646e3991d2b83bbd80fa9f9c83ed7e8cd0f42510"
        }
      ],
      "notes": "Contract identity status is draft. theory_status is established. contract_status is draft. verification_status is executable. verification_status executable does not change atlas status. Declared status upstream_theorem does not mean this DAG has a proof. Atlas status is OPEN. The YAML item has no statement field. Upstream ref is 19L57G1. That ref is a pointer, not a proof artifact in this DAG. Items in this contract are recorded in YAML list order. declared order, not a depends_on edge.",
      "contract": {
        "id": "nf.derivation.rpnf",
        "path": "normal_forms/nf.derivation.rpnf.yaml",
        "obligation_id": "rpnf.presentation_is_not_admission",
        "section": "paper/paper.md",
        "declared_status": "upstream_theorem",
        "theory_status": "established",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.rpnf.reading_of_admission_unresolved",
      "statement": "The contract declares obligation rpnf.reading_of_admission_unresolved.",
      "assumptions": [
        "The node records the contract proof_obligations item and does not discharge it.",
        "certified_implies_authorized is false on the contract."
      ],
      "scope": "Contract nf.derivation.rpnf, family derivation, obligation rpnf.reading_of_admission_unresolved. Section is paper/paper.md. This node does not discharge the obligation.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "open_upstream",
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "normal_forms/nf.derivation.rpnf.yaml",
        "wiki/nf.derivation.rpnf.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.derivation.rpnf.yaml",
          "sha256": "9963dca8a01c7a92c5a22035a1412fc20f650461a7dad4d1c2101e7732e1c99b"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.derivation.rpnf.md",
          "sha256": "4bc7978600a8538df513691f646e3991d2b83bbd80fa9f9c83ed7e8cd0f42510"
        }
      ],
      "notes": "Contract identity status is draft. theory_status is established. contract_status is draft. verification_status is executable. verification_status executable does not change atlas status. Declared status open_upstream agrees that the contract leaves the item open. Atlas status is OPEN. The YAML item has no statement field. Upstream ref is 19L57G1. That ref is a pointer, not a proof artifact in this DAG. Items in this contract are recorded in YAML list order. declared order, not a depends_on edge.",
      "contract": {
        "id": "nf.derivation.rpnf",
        "path": "normal_forms/nf.derivation.rpnf.yaml",
        "obligation_id": "rpnf.reading_of_admission_unresolved",
        "section": "paper/paper.md",
        "declared_status": "open_upstream",
        "theory_status": "established",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.scnf.first_separation_costs_two_items",
      "statement": "The contract declares obligation scnf.first_separation_costs_two_items.",
      "assumptions": [
        "The node records the contract proof_obligations item and does not discharge it.",
        "certified_implies_authorized is false on the contract."
      ],
      "scope": "Contract nf.derivation.scnf, family derivation, obligation scnf.first_separation_costs_two_items. Section is paper/paper.md. This node does not discharge the obligation.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "upstream_theorem",
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "normal_forms/nf.derivation.scnf.yaml",
        "wiki/nf.derivation.scnf.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.derivation.scnf.yaml",
          "sha256": "d2a36fa81795e637df65a215407b1ce6f0bbd6b93ba3419dae830e24ab542480"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.derivation.scnf.md",
          "sha256": "8b38a872a758f3fb3c45d30301220385fefac18af48f4669bc4dbe07d27b8609"
        }
      ],
      "notes": "Contract identity status is draft. theory_status is established. contract_status is draft. verification_status is executable. verification_status executable does not change atlas status. Declared status upstream_theorem does not mean this DAG has a proof. Atlas status is OPEN. The YAML item has no statement field. Upstream ref is 19L57G1. That ref is a pointer, not a proof artifact in this DAG. Items in this contract are recorded in YAML list order. declared order, not a depends_on edge.",
      "contract": {
        "id": "nf.derivation.scnf",
        "path": "normal_forms/nf.derivation.scnf.yaml",
        "obligation_id": "scnf.first_separation_costs_two_items",
        "section": "paper/paper.md",
        "declared_status": "upstream_theorem",
        "theory_status": "established",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.scnf.item_count_measure_admits_tied_minimizers",
      "statement": "The contract declares obligation scnf.item_count_measure_admits_tied_minimizers.",
      "assumptions": [
        "The node records the contract proof_obligations item and does not discharge it.",
        "certified_implies_authorized is false on the contract."
      ],
      "scope": "Contract nf.derivation.scnf, family derivation, obligation scnf.item_count_measure_admits_tied_minimizers. Section is paper/paper.md. This node does not discharge the obligation.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "upstream_theorem",
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "normal_forms/nf.derivation.scnf.yaml",
        "wiki/nf.derivation.scnf.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.derivation.scnf.yaml",
          "sha256": "d2a36fa81795e637df65a215407b1ce6f0bbd6b93ba3419dae830e24ab542480"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.derivation.scnf.md",
          "sha256": "8b38a872a758f3fb3c45d30301220385fefac18af48f4669bc4dbe07d27b8609"
        }
      ],
      "notes": "Contract identity status is draft. theory_status is established. contract_status is draft. verification_status is executable. verification_status executable does not change atlas status. Declared status upstream_theorem does not mean this DAG has a proof. Atlas status is OPEN. The YAML item has no statement field. Upstream ref is 19L57G1. That ref is a pointer, not a proof artifact in this DAG. Items in this contract are recorded in YAML list order. declared order, not a depends_on edge.",
      "contract": {
        "id": "nf.derivation.scnf",
        "path": "normal_forms/nf.derivation.scnf.yaml",
        "obligation_id": "scnf.item_count_measure_admits_tied_minimizers",
        "section": "paper/paper.md",
        "declared_status": "upstream_theorem",
        "theory_status": "established",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.scnf.lexicographic_measure_is_unique_up_to_isomorphism",
      "statement": "The contract declares obligation scnf.lexicographic_measure_is_unique_up_to_isomorphism.",
      "assumptions": [
        "The node records the contract proof_obligations item and does not discharge it.",
        "certified_implies_authorized is false on the contract."
      ],
      "scope": "Contract nf.derivation.scnf, family derivation, obligation scnf.lexicographic_measure_is_unique_up_to_isomorphism. Section is paper/paper.md. This node does not discharge the obligation.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "upstream_theorem",
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "normal_forms/nf.derivation.scnf.yaml",
        "wiki/nf.derivation.scnf.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.derivation.scnf.yaml",
          "sha256": "d2a36fa81795e637df65a215407b1ce6f0bbd6b93ba3419dae830e24ab542480"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.derivation.scnf.md",
          "sha256": "8b38a872a758f3fb3c45d30301220385fefac18af48f4669bc4dbe07d27b8609"
        }
      ],
      "notes": "Contract identity status is draft. theory_status is established. contract_status is draft. verification_status is executable. verification_status executable does not change atlas status. Declared status upstream_theorem does not mean this DAG has a proof. Atlas status is OPEN. The YAML item has no statement field. Upstream ref is 19L57G1. That ref is a pointer, not a proof artifact in this DAG. Items in this contract are recorded in YAML list order. declared order, not a depends_on edge.",
      "contract": {
        "id": "nf.derivation.scnf",
        "path": "normal_forms/nf.derivation.scnf.yaml",
        "obligation_id": "scnf.lexicographic_measure_is_unique_up_to_isomorphism",
        "section": "paper/paper.md",
        "declared_status": "upstream_theorem",
        "theory_status": "established",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.scnf.measures_are_declared_not_derived",
      "statement": "The contract declares obligation scnf.measures_are_declared_not_derived.",
      "assumptions": [
        "The node records the contract proof_obligations item and does not discharge it.",
        "certified_implies_authorized is false on the contract."
      ],
      "scope": "Contract nf.derivation.scnf, family derivation, obligation scnf.measures_are_declared_not_derived. Section is paper/paper.md. This node does not discharge the obligation.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "declared_upstream",
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "normal_forms/nf.derivation.scnf.yaml",
        "wiki/nf.derivation.scnf.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.derivation.scnf.yaml",
          "sha256": "d2a36fa81795e637df65a215407b1ce6f0bbd6b93ba3419dae830e24ab542480"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.derivation.scnf.md",
          "sha256": "8b38a872a758f3fb3c45d30301220385fefac18af48f4669bc4dbe07d27b8609"
        }
      ],
      "notes": "Contract identity status is draft. theory_status is established. contract_status is draft. verification_status is executable. verification_status executable does not change atlas status. Declared status declared_upstream still leaves the atlas status OPEN. The YAML item has no statement field. Upstream ref is 19L57G1. That ref is a pointer, not a proof artifact in this DAG. Items in this contract are recorded in YAML list order. declared order, not a depends_on edge.",
      "contract": {
        "id": "nf.derivation.scnf",
        "path": "normal_forms/nf.derivation.scnf.yaml",
        "obligation_id": "scnf.measures_are_declared_not_derived",
        "section": "paper/paper.md",
        "declared_status": "declared_upstream",
        "theory_status": "established",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.sernf.split_retraction_identity",
      "statement": "The contract declares obligation sernf.split_retraction_identity.",
      "assumptions": [
        "The node records the contract proof_obligations item and does not discharge it.",
        "certified_implies_authorized is false on the contract."
      ],
      "scope": "Contract nf.derivation.sernf, family derivation, obligation sernf.split_retraction_identity. Section is grammar/sn.ebnf. This node does not discharge the obligation.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "upstream_theorem",
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "normal_forms/nf.derivation.sernf.yaml",
        "wiki/nf.derivation.sernf.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.derivation.sernf.yaml",
          "sha256": "ee0b2cd28efd382d27ef107e3e7b2da00bedb15cced7687adff2f075699aa4c0"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.derivation.sernf.md",
          "sha256": "c3e86dd437c6eef6c26d43ebd4603d470cf850973279171be5db1fc68d138c2d"
        }
      ],
      "notes": "Contract identity status is draft. theory_status is established. contract_status is draft. verification_status is executable. verification_status executable does not change atlas status. Declared status upstream_theorem does not mean this DAG has a proof. Atlas status is OPEN. The YAML item has no statement field. Upstream ref is 002_s_n. That ref is a pointer, not a proof artifact in this DAG.",
      "contract": {
        "id": "nf.derivation.sernf",
        "path": "normal_forms/nf.derivation.sernf.yaml",
        "obligation_id": "sernf.split_retraction_identity",
        "section": "grammar/sn.ebnf",
        "declared_status": "upstream_theorem",
        "theory_status": "established",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "src.derivation.plan_01_wdp_obnf",
      "statement": "docs/plans/plan_01_wdp_obnf_micro_kernel.md says the WDP and OBNF witness micro-kernel is implemented and merged in PR 12 at commit db4150f, with normal_forms/ir_kernel.py and tests/test_ir_kernel.py. That implementation claim is not a proof of the open contract obligations, and this node is not a DAG dependency.",
      "assumptions": [
        "The plan markdown is a historical completion note.",
        "A plan file is not a proof.",
        "certified_implies_authorized is false."
      ],
      "scope": "Prose in docs/plans/plan_01_wdp_obnf_micro_kernel.md about a merged Python micro-kernel for WDNF, PDNF, and OBNF checks. It does not discharge wdnf.support_size_floor, the PDNF obligations, or the OBNF obligations.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "docs/plans/plan_01_wdp_obnf_micro_kernel.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/plans/plan_01_wdp_obnf_micro_kernel.md",
          "sha256": "8221cb194d5a165b07318c6a166dc1c785fba27faaadce006bc42b36cd074dc2"
        }
      ],
      "notes": "The plan describes support-size, irreflexivity, witness, and collision checks, and it says those checks were implemented. Those sentences are not entered as tested or proved. python_tests stays empty because this intake did not run the named tests and a plan is not a test receipt. This node is not a DAG dependency. AuthorityEffect is None.",
      "contract": null
    },
    {
      "id": "src.derivation.plan_02_subsumption",
      "statement": "docs/plans/plan_02_subsumption_lattice.md says the subsumption lattice and dead-check elimination pass are implemented and merged in PR 13 at commit d0e834c, including a derivation chain from nf.derivation.apnf through nf.wdp.wdnf to nf.derivation.pdnf and a transport chain from nf.derivation.sernf. That implementation claim is not a proof of the open contract obligations, and this node is not a DAG dependency.",
      "assumptions": [
        "The plan markdown is a historical completion note.",
        "A plan file is not a proof.",
        "certified_implies_authorized is false."
      ],
      "scope": "Prose in docs/plans/plan_02_subsumption_lattice.md. The stated poset is not a depends_on edge among obligation nodes.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "docs/plans/plan_02_subsumption_lattice.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/plans/plan_02_subsumption_lattice.md",
          "sha256": "9f198abc18a1e7969e347f4d6df9dfde67b06ff82148b686c4cfab2de2c1084e"
        }
      ],
      "notes": "The plan states a subsumption order and says the pass was implemented and merged. That order is not copied into depends_on. declared order, not a depends_on edge. This node is not a DAG dependency. AuthorityEffect is None.",
      "contract": null
    }
  ]
}

```

## `atlas/archive/080_simplex_normal_forms_source/dag/derivations/corpus/06-representation/nodes.json`

- original: `atlas/archive/080_simplex_normal_forms_source/dag/derivations/corpus/06-representation/nodes.json`
- sha256: `0a67bb39d141ef3b9855bf49720955ee2b50836c34a016ea6793915ddbeb5a10`
- words: 1416

```json
{
  "slice": "06-representation",
  "nodes": [
    {
      "id": "obl.tsnf.boundary_nilpotence_identity",
      "statement": "The contract nf.coda.tsnf declares obligation tsnf.boundary_nilpotence_identity with status machine_checked. Boundary of boundary vanishes identically on any oriented k-simplex",
      "assumptions": [
        "the obligation text is the declaration in the contract file"
      ],
      "scope": "Declared obligation tsnf.boundary_nilpotence_identity in nf.coda.tsnf. This row does not supply a proof.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "machine_checked",
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "normal_forms/nf.coda.tsnf.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.coda.tsnf.yaml",
          "sha256": "258198b224be21d9f13a4b5b1639161553441f11119ab474aeab0b795beccfa6"
        }
      ],
      "notes": "Does not discharge the obligation. Atlas status stays OPEN. verification_status executable does not discharge the obligation. Declared status machine_checked cites an external Lean file and is not a local proof. The named ref is not a source anchor and is not a proof in this intake.",
      "contract": {
        "id": "nf.coda.tsnf",
        "path": "normal_forms/nf.coda.tsnf.yaml",
        "obligation_id": "tsnf.boundary_nilpotence_identity",
        "section": null,
        "declared_status": "machine_checked",
        "theory_status": "established",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.tsnf.euler_poincare_invariance",
      "statement": "The contract nf.coda.tsnf declares obligation tsnf.euler_poincare_invariance with status open_proof_obligation. Formal proof pending integration into repo NormalFormsCore target",
      "assumptions": [
        "the obligation text is the declaration in the contract file"
      ],
      "scope": "Declared obligation tsnf.euler_poincare_invariance in nf.coda.tsnf. This row does not supply a proof.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "open_proof_obligation",
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "normal_forms/nf.coda.tsnf.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.coda.tsnf.yaml",
          "sha256": "258198b224be21d9f13a4b5b1639161553441f11119ab474aeab0b795beccfa6"
        }
      ],
      "notes": "Does not discharge the obligation. Atlas status stays OPEN. verification_status executable does not discharge the obligation. The named ref is not a source anchor and is not a proof in this intake.",
      "contract": {
        "id": "nf.coda.tsnf",
        "path": "normal_forms/nf.coda.tsnf.yaml",
        "obligation_id": "tsnf.euler_poincare_invariance",
        "section": null,
        "declared_status": "open_proof_obligation",
        "theory_status": "established",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.ascnf.sheaf_gluing_exactness",
      "statement": "The contract nf.ai.ascnf declares obligation ascnf.sheaf_gluing_exactness with status theorem_shaped.",
      "assumptions": [
        "the obligation text is the declaration in the contract file"
      ],
      "scope": "Declared obligation ascnf.sheaf_gluing_exactness in nf.ai.ascnf. This row does not supply a proof.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "theorem_shaped",
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "normal_forms/nf.ai.ascnf.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.ai.ascnf.yaml",
          "sha256": "b6fe00287af80ca80ab706ff4c0d12df9d501a8f0646041e148d85435ecc6778"
        }
      ],
      "notes": "Does not discharge the obligation. The obligation entry has no statement, section, or ref.",
      "contract": {
        "id": "nf.ai.ascnf",
        "path": "normal_forms/nf.ai.ascnf.yaml",
        "obligation_id": "ascnf.sheaf_gluing_exactness",
        "section": null,
        "declared_status": "theorem_shaped",
        "theory_status": "proposed",
        "contract_status": "draft",
        "verification_status": "absent"
      }
    },
    {
      "id": "obl.bssnf.holonomy_soundness",
      "statement": "The contract nf.fsp.bssnf declares obligation bssnf.holonomy_soundness at section 4. Binary graph switching with status theorem_shaped.",
      "assumptions": [
        "the obligation text is the declaration in the contract file"
      ],
      "scope": "Declared obligation bssnf.holonomy_soundness in nf.fsp.bssnf. This row does not supply a proof.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "theorem_shaped",
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "normal_forms/nf.fsp.bssnf.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.fsp.bssnf.yaml",
          "sha256": "c58d8d4c63f5cd584f14e8250cf9c8b8df896b1b9e3b7a0fcd35dc03249a4ebb"
        }
      ],
      "notes": "Does not discharge the obligation. The named ref is not a source anchor and is not a proof in this intake.",
      "contract": {
        "id": "nf.fsp.bssnf",
        "path": "normal_forms/nf.fsp.bssnf.yaml",
        "obligation_id": "bssnf.holonomy_soundness",
        "section": "4. Binary graph switching",
        "declared_status": "theorem_shaped",
        "theory_status": "proposed",
        "contract_status": "draft",
        "verification_status": "absent"
      }
    },
    {
      "id": "obl.micnf.involution_cancellation_soundness",
      "statement": "The contract nf.fsp.micnf declares obligation micnf.involution_cancellation_soundness at section Meron pairing gate with status theorem_shaped.",
      "assumptions": [
        "the obligation text is the declaration in the contract file"
      ],
      "scope": "Declared obligation micnf.involution_cancellation_soundness in nf.fsp.micnf. This row does not supply a proof.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "theorem_shaped",
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "normal_forms/nf.fsp.micnf.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.fsp.micnf.yaml",
          "sha256": "802d583eefe3c46327b60fee38241299223233bdc3c8a0c678ba53677df29cdf"
        }
      ],
      "notes": "Does not discharge the obligation. The named ref is not a source anchor and is not a proof in this intake.",
      "contract": {
        "id": "nf.fsp.micnf",
        "path": "normal_forms/nf.fsp.micnf.yaml",
        "obligation_id": "micnf.involution_cancellation_soundness",
        "section": "Meron pairing gate",
        "declared_status": "theorem_shaped",
        "theory_status": "proposed",
        "contract_status": "draft",
        "verification_status": "absent"
      }
    },
    {
      "id": "obl.mssn.split_extension_retraction",
      "statement": "The contract nf.mssn.mssnf declares obligation mssn.split_extension_retraction at section 13.1 (chain-retraction obstruction) with status theorem_shaped.",
      "assumptions": [
        "the obligation text is the declaration in the contract file"
      ],
      "scope": "Declared obligation mssn.split_extension_retraction in nf.mssn.mssnf. This row does not supply a proof.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "theorem_shaped",
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "normal_forms/nf.mssn.mssnf.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.mssn.mssnf.yaml",
          "sha256": "416cd66069f1f129cb1da6775945fd2ace9374196bf5b276468ba19d4a78b37b"
        }
      ],
      "notes": "Does not discharge the obligation. Atlas status stays OPEN. verification_status executable does not discharge the obligation. The named ref is not a source anchor and is not a proof in this intake.",
      "contract": {
        "id": "nf.mssn.mssnf",
        "path": "normal_forms/nf.mssn.mssnf.yaml",
        "obligation_id": "mssn.split_extension_retraction",
        "section": "13.1 (chain-retraction obstruction)",
        "declared_status": "theorem_shaped",
        "theory_status": "proposed",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.mssn.rent_rule_diagonal_avoidance",
      "statement": "The contract nf.mssn.mssnf declares obligation mssn.rent_rule_diagonal_avoidance at section 15 (repair obligations; no general diagonal-avoidance theorem claimed) with status theorem_shaped.",
      "assumptions": [
        "the obligation text is the declaration in the contract file"
      ],
      "scope": "Declared obligation mssn.rent_rule_diagonal_avoidance in nf.mssn.mssnf. This row does not supply a proof.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "theorem_shaped",
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "normal_forms/nf.mssn.mssnf.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.mssn.mssnf.yaml",
          "sha256": "416cd66069f1f129cb1da6775945fd2ace9374196bf5b276468ba19d4a78b37b"
        }
      ],
      "notes": "Does not discharge the obligation. Atlas status stays OPEN. verification_status executable does not discharge the obligation. The named ref is not a source anchor and is not a proof in this intake. The section text says no general diagonal-avoidance theorem is claimed.",
      "contract": {
        "id": "nf.mssn.mssnf",
        "path": "normal_forms/nf.mssn.mssnf.yaml",
        "obligation_id": "mssn.rent_rule_diagonal_avoidance",
        "section": "15 (repair obligations; no general diagonal-avoidance theorem claimed)",
        "declared_status": "theorem_shaped",
        "theory_status": "proposed",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.mssn.syntactic_firewall_soundness",
      "statement": "The contract nf.mssn.mssnf declares obligation mssn.syntactic_firewall_soundness at section 14 (grammar recognition and its semantic limits) with status theorem_shaped.",
      "assumptions": [
        "the obligation text is the declaration in the contract file"
      ],
      "scope": "Declared obligation mssn.syntactic_firewall_soundness in nf.mssn.mssnf. This row does not supply a proof.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "theorem_shaped",
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "normal_forms/nf.mssn.mssnf.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.mssn.mssnf.yaml",
          "sha256": "416cd66069f1f129cb1da6775945fd2ace9374196bf5b276468ba19d4a78b37b"
        }
      ],
      "notes": "Does not discharge the obligation. Atlas status stays OPEN. verification_status executable does not discharge the obligation. The named ref is not a source anchor and is not a proof in this intake.",
      "contract": {
        "id": "nf.mssn.mssnf",
        "path": "normal_forms/nf.mssn.mssnf.yaml",
        "obligation_id": "mssn.syntactic_firewall_soundness",
        "section": "14 (grammar recognition and its semantic limits)",
        "declared_status": "theorem_shaped",
        "theory_status": "proposed",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.mssn.radical_void_container_refusal",
      "statement": "The contract nf.mssn.mssnf declares obligation mssn.radical_void_container_refusal at section 1 (input distinctions; no object-level void-generation theorem) with status theorem_shaped.",
      "assumptions": [
        "the obligation text is the declaration in the contract file"
      ],
      "scope": "Declared obligation mssn.radical_void_container_refusal in nf.mssn.mssnf. This row does not supply a proof.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "theorem_shaped",
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "normal_forms/nf.mssn.mssnf.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.mssn.mssnf.yaml",
          "sha256": "416cd66069f1f129cb1da6775945fd2ace9374196bf5b276468ba19d4a78b37b"
        }
      ],
      "notes": "Does not discharge the obligation. Atlas status stays OPEN. verification_status executable does not discharge the obligation. The named ref is not a source anchor and is not a proof in this intake.",
      "contract": {
        "id": "nf.mssn.mssnf",
        "path": "normal_forms/nf.mssn.mssnf.yaml",
        "obligation_id": "mssn.radical_void_container_refusal",
        "section": "1 (input distinctions; no object-level void-generation theorem)",
        "declared_status": "theorem_shaped",
        "theory_status": "proposed",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "src.representation.plan_completion_not_contract_proof",
      "statement": "docs/plans/plan_of_plans.md states that the four-plan NF-IR implementation was completed at dffdb87 and that PR #5 through PR #15 are committed, verified (Ran 44 tests in 31.448s — OK), merged, and synced to origin/main. docs/plans/plan_03_operadic_wiring_compiler.md states that the operadic wiring compiler was implemented and merged in PR #14 (ce90d22). docs/plans/plan_04_multi_target_lowering.md states that multi-target lowering was implemented and merged in PR #15 (dffdb87) and that one kernel spec compiles to three executable targets, including a representation_transport mode. nf.compilation.cpnf has no proof_obligations and its identity block does not set theory_status or verification_status. nf.coda.mur_transport has verification_status absent and no proof_obligations. Those plan sentences are not a discharged compilation or transport proof.",
      "assumptions": [
        "the completion sentences are the current-status lines in the three plan files",
        "a plan is not a proof obligation and is not a depends_on edge"
      ],
      "scope": "The three named plan files against the proof_obligations of the thirteen contracts in this slice. The 44-test sentence is quoted from the plan. Those tests were not run for this intake.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/05-representation-compilation-and-derivation.md"
      ],
      "sources": [
        "docs/plans/plan_of_plans.md",
        "docs/plans/plan_03_operadic_wiring_compiler.md",
        "docs/plans/plan_04_multi_target_lowering.md",
        "normal_forms/nf.compilation.cpnf.yaml",
        "normal_forms/nf.coda.mur_transport.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/plans/plan_of_plans.md",
          "sha256": "318cf5f543eb97f5a11c0200063b71eaad3ab499f446a5a57e5b63f2d68c24a1"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/plans/plan_03_operadic_wiring_compiler.md",
          "sha256": "ce58fee304ccdc031194cee06911bf1c12c4374051323a2702f89f6ce08cd227"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/plans/plan_04_multi_target_lowering.md",
          "sha256": "1abe41316357cf8bc6d48deb5f17f01b00dabe994f87857d6d0b80e94a6979f7"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.compilation.cpnf.yaml",
          "sha256": "9602446262a90cb5d9f1780ae07e9179e1b729772d4bbd6719eb513977defadc"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.coda.mur_transport.yaml",
          "sha256": "4022276284f3a7b2942757c5e3aa6615aec0d274f45410c934262ca7a22c1e17"
        }
      ],
      "notes": "Does not discharge a contract obligation. A plan is not a proof and not a depends_on edge. The transport law and the loss ledger are not authorization. AuthorityEffect: None. certified_implies_authorized: false."
    }
  ]
}

```

## `atlas/archive/080_simplex_normal_forms_source/dag/derivations/corpus/07-physics-cdt/nodes.json`

- original: `atlas/archive/080_simplex_normal_forms_source/dag/derivations/corpus/07-physics-cdt/nodes.json`
- sha256: `6a12614708ed2f8acbe77230695ca3471c89f7f5ee5af4e7bf7263d6f434127f`
- words: 630

```json
{
  "slice": "07-physics-cdt",
  "nodes": [
    {
      "id": "src.physics.bqnf_fsign_wiki_formal_statement",
      "statement": "The wiki page presents its canonical YAML as normal_forms/nf.physics.bqnf_fsign.yaml, and that dump says the BQNF-FSIGN formal statement supports exact pairwise cancellation under a verified 4-axiom involution. Both contract copies say the same sentence proves exact pairwise cancellation. The two contract files have one id and one hash, so this is a wiki-versus-contract wording disagreement, not a second obligation set.",
      "assumptions": [
        "the compared texts are the local contract files and the second YAML fence in the local wiki page",
        "folded YAML whitespace is collapsed only in this statement"
      ],
      "scope": "Wording of definition.formal_statement only. No theorem, test, or proof obligation is claimed. The physics narrative on the wiki page is not a proof.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/06-simplicial-physical-and-motion-contracts.md"
      ],
      "sources": [
        "normal_forms/nf.physics.bqnf_fsign.yaml",
        "normal_forms/bqnf/bqnf_fsign_contract.yaml",
        "wiki/nf.physics.bqnf_fsign.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.physics.bqnf_fsign.yaml",
          "sha256": "d41ecc96978fb4c92fa9a3e831bd6819e7bb748ba6256839f16723701f9eb126"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/bqnf/bqnf_fsign_contract.yaml",
          "sha256": "d41ecc96978fb4c92fa9a3e831bd6819e7bb748ba6256839f16723701f9eb126"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.physics.bqnf_fsign.md",
          "sha256": "c8f06fb7e5e20dcf36bfa0ca0c8e2b94d8842cd3beb6cf16dfc3014d6fe71383"
        }
      ],
      "notes": "Does not discharge an obligation. No proof_obligations key is present. The contract verification_status executable is not a discharge. theory_status experimental stays in the contract object. Both contract paths share id nf.physics.bqnf_fsign and the hash above, so src.physics.bqnf_fsign_bytes is not used. Family is representation. wiki/nf.change.bqnf_fermion_sign.md is not a source. AuthorityEffect is None and certified_implies_authorized is false.",
      "contract": {
        "id": "nf.physics.bqnf_fsign",
        "path": "normal_forms/nf.physics.bqnf_fsign.yaml",
        "obligation_id": null,
        "section": null,
        "declared_status": null,
        "theory_status": "experimental",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "src.physics.bqnf_regge_wiki_nonclaim",
      "statement": "The wiki page presents its canonical YAML as normal_forms/nf.physics.bqnf_regge.yaml, and that dump says the form does not ensure under declared assumptions O(1) repair for global topological changes or black hole horizon transitions. The contract says it does not guarantee O(1) repair for global topological changes or black hole horizon transitions. This is a wording disagreement, not a proof.",
      "assumptions": [
        "the compared texts are the local contract file and the canonical YAML fence in the local wiki page"
      ],
      "scope": "One non_claims bullet only. No theorem, test, or proof obligation is claimed. The physics narrative on the wiki page is not a proof.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/06-simplicial-physical-and-motion-contracts.md"
      ],
      "sources": [
        "normal_forms/nf.physics.bqnf_regge.yaml",
        "wiki/nf.physics.bqnf_regge.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.physics.bqnf_regge.yaml",
          "sha256": "00d85868cdb8d8a4582091b4ad6dbdd9fb171cae5a7665734f6acca47e4f2ad0"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.physics.bqnf_regge.md",
          "sha256": "448ea31ab3d63f3acc8731d1be1645f2672bcd7b5909d9492e642c9e424d7d60"
        }
      ],
      "notes": "Does not discharge an obligation. No proof_obligations key is present. theory_status admitted stays in the contract object. AuthorityEffect is None and certified_implies_authorized is false.",
      "contract": {
        "id": "nf.physics.bqnf_regge",
        "path": "normal_forms/nf.physics.bqnf_regge.yaml",
        "obligation_id": null,
        "section": null,
        "declared_status": null,
        "theory_status": "admitted",
        "contract_status": "draft",
        "verification_status": "absent"
      }
    },
    {
      "id": "src.physics.lorentzian_cdt_wiki_nonclaim",
      "statement": "The wiki page presents its canonical YAML as normal_forms/nf.physics.lorentzian_cdt.yaml, and that dump says the form does not support that discrete CDT converges to continuous 4D de Sitter spacetime without quantum Monte Carlo infinite volume limits. The contract says it does not prove that discrete CDT converges to continuous 4D de Sitter spacetime without quantum Monte Carlo infinite volume limits. This is a wording disagreement, not a proof.",
      "assumptions": [
        "the compared texts are the local contract file and the canonical YAML fence in the local wiki page"
      ],
      "scope": "One non_claims bullet only. No theorem, test, or proof obligation is claimed. The physics narrative on the wiki page is not a proof.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/06-simplicial-physical-and-motion-contracts.md"
      ],
      "sources": [
        "normal_forms/nf.physics.lorentzian_cdt.yaml",
        "wiki/nf.physics.lorentzian_cdt.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.physics.lorentzian_cdt.yaml",
          "sha256": "9ed67dc9881291d7b1a0903ab31ce5e04eee774f4b5b35a210ed88f135a623da"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/nf.physics.lorentzian_cdt.md",
          "sha256": "6b0273829fa536592aa81f5ad6fbd0fc41c3f833665e80d197a4ecc0368812dd"
        }
      ],
      "notes": "Does not discharge an obligation. No proof_obligations key is present. theory_status established stays in the contract object. AuthorityEffect is None and certified_implies_authorized is false.",
      "contract": {
        "id": "nf.physics.lorentzian_cdt",
        "path": "normal_forms/nf.physics.lorentzian_cdt.yaml",
        "obligation_id": null,
        "section": null,
        "declared_status": null,
        "theory_status": "established",
        "contract_status": "draft",
        "verification_status": "absent"
      }
    }
  ]
}

```

## `atlas/archive/080_simplex_normal_forms_source/dag/derivations/corpus/08-physics-rest/nodes.json`

- original: `atlas/archive/080_simplex_normal_forms_source/dag/derivations/corpus/08-physics-rest/nodes.json`
- sha256: `dbb79f19ab28a02dec817a1d280bdac41a5e580e5574c04acd8bd84dee7cdb5a`
- words: 580

```json
{
  "slice": "08-physics-rest",
  "nodes": [
    {
      "id": "obl.henf.exterior_authority_soundness",
      "statement": "The contract declares obligation henf.exterior_authority_soundness with status deferred. exterior authority is limited to emitted packets and declared finite lifts. This row tracks that declaration. It does not supply the proof.",
      "assumptions": [
        "the obligation text is the declaration in the contract file"
      ],
      "scope": "nf.motion.horizon_emission as declared. Exterior authority soundness remains open.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "deferred",
      "archive_refs": [
        "atlas/archive/06-simplicial-physical-and-motion-contracts.md"
      ],
      "sources": [
        "normal_forms/nf.motion.horizon_emission.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.motion.horizon_emission.yaml",
          "sha256": "4b1d83698ea47087e290572e29a2cdde63a325b6c523f470e65107d46c1b03d1"
        }
      ],
      "notes": "The matching wiki page repeats this proof_obligations entry. Deferred is the contract declaration, not a discharge. No Hodge or Bianchi sentence is a premise.",
      "contract": {
        "id": "nf.motion.horizon_emission",
        "path": "normal_forms/nf.motion.horizon_emission.yaml",
        "obligation_id": "henf.exterior_authority_soundness",
        "section": null,
        "declared_status": "deferred",
        "theory_status": "proposed",
        "contract_status": "draft",
        "verification_status": "absent"
      }
    },
    {
      "id": "obl.lrbnf.finite_locality_bound",
      "statement": "The contract declares obligation lrbnf.finite_locality_bound with status deferred. finite propagation bound is sound for the declared graph metric and dependency radius. This row tracks that declaration. It does not supply the proof.",
      "assumptions": [
        "the obligation text is the declaration in the contract file"
      ],
      "scope": "nf.motion.locality_lrb as declared. The finite locality bound remains open.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "deferred",
      "archive_refs": [
        "atlas/archive/06-simplicial-physical-and-motion-contracts.md"
      ],
      "sources": [
        "normal_forms/nf.motion.locality_lrb.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.motion.locality_lrb.yaml",
          "sha256": "1215fdb0347f013c01ccd7069e69f255ac989a4d3b8b2016203d0ad889e6c7ea"
        }
      ],
      "notes": "The matching wiki page repeats this proof_obligations entry. Deferred is the contract declaration, not a discharge. No Hodge or Bianchi sentence is a premise.",
      "contract": {
        "id": "nf.motion.locality_lrb",
        "path": "normal_forms/nf.motion.locality_lrb.yaml",
        "obligation_id": "lrbnf.finite_locality_bound",
        "section": null,
        "declared_status": "deferred",
        "theory_status": "proposed",
        "contract_status": "draft",
        "verification_status": "absent"
      }
    },
    {
      "id": "obl.zfnf.zero_float_optimality",
      "statement": "The contract declares obligation zfnf.zero_float_optimality at section 1. The Zero-Float Law and Exact Duality with status theorem_shaped. This row tracks that declaration. It does not supply the section 1. The Zero-Float Law and Exact Duality proof.",
      "assumptions": [
        "the obligation text is the declaration in the contract file"
      ],
      "scope": "nf.runtime.zfnf as declared. Zero-float optimality remains open. verification_status executable is not this row's status.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "theorem_shaped",
      "archive_refs": [
        "atlas/archive/06-simplicial-physical-and-motion-contracts.md"
      ],
      "sources": [
        "normal_forms/nf.runtime.zfnf.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.runtime.zfnf.yaml",
          "sha256": "d229d013162f752699f446bbdcefe72a94d4e4d5192d97219043d7b96c2c7ed0"
        }
      ],
      "notes": "The YAML entry has id, status, ref, and section, and no statement field. The declared ref is ../math/18_math_zero_float_law_and_exact_rational_lp_solvers.md. That ref was not taken as a proof. proved_in_this_tree false. verification_status executable does not close this row.",
      "contract": {
        "id": "nf.runtime.zfnf",
        "path": "normal_forms/nf.runtime.zfnf.yaml",
        "obligation_id": "zfnf.zero_float_optimality",
        "section": "1. The Zero-Float Law and Exact Duality",
        "declared_status": "theorem_shaped",
        "theory_status": "established",
        "contract_status": "draft",
        "verification_status": "executable"
      }
    },
    {
      "id": "obl.nf.experimental.7nf",
      "statement": "The contract nf.experimental.7nf declares an obligation with status Experimental conjecture and no id. define executable observer-separation checks before any promotion from research status. This row tracks that declaration. It does not supply the proof.",
      "assumptions": [
        "the obligation text is the declaration in the contract file",
        "the entry has no id field"
      ],
      "scope": "nf.experimental.7nf as declared. The entry is a research conjecture with no obligation id.",
      "status": "OPEN",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": "Experimental conjecture",
      "archive_refs": [
        "atlas/archive/06-simplicial-physical-and-motion-contracts.md"
      ],
      "sources": [
        "normal_forms/nf.experimental.7nf.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.experimental.7nf.yaml",
          "sha256": "ad5e043c67e4e008ca71bb4a2e61fb82073421477d59d754bddd3e9f862b9902"
        }
      ],
      "notes": "The proof_obligations entry has status and item and no id. The node id is obl. plus the contract id. Experimental conjecture is the declared status, not a discharge. The matching wiki page repeats the same entry.",
      "contract": {
        "id": "nf.experimental.7nf",
        "path": "normal_forms/nf.experimental.7nf.yaml",
        "obligation_id": null,
        "section": null,
        "declared_status": "Experimental conjecture",
        "theory_status": "experimental",
        "contract_status": "draft",
        "verification_status": "absent"
      }
    }
  ]
}

```

## `atlas/archive/080_simplex_normal_forms_source/dag/derivations/corpus/09-docs/nodes.json`

- original: `atlas/archive/080_simplex_normal_forms_source/dag/derivations/corpus/09-docs/nodes.json`
- sha256: `e606c2c28c03e4e8367299e27f94b91e85265d8f53220cec22072e94a0119b12`
- words: 2656

```json
{
  "slice": "09-docs",
  "nodes": [
    {
      "id": "src.docs.catalog_counts",
      "statement": "docs/PROJECT_STATUS.md, dated 2026-11-02, records that all 112 contracts pass the catalog structural checks. Reading their identity metadata, it lists status as 24 active, 87 draft, 1 deprecated; verification_status as 35 executable, 75 absent, 2 missing; and theory_status as 48 established, 42 proposed, 11 experimental, 9 admitted, 2 missing. It says these counts describe declarations, not independent audits of every verifier. It says the index separately lists 25 active and 87 draft entries plus a deprecated ACNF entry, that ACNF occurs in both draft and deprecated lists, and that index membership and per-contract status are different fields and have not been silently aligned.",
      "assumptions": [
        "The counts are the declarations printed in docs/PROJECT_STATUS.md on 2026-11-02."
      ],
      "scope": "Declared identity metadata for the 112 contracts, plus the index membership note in that file. Not an audit that every executable label has a passing test.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/07-studio-ir-and-recorded-evidence.md"
      ],
      "sources": [
        "docs/PROJECT_STATUS.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/PROJECT_STATUS.md",
          "sha256": "aabb06480444af1d42e5d3a1b666875037c41de3df3e9bc5b7895956bcc66103"
        }
      ],
      "notes": "Recorded in the file. Not replayed in this atlas pass. Not a depends_on edge."
    },
    {
      "id": "src.docs.wiki_diagrams_not_receipts",
      "statement": "docs/PROJECT_STATUS.md says wiki diagrams and generic phrases such as Certified Output describe intended contract behavior and are not receipts for a successful execution. It says a contract marked verification_status absent supplies no executable verification by that declaration. It says proposed and admitted physics contracts and research-forum scenarios remain subject to their stated assumptions. It says regex claim-word checks do not establish mathematical correctness, originality, or the absence of plagiarism. It says certification does not confer authority.",
      "assumptions": [
        "The sentences are the reading rule in the 2026-11-02 project status note."
      ],
      "scope": "How to read the wiki and catalog declarations. Not a claim that any diagram was executed.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/07-studio-ir-and-recorded-evidence.md"
      ],
      "sources": [
        "docs/PROJECT_STATUS.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/PROJECT_STATUS.md",
          "sha256": "aabb06480444af1d42e5d3a1b666875037c41de3df3e9bc5b7895956bcc66103"
        }
      ],
      "notes": "Recorded in the file. Not replayed in this atlas pass. Not a depends_on edge."
    },
    {
      "id": "src.docs.correctness_scope",
      "statement": "docs/CORRECTNESS_SCOPE.md says POST /api/bqnf/simulate models one declared sales relation, grouped by region, with finite numeric amount values, SUM, MIN, and MAX of amount, and an optional status equals value predicate. Unsupported boundary shapes return HTTP 400. It says applied repair region_deltas replay grouped totals and counts and are not an extremum or quantile reconstruction certificate. Quantile membership uses exact half-open comparisons on stored float bounds, lower_bound <= amount < upper_bound, with no tolerance-based assignment. An amount and width combination without a representable nondegenerate base interval is refused. It names tests/test_streaming_correctness.py and tests/test_quantile_boundaries.py. For Python and SQLite lowering it says numeric 1 and text 1 remain distinct, while numeric 1, 1.0, and True compare equally. Arbitrary Python objects, custom SQLite adapters and collations, and non-finite values are outside this equivalence evidence. Emitted row triggers do not enforce batch cardinality or policy authorization. It names tests/test_lowering_scalar_semantics.py and says passing these tests is scoped executable evidence, not a general compiler correctness proof.",
      "assumptions": [
        "The bounds are the ones written in docs/CORRECTNESS_SCOPE.md."
      ],
      "scope": "The sales-stream simulator and the Python versus SQLite scalar lowering checks named in that file. Not a general compiler proof and not an extremum certificate.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/07-studio-ir-and-recorded-evidence.md"
      ],
      "sources": [
        "docs/CORRECTNESS_SCOPE.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/CORRECTNESS_SCOPE.md",
          "sha256": "89132fd9cfe791eda75ca03ca2b17fcfa651bd5a34cff0e1b064486f3a979fef"
        }
      ],
      "notes": "Recorded in the file. Not replayed in this atlas pass. Not a depends_on edge."
    },
    {
      "id": "src.docs.deploy_https_2026_11_02",
      "statement": "The receipt docs/verification/2026-11-02-public-live-http.json records checked_at_utc 2026-11-02T22:54:43.678713+00:00, base_url https://smplxnf.anomalon.com, workers 2, repeats 2, tls_certificate_validation enabled, and passed true. Its scope line says HTTP and semantic smoke only; deployment commit and browser UX require separate verification. All 15 checks have HTTP status 200 and passed true. Elapsed times in that receipt run from 113.68 ms to 452.34 ms. docs/PROJECT_STATUS.md, dated 2026-11-02, calls the canonical-domain result HTTPS and API verified and says full browser acceptance remains incomplete. The same file says the health response fixed version 0.1.0 does not identify a deployed Git commit. docs/verification/2026-11-02-deployment.md says the fixed health identifier smplxnf-studio and version 0.1.0 alone do not identify a deployed Git commit, names deployed commit f9c289cc33f91c2b653f65e6267fde0073c3cd6f from the service logs rather than from the health body, and says the canonical-domain durations from 113.68 to 452.34 ms do not establish sustained capacity, cold-start behavior, or a sub-200 ms SLA.",
      "assumptions": [
        "The pass count is the saved receipt.",
        "Commit identity is taken from the deployment note, not from health version 0.1.0."
      ],
      "scope": "One bounded HTTPS and API smoke of https://smplxnf.anomalon.com on 2026-11-02. Not browser acceptance, not a commit id inside the health version, and not an SLA.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/07-studio-ir-and-recorded-evidence.md"
      ],
      "sources": [
        "docs/verification/2026-11-02-public-live-http.json",
        "docs/PROJECT_STATUS.md",
        "docs/verification/2026-11-02-deployment.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/verification/2026-11-02-public-live-http.json",
          "sha256": "cc2f76b4390dcf869909828e4a9b19639227d7926023de9d0ac869aa827a5a17"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/PROJECT_STATUS.md",
          "sha256": "aabb06480444af1d42e5d3a1b666875037c41de3df3e9bc5b7895956bcc66103"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/verification/2026-11-02-deployment.md",
          "sha256": "0b48287e6716acc5557d761f886e827149d97039acac21663a8b626015b94000"
        }
      ],
      "notes": "Recorded in the file. Not replayed in this atlas pass. Not a depends_on edge."
    },
    {
      "id": "src.docs.historical_domain_mismatch",
      "statement": "The receipt docs/verification/2026-11-02-domain-service-mismatch.json records checked_at_utc 2026-11-02T22:25:34.3109598Z, base_url https://smplxnf.anomalon.com, tls_validation that default HTTPS certificate validation succeeded, dns_resolver 1.1.1.1, cname_target smplxnf-live.onrender.com, health_status 200, health service smplcache-live, api_version 1.0.0, app_commit 810fc7cf0d99, engine_commit 810fc7cf0d99, html title SmplCache Live — Certified SQL Cache Maintenance Demo, expected_service smplxnf-studio, passed false, and the reason that the custom domain serves SmplCache Live instead of Simplex-NF Studio with no Studio API POSTs attempted. docs/PROJECT_STATUS.md calls this the historical custom-domain check at 2026-11-02 22:25 UTC, says it was the wrong application at that time and was subsequently corrected, and says the earlier mismatch is retained as history.",
      "assumptions": [
        "The health body is the one saved in the mismatch receipt.",
        "The status note keeps that result as history."
      ],
      "scope": "The 2026-11-02 22:25 UTC custom-domain health result. Not a later claim that the domain still served SmplCache.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/07-studio-ir-and-recorded-evidence.md"
      ],
      "sources": [
        "docs/verification/2026-11-02-domain-service-mismatch.json",
        "docs/PROJECT_STATUS.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/verification/2026-11-02-domain-service-mismatch.json",
          "sha256": "ee1f20f7419bcbbc62f3f39ca7186252d4317f8af6f3be3c67296c763b8c434b"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/PROJECT_STATUS.md",
          "sha256": "aabb06480444af1d42e5d3a1b666875037c41de3df3e9bc5b7895956bcc66103"
        }
      ],
      "notes": "Recorded in the file. Not replayed in this atlas pass. Not a depends_on edge."
    },
    {
      "id": "src.docs.ci_hosted_checks",
      "statement": "docs/PROJECT_STATUS.md, dated 2026-11-02, records hosted checks on merged da498e5 as GitHub Actions run 41529136846, Windows and Linux by Python 3.10 and 3.14 plus an isolated distribution job, status Passed. It records 232 tests passed on Python 3.12 and 3.14 during premerge verification. It records that all five hosted CI jobs in run 41537312875 passed at head d2e331a and that the merge tree matched that head, with PR #21 merged at f9c289c. docs/verification/2026-11-02-deployment.md records the tested PR head as d2e331aea62c1c2eff3686ab03681c49e8107515 and says all five jobs passed in run 41537312875.",
      "assumptions": [
        "The run ids and pass words are the ones printed in those two notes."
      ],
      "scope": "Hosted CI results as recorded on 2026-11-02. The jobs were not rerun for this record.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/07-studio-ir-and-recorded-evidence.md"
      ],
      "sources": [
        "docs/PROJECT_STATUS.md",
        "docs/verification/2026-11-02-deployment.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/PROJECT_STATUS.md",
          "sha256": "aabb06480444af1d42e5d3a1b666875037c41de3df3e9bc5b7895956bcc66103"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/verification/2026-11-02-deployment.md",
          "sha256": "0b48287e6716acc5557d761f886e827149d97039acac21663a8b626015b94000"
        }
      ],
      "notes": "Recorded in the file. Not replayed in this atlas pass. Not a depends_on edge."
    },
    {
      "id": "src.docs.plans_are_plans",
      "statement": "docs/plans/plan_of_plans.md titles itself a historical completion record. It says the four-plan implementation was completed at dffdb87 and that the 44-test receipt belongs to that milestone. It says all 11 pull requests, PR #5 through PR #15, are committed, verified (Ran 44 tests in 31.448s — OK), merged, and synced to origin/main. On 2026-11-02, plan_01_wdp_obnf_micro_kernel.md says current status implemented and merged in PR #12 (db4150f); plan_02_subsumption_lattice.md says implemented and merged in PR #13 (d0e834c); plan_03_operadic_wiring_compiler.md says implemented and merged in PR #14 (ce90d22); plan_04_multi_target_lowering.md says implemented and merged in PR #15 (dffdb87). Each says the approval gates below are retained as the original planning record, not pending authorization.",
      "assumptions": [
        "Each file's own status line is the status recorded here."
      ],
      "scope": "Five plan documents. Their merge notes are historical records, not theorems.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/07-studio-ir-and-recorded-evidence.md"
      ],
      "sources": [
        "docs/plans/plan_of_plans.md",
        "docs/plans/plan_01_wdp_obnf_micro_kernel.md",
        "docs/plans/plan_02_subsumption_lattice.md",
        "docs/plans/plan_03_operadic_wiring_compiler.md",
        "docs/plans/plan_04_multi_target_lowering.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/plans/plan_of_plans.md",
          "sha256": "318cf5f543eb97f5a11c0200063b71eaad3ab499f446a5a57e5b63f2d68c24a1"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/plans/plan_01_wdp_obnf_micro_kernel.md",
          "sha256": "8221cb194d5a165b07318c6a166dc1c785fba27faaadce006bc42b36cd074dc2"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/plans/plan_02_subsumption_lattice.md",
          "sha256": "9f198abc18a1e7969e347f4d6df9dfde67b06ff82148b686c4cfab2de2c1084e"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/plans/plan_03_operadic_wiring_compiler.md",
          "sha256": "ce58fee304ccdc031194cee06911bf1c12c4374051323a2702f89f6ce08cd227"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/plans/plan_04_multi_target_lowering.md",
          "sha256": "1abe41316357cf8bc6d48deb5f17f01b00dabe994f87857d6d0b80e94a6979f7"
        }
      ],
      "notes": "Recorded in the file. Not replayed in this atlas pass. Not a depends_on edge."
    },
    {
      "id": "src.docs.research_forum_scope",
      "statement": "docs/research_forum/README.md classifies the set as a Research Forum Master Index and Executive Briefing, sets AuthorityEffect to None and certified_implies_authorized to false, and says every certificate confirms conformance to declared rules and confers no external executive authority. It labels 01 an Executive Whitepaper, 02 a Competitive Systems Dossier, 03 the Five Commercial Upgrades specification, 04 Cross-Program Theoretical Foundations, and 05 proceedings. The index says 04 integrates formal proofs for Theorems 1 through 12. That sentence is the index description of the paper. 01_executive_whitepaper.md classifies itself as Commercial Strategy and Executive Technical Whitepaper, with AuthorityEffect None, and says it does not assert operational authority. 02_competitive_analysis.md classifies itself as a Research Forum Technical Deliverable. 03_commercial_upgrades.md sets Status to Canonical Enterprise Specification and AuthorityEffect to None. 04_cross_program_foundations.md states its own mathematical posture as exact finite simplicial cochains, rational arithmetic, and machine-checked normal-form contracts. 05_research_forum_proceedings.md, forum date October 2026, says it does not claim that forum deliberations constitute formal mathematical proofs or binding executive authorization, and sets AuthorityEffect to None.",
      "assumptions": [
        "Self-classification is taken from each paper's header and from the forum index."
      ],
      "scope": "What the forum documents call themselves. The index sentence about Theorems 1 through 12 is not a Lean dependency of this node. Proceedings say deliberations are not formal mathematical proofs.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/07-studio-ir-and-recorded-evidence.md"
      ],
      "sources": [
        "docs/research_forum/README.md",
        "docs/research_forum/01_executive_whitepaper.md",
        "docs/research_forum/02_competitive_analysis.md",
        "docs/research_forum/03_commercial_upgrades.md",
        "docs/research_forum/04_cross_program_foundations.md",
        "docs/research_forum/05_research_forum_proceedings.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/research_forum/README.md",
          "sha256": "7532f02a8e28ce59a9235022c88b94dc7521a96631010d92879aceaf22f9fc4e"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/research_forum/01_executive_whitepaper.md",
          "sha256": "9bf11f4de7d40d4629a394d13106efc9e6f19ebbca454a0bad67aafdafa1eaaa"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/research_forum/02_competitive_analysis.md",
          "sha256": "dd38b4ffefa1516c7bd0a20dcb1d5c6eb49b4832b4ef60e4d6ad85db583e4b18"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/research_forum/03_commercial_upgrades.md",
          "sha256": "660f84b7a47a469100a375fb4f6b616c73301780645d149f2f4d273b0ae2401a"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/research_forum/04_cross_program_foundations.md",
          "sha256": "2e1d474a40dc3f94fe5b87111faf442a30bb03969f74d047b19c426eec9d30cf"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/research_forum/05_research_forum_proceedings.md",
          "sha256": "fec5c5d920ffc452d228eb41df4471cda4a49f55de0f9e56dcfcb729a50cfa92"
        }
      ],
      "notes": "Recorded in the file. Not replayed in this atlas pass. Not a depends_on edge."
    },
    {
      "id": "src.docs.browser_verification_records",
      "statement": "docs/verification/2026-11-03-live-browser.md records live headless checks against https://smplxnf.anomalon.com at 00:50:31–00:50:39 UTC on 2026-11-03, using Playwright 1.58.0 and headless Chromium 145.0.7632.6. It says functional checks passed and full UI acceptance remains open because of three layout findings. It says the final report passed 14 of 19 checks and that all five narrow-layout checks failed. docs/verification/2026-11-03-headless-browser-final/report.json records started_at_utc 2026-11-03T00:50:31.746Z, completed_at_utc 2026-11-03T00:50:39.022Z, origin https://smplxnf.anomalon.com, checkout_commit 300f6d03fba0dd08a5746186c2291066bbab025b, identity_scope that rendered HTML, JS, and CSS comparison does not expose the backend deployment SHA, browser_version 145.0.7632.6, health service smplxnf-studio, health version 0.1.0, and passed false. Its five failing checks are 390px layout relational, bqnf, compiler, and quickstart, each with error Page width 446px exceeds 390px viewport, and 390px layout ai with error Page width 514px exceeds 390px viewport. docs/verification/2026-11-03-headless-browser-final/layout-details.json, checked_at_utc 2026-11-03T00:51:33.035Z, records passed false for the check Compiler fixture JSON remains accessible without clipping at a 1280 by 900 viewport. The live-browser note says the first and second runs are retained, that their extra functional failures came from the harness rather than application defects, and that mobile overflow reproduced in all three runs. docs/verification/2026-11-03-layout-fixes.md says the local record does not replace those historical failures with a production success claim. It says the final local receipt passed 29 of 29 checks against http://127.0.0.1:8765 and completed at 00:59:44 UTC. docs/verification/2026-11-03-layout-local-final/report.json has completed_at_utc 2026-11-03T00:59:44.335Z, checkout_commit 300f6d03fba0dd08a5746186c2291066bbab025b, and passed true, with 29 checks and 0 failures. The note says that checkout_commit identifies the base commit, that the edited working-tree frontend was also checked against served asset hashes, and that hosted CI and live verification must run before the change is considered deployed. It says the first local receipt passed 28 of 29, with only the 320px relational selector still overflowing. docs/verification/2026-11-03-layout-local/report.json has completed_at_utc 2026-11-03T00:58:26.246Z and passed false. Its failing check is 320px layout: relational, with error Page width 388px exceeds 320px viewport.",
      "assumptions": [
        "Pass and fail counts are the saved 2026-11-03 reports and the markdown that summarizes them.",
        "A local 29 of 29 result is not a production acceptance claim."
      ],
      "scope": "Recorded headless browser results on 2026-11-03. The live run left UI acceptance open. The local final run is a predeployment regression on loopback, not a new live acceptance.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/07-studio-ir-and-recorded-evidence.md"
      ],
      "sources": [
        "docs/verification/2026-11-03-live-browser.md",
        "docs/verification/2026-11-03-layout-fixes.md",
        "docs/verification/2026-11-03-headless-browser-final/report.json",
        "docs/verification/2026-11-03-headless-browser-final/layout-details.json",
        "docs/verification/2026-11-03-layout-local-final/report.json",
        "docs/verification/2026-11-03-layout-local/report.json"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/verification/2026-11-03-live-browser.md",
          "sha256": "e9d3e2578e9e00bbc9b901651286a1da91a43c2f44660db5ea1eaaf7415be4ce"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/verification/2026-11-03-layout-fixes.md",
          "sha256": "5065997ba7e682547fb538d648a08cd3233555ff9cbc7a7a180d13e805936f23"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/verification/2026-11-03-headless-browser-final/report.json",
          "sha256": "9db8deef7fd32cd6b03c6e01d7c63256a38e78a65d2f9bedf7c1dc5dda260ef5"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/verification/2026-11-03-headless-browser-final/layout-details.json",
          "sha256": "4f3c3f9ae8aa99a2bf2de6702c8022b4c6735bcc3f5d3074c0d57b7a0580a41e"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/verification/2026-11-03-layout-local-final/report.json",
          "sha256": "3b88be89ebebdcc483cb81996c595ff91217d1135fe55014d9e9d3959c1a6e5f"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/verification/2026-11-03-layout-local/report.json",
          "sha256": "fd831dec4a5a505a000939fd50f2f4b9208f16d098b1e1790d4938402b6c3395"
        }
      ],
      "notes": "Recorded in the file. Not replayed in this atlas pass. Not a depends_on edge."
    },
    {
      "id": "src.docs.distribution_bounds",
      "statement": "docs/DISTRIBUTION.md says the installed smoke check validates all 112 contracts, loads JSON fixtures, installs the SQL schema, serves the HTML, JS, and CSS assets, and exercises the four API workbenches. It says .github/workflows/ci.yml runs the suite and catalog on Linux and Windows with Python 3.10 and 3.14, and runs the isolated distribution check on Linux. It says the workflow has read-only repository permissions and contains no deployment or publication step. It says build checks establish installation behavior and do not establish live service availability or general mathematical correctness. It says the original NF-IR plan documents record historical design intentions and that current implementation boundaries are documented in CORRECTNESS_SCOPE.md.",
      "assumptions": [
        "The bounds are the ones written in docs/DISTRIBUTION.md."
      ],
      "scope": "What the distribution note claims for the smoke check and for CI. Not a live availability result and not a mathematical correctness result.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/07-studio-ir-and-recorded-evidence.md"
      ],
      "sources": [
        "docs/DISTRIBUTION.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/DISTRIBUTION.md",
          "sha256": "fa96fbbd73c947d88439102f32df415d26545ee2ba36e2813941a9b44a75ac5f"
        }
      ],
      "notes": "Recorded in the file. Not replayed in this atlas pass. Not a depends_on edge."
    },
    {
      "id": "src.docs.mvp_design_targets",
      "statement": "docs/MVP_SELECTION.md, document version 1.0.0, selects Option E, Simplex-NF Studio, as the minimum viable product, with the interactive relational normalizer as the flagship and three further workbenches for streaming BQNF, the NF-IR compiler explorer, and the AI loss-ledger gateway. Its status reconciliation dated 2026-11-02 says the specification includes original design targets, not measured guarantees, that HTTPS and API smoke checks passed, and that full live browser acceptance remains incomplete. It says availability, latency, and broad compiler claims remain design targets where they exceed the current evidence. Section 7.3 says the original MVP handoff reported 136 pytest items and 89 unittest methods, that 232 tests passed in premerge verification, that PR #21 passed all five hosted CI jobs and was deployed at merge commit f9c289c, and that separate HTTPS and API smoke checks passed on both public origins on 2026-11-02. It says these are bounded implementation and deployment checks, not certification of every contract or full live browser acceptance. Section 7.4 says recorded request durations do not establish the original sub-200 ms target or sustained-load capacity. Section 7.2 says the specification does not confer operational authority, with AuthorityEffect None and certified_implies_authorized false.",
      "assumptions": [
        "The selection and the 2026-11-02 reconciliation are the text of docs/MVP_SELECTION.md."
      ],
      "scope": "Product selection and the file's own boundary between design targets and recorded checks. Not a measurement of the sub-200 ms target.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/07-studio-ir-and-recorded-evidence.md"
      ],
      "sources": [
        "docs/MVP_SELECTION.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/MVP_SELECTION.md",
          "sha256": "c9aee4da637a5a6bc2660e5dd561c47c924418f8d683726e10e506f4d295b6c6"
        }
      ],
      "notes": "Recorded in the file. Not replayed in this atlas pass. Not a depends_on edge."
    }
  ]
}

```

## `atlas/archive/080_simplex_normal_forms_source/dag/derivations/corpus/10-web-overnight/nodes.json`

- original: `atlas/archive/080_simplex_normal_forms_source/dag/derivations/corpus/10-web-overnight/nodes.json`
- sha256: `f725c186459eb4ae1af4b9039a1d2249a8e0cb7246fa090712bcb3f5875746b9`
- words: 2070

```json
{
  "slice": "10-web-overnight",
  "nodes": [
    {
      "id": "src.web.studio_routes",
      "statement": "web/app.py mounts GET /healthz, GET /api/presets, POST /api/relational/normalize, POST /api/bqnf/simulate, POST /api/compiler/lower, POST /api/ai/lossledger, and static files at /static. GET / returns web/templates/front.html. GET /studio returns a 308 redirect to /studio/. GET /studio/ returns web/templates/index.html. Both HTML handlers set Cache-Control to no-cache. The FastAPI app version and the healthz body version are 0.1.0, and healthz returns service smplxnf-studio. index.html is a five-tab studio. The visible Experimental label is on Streaming Delta Repair, Constraint Trigger Compiler, and Context Token Budget Audit, both as tab badges and as panel headings. The relational tab is labeled Primary. front.html says those experimental tools live at /studio/. web/templates/overview.html has the same SHA-256 as front.html and is not named by any TemplateResponse.",
      "assumptions": [
        "The route list is the decorators and the StaticFiles mount in web/app.py.",
        "Experimental means the visible badge text in the template that GET /studio/ returns."
      ],
      "scope": "Routes and labels in this checkout. Not a claim that a live host is serving them.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/07-studio-ir-and-recorded-evidence.md"
      ],
      "sources": [
        "web/app.py",
        "web/templates/front.html",
        "web/templates/index.html",
        "web/templates/overview.html"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "web/app.py",
          "sha256": "a3e59c98a653ab474f894b4844fe548b459af67c8d002f819919e32a58f0e61d"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "web/templates/front.html",
          "sha256": "e883e487668507714c0909e4a59efadea7ffc913b614533afcfa8fc4a0fb7586"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "web/templates/index.html",
          "sha256": "5a81d7847bd7be819ad41a0a6af7c918ebd7f09a8cb1527067e6da8dbe2f353e"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "web/templates/overview.html",
          "sha256": "e883e487668507714c0909e4a59efadea7ffc913b614533afcfa8fc4a0fb7586"
        }
      ],
      "notes": "This is not a proof dependency and was not promoted to TESTED_*. The routes were not requested in this pass."
    },
    {
      "id": "src.web.api_smoke_scope",
      "statement": "web/test_api_smoke.py defines test_healthz, test_frontend_serving, test_relational_presets, test_bqnf_simulation, test_compiler_lowering, test_ai_lossledger, test_ddl_topological_order_and_sqlite_fk_execution, test_ddl_live_postgresql_validation, test_ddl_live_sqlserver_validation, and test_live_mongodb_validation. The module main path calls the first seven and does not call the three live database tests. Those three skip when the client binary or server is absent, and they fail instead of skipping when REQUIRE_LIVE_DB_TESTS is 1 and the client is missing or the server is unreachable. This pass did not re-run the module.",
      "assumptions": [
        "The function names are the def test_* entries in web/test_api_smoke.py.",
        "Skip and fail behavior is the REQUIRE_LIVE_DB_TESTS branch in the three live tests."
      ],
      "scope": "What the smoke file asserts. Not a passing receipt, and not the tests named in code/python/test_replay_bqnf.py.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/07-studio-ir-and-recorded-evidence.md"
      ],
      "sources": [
        "web/test_api_smoke.py"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "web/test_api_smoke.py",
          "sha256": "6d92ca7de06c9cfaf51e39777b2d7a4b64f5d1d96eca2f0361480500d93158bf"
        }
      ],
      "notes": "This is not a proof dependency and was not promoted to TESTED_*. Status stays PROSE_ONLY because the dag checker only accepts TESTED_PYTHON for tests named in code/python/test_replay_bqnf.py with a passing receipt. This pass did not re-run web/test_api_smoke.py."
    },
    {
      "id": "src.web.authority_hygiene",
      "statement": "Home and the studio app say certification does not authorize an environment. wiki/Home.md sets AuthorityEffect to None and certified_implies_authorized to false. Its hygiene quadrant says the catalog does not grant operational authority or certify unmodeled external environments, and that the narrow claim is that every contract enforces certified_implies_authorized false. web/app.py states the same two lines in the module docstring. The loss-ledger response note says a mathematically certified context envelope remains unauthorized until evaluated by an independent policy verifier. web/templates/index.html says checking token accounting with certified_implies_authorized false does not authorize downstream tool execution without an independent policy check, and its footer repeats AuthorityEffect None and certified_implies_authorized false. wiki/Project-Status.md says no metadata status or certification confers operational authority. docs/PROJECT_STATUS.md says certification does not confer authority. wiki/Concrete-Examples.md and wiki/_Footer.md repeat AuthorityEffect None and certified_implies_authorized false. None of these sources says certification authorizes an environment.",
      "assumptions": [
        "The sentences are the ones in the cited files.",
        "A response field named authorized is not by itself a claim that certification grants authority."
      ],
      "scope": "Wording in Home, the status guides, the app, and the studio template. Not an audit that every contract file enforces the flag.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/01-claim-discipline-and-five-regimes.md",
        "atlas/archive/07-studio-ir-and-recorded-evidence.md"
      ],
      "sources": [
        "wiki/Home.md",
        "wiki/Project-Status.md",
        "wiki/Concrete-Examples.md",
        "wiki/_Footer.md",
        "docs/PROJECT_STATUS.md",
        "web/app.py",
        "web/templates/index.html",
        "web/test_api_smoke.py"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/Home.md",
          "sha256": "3fa35506ebf8987578c6d14d2a8c808ec8e376930b4e51c9f823659c5b102bd4"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/Project-Status.md",
          "sha256": "59e1f93f697dc48136316c5d870c5e61f8567bd2fc15ac526e472530206acb61"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/Concrete-Examples.md",
          "sha256": "ad30579e923bcc918a0dccb0525f724910dd2c760008c54f4760c24eeb2e5b0c"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/_Footer.md",
          "sha256": "686f5fce6273f3c229ac45b1e7f373c8c0c4b3070badeb31672e203ad9ec1e90"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/PROJECT_STATUS.md",
          "sha256": "aabb06480444af1d42e5d3a1b666875037c41de3df3e9bc5b7895956bcc66103"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "web/app.py",
          "sha256": "a3e59c98a653ab474f894b4844fe548b459af67c8d002f819919e32a58f0e61d"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "web/templates/index.html",
          "sha256": "5a81d7847bd7be819ad41a0a6af7c918ebd7f09a8cb1527067e6da8dbe2f353e"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "web/test_api_smoke.py",
          "sha256": "6d92ca7de06c9cfaf51e39777b2d7a4b64f5d1d96eca2f0361480500d93158bf"
        }
      ],
      "notes": "This is not a proof dependency and was not promoted to TESTED_*. Concrete-Examples also says the workbench executes deterministically against tests. That sentence was not replayed and is not a receipt. AuthorityEffect: None. certified_implies_authorized: false."
    },
    {
      "id": "src.overnight.log_claims",
      "statement": "overnight/LOG.md names baseline images overnight/baseline/front_1280x800.png and overnight/baseline/front_390x844.png, console overnight/baseline/browser_console.txt, timing overnight/baseline/first_result_timing.txt, and suite output overnight/baseline/test_suite_output.txt. The log says that timing file is 824 ms including preset load. The file records domInteractiveMs 345, loadEventEndMs 347, and wallClockFirstResultMs 1538, and it does not contain 824. The cited suite output records 1 failed and 231 passed in 37.50s, names TestSimplexNormalForms.test_zero_gtmur_across_contracts_wiki_and_code, and then says frontend component parsing and zero-step chase rendering passed. The console file records two Tailwind production warnings and two HTTP 404 errors and does not name the missing URL. Later entries claim commits 7f7d93c, a0946ba, 7c4fd57, be0efca, aa6e605, 2f83cff, and bdc8148, including 600 seeded property tests checked by tests/test_relational_properties.py, web/test_api_smoke.py, tests/test_frontend.cjs, and web/test_api_smoke.py::test_ddl_topological_order_and_sqlite_fk_execution. They name after images overnight/after_front_1280x800.png, overnight/after_front_390x844.png, overnight/after_studio_1280x800.png, and overnight/after_studio_390x844.png. They claim GitHub Actions run 42168133446 with 240 passed, 0 skipped on ubuntu-latest across Python 3.10 and 3.14, and 33/33 browser checks. Those checks were not replayed here. The PNG paths exist and were not opened.",
      "assumptions": [
        "The run id, pass counts, commits, and image paths are the ones printed in overnight/LOG.md.",
        "The timing and suite disagreements are the bytes of the two text files the log cites."
      ],
      "scope": "What the log says ran, plus the text artifacts it names. Not a replay of GitHub Actions run 42168133446.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/07-studio-ir-and-recorded-evidence.md"
      ],
      "sources": [
        "overnight/LOG.md",
        "overnight/baseline/browser_console.txt",
        "overnight/baseline/first_result_timing.txt",
        "overnight/baseline/test_suite_output.txt"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "overnight/LOG.md",
          "sha256": "58f93b261309bb2877e9cc4081b62b749f673c781ef7c9428b4a20566b45d34a"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "overnight/baseline/browser_console.txt",
          "sha256": "3789dfb3f867f23ac7bd3f46b08494598810ee495f171e1b9783a6f576398c2f"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "overnight/baseline/first_result_timing.txt",
          "sha256": "b0b9b7c99b7c45c2d7b2f3f5f489d0ad9f049f87c157d62a9a90b54401d68274"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "overnight/baseline/test_suite_output.txt",
          "sha256": "ee6c587300157cbba15080db792a5c1cae639a857d5245bce542ff5cd34a1c22"
        }
      ],
      "notes": "This is not a proof dependency and was not promoted to TESTED_*. Image paths cited by the log and not hashed: overnight/baseline/front_1280x800.png, overnight/baseline/front_390x844.png, overnight/after_front_1280x800.png, overnight/after_front_390x844.png, overnight/after_studio_1280x800.png, overnight/after_studio_390x844.png."
    },
    {
      "id": "src.overnight.not_done",
      "statement": "The Not done section of overnight/LOG.md is one bullet: None — all unit, property-based (600 seeded cases), frontend, browser (33/33 checks across / and /studio/ at 1280px, 768px, 390px, and 320px), and live database container checks (postgres:16-alpine, mcr.microsoft.com/mssql/server:2022-latest, and mongo:7 with REQUIRE_LIVE_DB_TESTS=1, 240 passed, 0 skipped on ubuntu-latest) executed and passed in GitHub Actions (run 42168133446).",
      "assumptions": [
        "The section under the heading Not done is that single bullet and no other bullet."
      ],
      "scope": "The log's own claim that nothing in that list remains. Not a replay of run 42168133446. The baseline suite file cited earlier in the same log is a different artifact.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/07-studio-ir-and-recorded-evidence.md"
      ],
      "sources": [
        "overnight/LOG.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "overnight/LOG.md",
          "sha256": "58f93b261309bb2877e9cc4081b62b749f673c781ef7c9428b4a20566b45d34a"
        }
      ],
      "notes": "This is not a proof dependency and was not promoted to TESTED_*. The section was copied in substance and was not replayed."
    },
    {
      "id": "src.wiki.home_contract_count",
      "statement": "wiki/Home.md says the total of canonical normal form contracts is 112, each with a wiki treatise and an SVG diagram. It says contract pages describe declarations and intended behavior, and that their diagrams and Certified Output labels are not execution receipts. The directory section of the same page lists 112 distinct ids. That count and those labels were not treated as receipts.",
      "assumptions": [
        "The 112 in the opening is the page's stated total.",
        "The 112 distinct ids are the contract links in the directory section, counted in this pass."
      ],
      "scope": "What Home.md says. Not a fresh census of identity.status, and not an execution receipt.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/00-reading-note.md",
        "atlas/archive/01-claim-discipline-and-five-regimes.md"
      ],
      "sources": [
        "wiki/Home.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/Home.md",
          "sha256": "3fa35506ebf8987578c6d14d2a8c808ec8e376930b4e51c9f823659c5b102bd4"
        }
      ],
      "notes": "This is not a proof dependency and was not promoted to TESTED_*. Public pin: https://github.com/dbccpage/simplex-normal-forms/tree/main/wiki. The binding is the local SHA-256, not a fetched remote byte compare."
    },
    {
      "id": "src.wiki.home_name_mismatches",
      "statement": "Confirmed name and label mismatches, and no others of this kind. The regime table in wiki/Home.md links nf.physics.schlafli_regge, nf.physics.wdw, and nf.physics.page_wootters. No file normal_forms/nf.physics.schlafli_regge.yaml, normal_forms/nf.physics.wdw.yaml, or normal_forms/nf.physics.page_wootters.yaml exists, and no wiki page of those three names exists. The directory in the same Home.md, and wiki/_Sidebar.md, use nf.physics.schlafli_nf, nf.physics.wdwnf, and nf.physics.pwnf. Those identity ids are the files normal_forms/nf.physics.schlafli_nf.yaml, normal_forms/nf.physics.wdwnf.yaml, and normal_forms/nf.physics.pwnf.yaml. The directory Qualification column says Extended Form on every row, including eleven classical contracts whose definition.quadrilateral.qualifies_as_true_normal_form is true: nf.classical.1nf, nf.classical.2nf, nf.classical.3nf, nf.classical.4nf, nf.classical.5nf, nf.classical.6nf, nf.classical.bcnf, nf.classical.eknf, nf.classical.etnf, nf.classical.rfnf, and nf.classical.sknf. nf.classical.0nf, nf.classical.dknf, and nf.classical.nf2 set that flag to false, so their Extended Form cell is not this mismatch. Two directory ids have no normal_forms/nf.<id>.yaml but are not missing contracts: nf.change.bqnf is normal_forms/nf.change.bqnf.yaml and nf.change.bqnf_fermion_sign is normal_forms/nf.change.bqnf_fermion_sign.yaml, and both identity ids match those names. Aside from those three aliases and those two BQNF ids, every regime-table id and every directory id has normal_forms/nf.<id>.yaml.",
      "assumptions": [
        "A missing id was checked as normal_forms/nf.<id>.yaml, as normal_forms/bqnf/nf.<id>.yaml, and as wiki/nf.<id>.md.",
        "The true-normal-form flag is definition.quadrilateral.qualifies_as_true_normal_form, and identity.id was read from each cited YAML."
      ],
      "scope": "Home regime table, Home directory Qualification column, and the contract paths named here. Not a rewrite of the wiki.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/01-claim-discipline-and-five-regimes.md",
        "atlas/archive/02-classical-relational-normal-forms.md"
      ],
      "sources": [
        "wiki/Home.md",
        "wiki/_Sidebar.md",
        "normal_forms/nf.physics.schlafli_nf.yaml",
        "normal_forms/nf.physics.wdwnf.yaml",
        "normal_forms/nf.physics.pwnf.yaml",
        "normal_forms/nf.classical.0nf.yaml",
        "normal_forms/nf.classical.1nf.yaml",
        "normal_forms/nf.classical.2nf.yaml",
        "normal_forms/nf.classical.3nf.yaml",
        "normal_forms/nf.classical.4nf.yaml",
        "normal_forms/nf.classical.5nf.yaml",
        "normal_forms/nf.classical.6nf.yaml",
        "normal_forms/nf.classical.bcnf.yaml",
        "normal_forms/nf.classical.dknf.yaml",
        "normal_forms/nf.classical.eknf.yaml",
        "normal_forms/nf.classical.etnf.yaml",
        "normal_forms/nf.classical.nf2.yaml",
        "normal_forms/nf.classical.rfnf.yaml",
        "normal_forms/nf.classical.sknf.yaml",
        "normal_forms/nf.change.bqnf.yaml",
        "normal_forms/nf.change.bqnf_fermion_sign.yaml"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/Home.md",
          "sha256": "3fa35506ebf8987578c6d14d2a8c808ec8e376930b4e51c9f823659c5b102bd4"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/_Sidebar.md",
          "sha256": "bf744108dfee47d1f5831c3432fd05987bf4eba1e74e8e24df090361504aff80"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.physics.schlafli_nf.yaml",
          "sha256": "ebcdb1390f7e5f74177ceca34a676d5f65d89c5bfeaa3b83ced18f463f64d2a5"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.physics.wdwnf.yaml",
          "sha256": "101eed35a8b942b459fceb7fb4b211a0b913617a2e7e2b248e2890e2b4c22c89"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.physics.pwnf.yaml",
          "sha256": "e121905e87b73c25de73087ef081a88e4d2fe260390cf579feca709c1e261098"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.0nf.yaml",
          "sha256": "102a6c8f157d59a0e93bf7e585954c29f401778a9fba313d2d0c164bb7f2ba0e"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.1nf.yaml",
          "sha256": "69eb5a893fac9cc95b4a775e4977df6a3cba3e7083052187102ac040c2a1a170"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.2nf.yaml",
          "sha256": "14645ca2ef5a5fc70befd0736c15ffffa5ecf25c467545bde2097665dc8a8c93"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.3nf.yaml",
          "sha256": "ac77c49bb812ab75af1a64b3a1bba7ef9af41055ac2ccd2c0212a188040be866"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.4nf.yaml",
          "sha256": "6a8c48bbc0fc838860a6c4e0f5414a29650f6adbcb0e57dd4f3221bf60ce5496"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.5nf.yaml",
          "sha256": "4228db4a7081412018f5d1048afa6e5973d31643d0a8ba732d4c842a10c3764f"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.6nf.yaml",
          "sha256": "b2b99b3891e0cd9363fddc4a7e7e23c9403f3f88478a1e6cf5cd856160ee62d8"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.bcnf.yaml",
          "sha256": "21af08d54b5ffbfe8cc133d3b5c77cc449a1a5fbb0bdf11297b9f258459d9912"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.dknf.yaml",
          "sha256": "d64ff4d2511da923a7803046d0b178d0884ad8eb249c8c24988536ad2d53b55e"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.eknf.yaml",
          "sha256": "36500f1d58decebb533532a94ed87abafdc756830b7e128b1cb3fac4e6dad808"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.etnf.yaml",
          "sha256": "4f781fac968f2da49961ac589470adddf68b3b5bbc64aa78b789fbb58ea06609"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.nf2.yaml",
          "sha256": "841ed95a49d2038f0f1c2d0420e4545b6a9a2a57c37acbbd91fa2862a124ba4b"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.rfnf.yaml",
          "sha256": "b3e7f32fb04777255ef627bfdd9145695d60e17bd22e2be3bd9b183401c73fcb"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.classical.sknf.yaml",
          "sha256": "95ee4abe526c840f52f2b0885af3f126c6c447285b46bc32e9c4aa7bd3fecf46"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.change.bqnf.yaml",
          "sha256": "f47e759812bcca29e7cc2aada782f8d0e76bf8774726fc744f5301cf176a8451"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "normal_forms/nf.change.bqnf_fermion_sign.yaml",
          "sha256": "7b02e391414833790bf544f5e111fea1a6b42198e7d3c66e4094f255e8d6d848"
        }
      ],
      "notes": "This is not a proof dependency and was not promoted to TESTED_*. The three regime aliases are the name mismatches. The Extended Form column on the eleven true classical contracts is the label mismatch. The two BQNF paths are a storage-path difference, not absent contracts."
    },
    {
      "id": "src.wiki.project_status_agrees_or_not",
      "statement": "wiki/Project-Status.md and docs/PROJECT_STATUS.md agree on the requested counts. Both state 24 active, 87 draft, and 1 deprecated, and both state 35 executable, 75 absent, and 2 missing. Both also state theory status 48 established, 42 proposed, 11 experimental, 9 admitted, and 2 missing, and both say the catalog index separately lists 25 active and 87 draft entries plus a deprecated ACNF entry. Both say these are declared statuses rather than an independent verification of every contract. This pass compared the sentences and did not recount the YAML. They agree.",
      "assumptions": [
        "The wiki page is the 2026-11-02 status guide.",
        "The docs counts are the table under How to read the catalog and wiki."
      ],
      "scope": "The printed 24/87/1 and 35/75/2 totals, with the theory line and the index side count because those sentences sit beside them. Not a new catalog audit. The wiki page still says full live browser acceptance is incomplete. That sentence is not one of the two count triples.",
      "status": "PROSE_ONLY",
      "lean_proof_status": "not_applicable",
      "claim_correspondence": "NOT_APPLICABLE",
      "contract_declared_status": null,
      "archive_refs": [
        "atlas/archive/00-reading-note.md",
        "atlas/archive/07-studio-ir-and-recorded-evidence.md"
      ],
      "sources": [
        "wiki/Project-Status.md",
        "docs/PROJECT_STATUS.md"
      ],
      "source_anchors": [
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "wiki/Project-Status.md",
          "sha256": "59e1f93f697dc48136316c5d870c5e61f8567bd2fc15ac526e472530206acb61"
        },
        {
          "repository": "https://github.com/dbccpage/simplex-normal-forms.git",
          "path": "docs/PROJECT_STATUS.md",
          "sha256": "aabb06480444af1d42e5d3a1b666875037c41de3df3e9bc5b7895956bcc66103"
        }
      ],
      "notes": "This is not a proof dependency and was not promoted to TESTED_*. Agreement of the printed counts is not a receipt that every executable label has a passing test."
    }
  ]
}

```

## `atlas/archive/080_simplex_normal_forms_source/lean4/lake-manifest.json`

- original: `atlas/archive/080_simplex_normal_forms_source/lean4/lake-manifest.json`
- sha256: `f95b867c6f5e01606e3b044a3cba611dfd8db4a2f7e5898cc1c6a802cd53ac01`
- words: 12

```json
{"version": "1.3.0",
 "packagesDir": ".lake/packages",
 "packages": [],
 "name": "«simplex-normal-forms»",
 "lakeDir": ".lake",
 "fixedToolchain": false}

```

## `atlas/archive/080_simplex_normal_forms_source/lean4/lakefile.toml`

- original: `atlas/archive/080_simplex_normal_forms_source/lean4/lakefile.toml`
- sha256: `b86ecfccb364241535abe3fd5146080520b0718709870c0a8fa4851acd80f5d2`
- words: 13

```text
name = "simplex-normal-forms"
version = "0.1.0"
defaultTargets = ["SimplexNf"]

[[lean_lib]]
name = "SimplexNf"

```

## `atlas/archive/080_simplex_normal_forms_source/scripts/browser_smoke.cjs`

- original: `atlas/archive/080_simplex_normal_forms_source/scripts/browser_smoke.cjs`
- sha256: `68c3f9076717d42ffd893b4cd23e7f6e31fda7657d9f6dc11507120a0f8a91ed`
- words: 1508

```text
// Live UI acceptance in an isolated headless Chromium process.
// Install Playwright separately; PLAYWRIGHT_MODULE may point to an existing install.
// Usage: node scripts/browser_smoke.cjs https://smplxnf.anomalon.com OUTPUT_DIRECTORY
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const crypto = require('node:crypto');
const { execFileSync } = require('node:child_process');
const { chromium } = require(process.env.PLAYWRIGHT_MODULE || 'playwright');
const base = process.argv[2];
const out = path.resolve(process.argv[3] || 'browser-smoke-results');
const origin = new URL(base);
assert(origin.protocol === 'https:' || (origin.protocol === 'http:' && ['127.0.0.1', 'localhost', '[::1]'].includes(origin.hostname)), 'Use HTTPS or HTTP loopback only');
assert.equal(origin.origin, base);
assert(!origin.username && !origin.password);
fs.mkdirSync(out, { recursive: true });
const report = { started_at_utc: new Date().toISOString(), origin: base,
  checkout_commit: execFileSync('git', ['rev-parse', 'HEAD'], { cwd: path.join(__dirname, '..'), encoding: 'utf8' }).trim(),
  identity_scope: 'Rendered HTML/JS/CSS comparison only; backend deployment SHA is not exposed by health.',
  mode: 'isolated headless Chromium; no existing browser/profile/CDP connection',
  clipboard_scope: 'Copy handlers use an in-page clipboard sink; OS clipboard is untouched and not tested.',
  checks: [], screenshots: [], console: [], page_errors: [], failed_requests: [], http_errors: [], assets: [] };
const responses = {};
let browser, page;
const hash = value => crypto.createHash('sha256').update(value).digest('hex');
async function step(name, action) {
  try { const details = await action(); report.checks.push({ name, passed: true, details }); }
  catch (error) { report.checks.push({ name, passed: false, error: String(error.message) }); }
  console.log(`${report.checks.at(-1).passed ? 'PASS' : 'FAIL'} ${name}`);
}
async function text(id) { return (await page.locator(`#${id}`).innerText()).trim(); }
async function rendered(id, expected) {
  try {
    await page.waitForFunction(({ id, expected }) => {
      const el = document.getElementById(id);
      // innerText preserves <br> inserted by the application's innerText setter;
      // textContent avoids CSS text-transform for single-line status badges.
      return el && (el.innerText.trim() === expected || el.textContent.trim() === expected);
    },
      { id, expected: String(expected).trim() });
  } catch (error) {
    throw new Error(`${id}: expected ${JSON.stringify(expected)}, actual ${JSON.stringify(await page.locator(`#${id}`).textContent())}; ${error.message}`);
  }
}
async function shot(name) {
  await page.evaluate(() => scrollTo(0, 0));
  await page.waitForFunction(() => !document.querySelector('body > .fixed'));
  await page.screenshot({ path: path.join(out, `${name}.png`), fullPage: true });
  report.screenshots.push(`${name}.png`);
}
async function post(name, endpoint, action) {
  const [response] = await Promise.all([
    page.waitForResponse(r => r.request().method() === 'POST' && r.url() === base + endpoint), action(),
  ]);
  assert.equal(response.status(), 200);
  const data = await response.json();
  responses[name] = { request: response.request().postDataJSON(), response: data };
  return data;
}
async function tab(name) {
  await page.evaluate(() => scrollTo(0, 0));
  await page.locator(`#tab-btn-${name}`).click();
  assert(await page.locator(`#view-${name}`).isVisible());
}
async function layout(name) {
  await page.evaluate(() => scrollTo(0, 0));
  const geometry = await page.evaluate(() => ({
    viewport: innerWidth, width: document.documentElement.scrollWidth,
    results: [...document.querySelectorAll('header a, #ai-merkle-digest, #compiler-fuzzers-container > div')].filter(e => e.getBoundingClientRect().height > 0).map(e => {
      const r = e.getBoundingClientRect();
      return {id: e.id || e.tagName, width: e.clientWidth, content_width: e.scrollWidth, left: r.left, right: r.right};
    }),
    overflow: [...document.querySelectorAll('body *')].filter(e => {
      const r = e.getBoundingClientRect();
      if (!r.width || !r.height || getComputedStyle(e).position === 'fixed') return false;
      let parent = e.parentElement;
      while (parent && parent !== document.body) {
        if (['auto','scroll','hidden','clip'].includes(getComputedStyle(parent).overflowX)) return false;
        parent = parent.parentElement;
      }
      return r.right > innerWidth + 1 || r.left < -1;
    }).slice(0, 12).map(e => ({tag: e.tagName, id: e.id, text: e.innerText?.slice(0, 90)})),
  }));
  report.layout ||= {};
  report.layout[name] = geometry;
  await shot(name);
  assert(geometry.width <= geometry.viewport + 1, `Page width ${geometry.width}px exceeds ${geometry.viewport}px viewport: ${JSON.stringify(geometry.overflow)}`);
  for (const result of geometry.results) {
    assert(result.left >= -1 && result.right <= geometry.viewport + 1, `${result.id} extends outside viewport`);
    assert(result.content_width <= result.width + 1, `${result.id} clips ${result.content_width}px content inside ${result.width}px`);
  }
  return geometry;
}
async function copy(id) {
  const expected = await page.locator(`#${id}`).innerText();
  assert(expected.length > 0);
  await page.locator(`button[onclick="copyToClipboard('${id}')"]`).click();
  assert.equal(await page.evaluate(() => window.__smokeClipboard), expected);
}
(async () => {
  try {
    browser = await chromium.launch({ headless: true });
    report.browser_version = browser.version();
    const context = await browser.newContext({ viewport: { width: 1280, height: 900 }, ignoreHTTPSErrors: false });
    await context.addInitScript(() => {
      Object.defineProperty(navigator, 'clipboard', { configurable: true, value: {
        writeText: async value => { window.__smokeClipboard = value; },
      } });
    });
    page = await context.newPage();
    page.setDefaultTimeout(20000);
    page.on('console', m => report.console.push({ type: m.type(), text: m.text() }));
    page.on('pageerror', e => report.page_errors.push(e.message));
    page.on('requestfailed', r => report.failed_requests.push({ url: r.url(), error: r.failure()?.errorText }));
    page.on('response', r => { if (r.status() >= 400) report.http_errors.push({ url: r.url(), status: r.status() }); });
    page.on('dialog', async dialog => { report.page_errors.push(`Dialog: ${dialog.message()}`); await dialog.dismiss(); });
    await step('Application identity, assets and initial rendering', async () => {
      const front = await page.goto(base + '/', { waitUntil: 'networkidle', timeout: 120000 });
      assert.equal(front.status(), 200);
      assert.match(await page.title(), /Simplex Normal Forms Studio/);
      await page.waitForFunction(() => document.querySelector('#relational-chase-status').innerText.includes('Lossless'));
      const r = await page.goto(base + '/studio/', { waitUntil: 'networkidle', timeout: 120000 });
      assert.equal(r.status(), 200);
      assert.match(await page.title(), /Simplex Normal Forms Studio/);
      await rendered('ai-source-tokens', '62');
      await rendered('bqnf-events-count', '3');
      await page.waitForFunction(() => document.querySelector('#relational-chase-status').innerText.includes('Lossless'));
      const health = await context.request.get(base + '/healthz');
      assert.equal(health.status(), 200);
      report.health = await health.json();
      assert.equal(report.health.service, 'smplxnf-studio');
      for (const [urlPath, local] of [['/', 'web/templates/front.html'], ['/', 'web/templates/overview.html'], ['/studio/', 'web/templates/index.html'], ['/static/app.js', 'web/static/app.js'], ['/static/style.css', 'web/static/style.css']]) {
        const response = await context.request.get(base + urlPath);
        assert.equal(response.status(), 200);
        const bytes = await response.body();
        const normalized = bytes.toString().replace(/\r\n/g, '\n');
        report.assets.push({ path: urlPath, sha256: hash(bytes), normalized_matches_checkout: normalized.trimEnd() === fs.readFileSync(path.join(__dirname, '..', local), 'utf8').replace(/\r\n/g, '\n').trimEnd() });
      }
      assert(report.assets.every(a => a.normalized_matches_checkout), 'Served frontend assets differ from the checkout');
      return { title: await page.title(), tls_validation: origin.protocol === 'https:' ? 'enabled' : 'loopback HTTP', assets_match: true };
    });
    if (!report.checks.at(-1).passed) throw new Error('Initial application check failed; dependent UI checks skipped');
    await step('Relational lossless keys, decomposition, chase and SQL', async () => {
      const data = await post('relational_lossless', '/api/relational/normalize', () => page.locator('#btn-run-relational').click());
      assert.equal(data.chase.is_implied, true);
      assert.equal(data.chase.steps_count, 7);
      await rendered('relational-cand-keys', data.candidate_keys.map(k => `{${k.join(', ')}}`).join('  '));
      await rendered('relational-sql-ddl', data.sql_ddl.trim());
      assert.equal(await page.locator('#relational-3nf-tables > div').count(), data.synthesized_3nf.length);
      assert.equal(await page.locator('#chase-steps-tbody > tr').count(), data.chase.steps.length);
      await page.locator('details').filter({ has: page.locator('#chase-tableau-matrix') }).locator('summary').click();
      assert(await page.locator('#chase-tableau-matrix').isVisible());
      assert.equal(await page.locator('#chase-tableau-matrix tbody > tr').count(), data.chase.final_tableau.length);
      await copy('relational-sql-ddl');
      await shot('desktop-relational-lossless');
      return { keys: data.candidate_keys, chase_steps: data.chase.steps_count, tables: data.synthesized_3nf.length };
    });
    await step('Relational lossy preset and spurious witness', async () => {
      const data = await post('relational_lossy', '/api/relational/normalize', () => page.locator('#relational-preset-select').selectOption('lossy_decomposition'));
      assert.deepEqual(responses.relational_lossy.request.custom_components, [['A','B'],['B','C']]);
      assert.equal(data.chase.is_implied, false);
      await rendered('chase-result-pill', 'Non-Lossless Decomposition');
      assert(await page.locator('#chase-witness-box').isVisible());
      assert((await text('chase-witness-box')).includes(JSON.stringify(data.chase.spurious_tuple_witness)));
      assert.match(await text('chase-steps-tbody'), /no distinguished row/);
      await shot('desktop-relational-lossy');
      return { witness: data.chase.spurious_tuple_witness };
    });
    for (const enabled of [true, false]) await step(`Streaming cochain ${enabled ? 'on' : 'off'}`, async () => {
      await tab('bqnf');
      await page.locator('#bqnf-use-cochain-toggle').setChecked(enabled);
      const name = `bqnf_${enabled}`;
      const data = await post(name, '/api/bqnf/simulate', () => page.locator('button[onclick="executeBqnfSimulation()"]' ).click());
      assert.equal(responses[name].request.use_cochain, enabled);
      assert.equal(data.final_cache.North.total_sales, 280);
      assert.equal(data.final_cache.North.sale_count, 4);
      await rendered('bqnf-cochain-hits', data.repair_tally.extrema_repairs);
      await rendered('bqnf-fallback-count', data.repair_tally.fallback_recomputations);
      await rendered('bqnf-speedup-badge', data.cochain_speedup);
      assert.equal(await page.locator('#bqnf-repair-log-tbody > tr').count(), data.extrema_repair_log.length);
      const logs = await page.locator('#bqnf-repair-log-tbody > tr').allInnerTexts();
      for (const [i, event] of data.extrema_repair_log.entries()) {
        assert(logs[i].includes(event.op_type) && logs[i].includes(event.terminal_route));
        assert(logs[i].includes(`$${event.affected_amount.toFixed(2)}`));
        assert(logs[i].includes(event.recomputation_fallback_executed === 1 ? 'Full Scan' : 'Bypassed'));
      }
      const rows = await page.locator('#bqnf-buckets-visual > div').allInnerTexts();
      assert.equal(rows.length, data.quantile_buckets.length);
      for (const [i, b] of data.quantile_buckets.entries()) {
        assert(rows[i].includes(b.region) && rows[i].includes(`Count: ${b.count}`));
        assert(rows[i].includes(`[${b.lower_bound.toFixed(1)}, ${b.upper_bound.toFixed(1)})`));
      }
      const mass = data.quantile_buckets.reduce((sum, b) => sum + b.count, 0);
      assert.equal(mass, Object.values(data.final_cache).reduce((sum, g) => sum + g.sale_count, 0));
      if (!enabled) assert.deepEqual(data.final_cache, responses.bqnf_true.response.final_cache);
      await shot(`desktop-streaming-${enabled ? 'on' : 'off'}`);
      return { final_cache: data.final_cache, tally: data.repair_tally, mass };
    });
    await step('Compiler SQLite, Python and fuzzing output tabs', async () => {
      await tab('compiler');
      const data = await post('compiler', '/api/compiler/lower', () => page.locator('button[onclick="executeCompilerLowering()"]' ).click());
      assert.equal(data.sqlite_verification.verified, true);
      await rendered('compiler-sqlite-code', `${data.sqlite_ddl.create_table_sql}\n\n${data.sqlite_ddl.before_insert_trigger_sql}\n\n${data.sqlite_ddl.before_update_trigger_sql}`.trim());
      await copy('compiler-sqlite-code');
      await shot('desktop-compiler-sqlite');
      await page.locator('#subtab-btn-python').click();
      assert(await page.locator('#compiler-subpanel-python').isVisible());
      await rendered('compiler-python-code', data.python_guard_code.trim());
      await copy('compiler-python-code');
      await shot('desktop-compiler-python');
      await page.locator('#subtab-btn-fuzzers').click();
      assert(await page.locator('#compiler-subpanel-fuzzers').isVisible());
      assert.equal(await page.locator('#compiler-fuzzers-container > div').count(), data.synthesized_counterexamples.length);
      assert(data.synthesized_counterexamples.length > 0);
      const fixtures = await page.locator('.compiler-fixture-json').allTextContents();
      assert.deepEqual(fixtures.map(value => JSON.parse(value)), data.synthesized_counterexamples.map(f => f.carrier_rows));
      await shot('desktop-compiler-fuzzers');
      return { subsumption: data.subsumption_analysis, counterexamples: data.synthesized_counterexamples.length };
    });
    await step('AI conservation and loss-ledger rendering', async () => {
      await tab('ai');
      const data = await post('ai', '/api/ai/lossledger', () => page.locator('button[onclick="executeAiLossLedger()"]' ).click());
      const t = data.token_accounting;
      assert.equal(t.source_token_count, t.retained_token_count + t.truncated_token_count);
      assert.equal(t.token_conservation_commutes, true);
      assert.equal(data.loss_ledger_integrity_verified, true);
      for (const [id, value] of [['source', t.source_token_count], ['retained', t.retained_token_count], ['truncated', t.truncated_token_count]]) await rendered(`ai-${id}-tokens`, value);
      await rendered('ai-merkle-digest', data.merkle_digest);
      await rendered('ai-conservation-equation', t.conservation_equation);
      await rendered('ai-merkle-verified-badge', 'SHA-256 Merkle Seal Verified');
      await shot('desktop-ai');
      return t;
    });
    await step('Quickstart navigation, developer targets and copy handlers', async () => {
      await page.locator('a[href="#quickstart"]').click();
      assert(await page.locator('#view-quickstart').isVisible());
      for (const id of ['install-bash','snippet-relational','snippet-compiler','snippet-ai']) await copy(id);
      const links = await page.locator('a[href]').evaluateAll(elements => elements.map(e => ({ text: e.innerText, href: e.getAttribute('href') })));
      // The current page has only an internal quickstart anchor; developer URLs are text in snippets.
      assert((await text('install-bash')).includes('https://github.com/dbccpage/simplex-normal-forms.git'));
      const developer = await context.request.get('https://github.com/dbccpage/simplex-normal-forms');
      assert.equal(developer.status(), 200);
      await shot('desktop-quickstart');
      return { links, developer_repository_status: developer.status(), copy_handlers: '7 checked with isolated sink; native clipboard not accessed' };
    });
    for (const width of [1280, 768, 390, 320]) {
      await page.setViewportSize({ width, height: width < 768 ? 844 : 900 });
      for (const view of ['relational','bqnf','compiler','ai','quickstart']) await step(`${width}px layout: ${view}`, async () => {
        await tab(view);
        return layout(`${width}px-${view}-layout`);
      });
    }
    await page.goto(base + '/', { waitUntil: 'networkidle', timeout: 120000 });
    await page.waitForFunction(() => document.querySelector('#relational-chase-status').innerText.includes('Lossless'));
    for (const width of [1280, 768, 390, 320]) {
      await step(`${width}px layout: front`, async () => {
        await page.setViewportSize({ width, height: width < 768 ? 844 : 900 });
        return layout(`${width}px-front-layout`);
      });
    }
    await step('Browser console, runtime and network errors', async () => {
      assert.deepEqual(report.page_errors, []);
      assert.deepEqual(report.failed_requests, []);
      assert.deepEqual(report.console.filter(m => m.type === 'error'), []);
      assert.deepEqual(report.http_errors, []);
      return { warnings: report.console.filter(m => m.type === 'warning') };
    });
  } catch (error) { report.fatal_error = String(error.stack); }
  finally {
    if (browser) await browser.close();
    report.completed_at_utc = new Date().toISOString();
    report.passed = !report.fatal_error && report.checks.length > 0 && report.checks.every(c => c.passed);
    fs.writeFileSync(path.join(out, 'report.json'), JSON.stringify(report, null, 2) + '\n');
    fs.writeFileSync(path.join(out, 'api-results.json'), JSON.stringify(responses, null, 2) + '\n');
    console.log(JSON.stringify({ passed: report.passed, checks: report.checks.length, failed: report.checks.filter(c => !c.passed), fatal: report.fatal_error, output: out }));
    process.exitCode = report.passed ? 0 : 1;
  }
})();

```
