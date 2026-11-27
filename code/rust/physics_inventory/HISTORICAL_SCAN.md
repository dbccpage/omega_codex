# Rust physics inventory

This is the discovery packet for reviewing the physical sciences layout, starting
with physics. The user's boundary is fixed: quantum physics concepts belong under
the quantum physics parent; reusable underlying mathematics belongs in math crates.
The directory and crate structure will be decided after reviewing the findings.
No source relocation, Rust implementation change, commit or build is part of this
packet.

## Read these files

| File | Purpose |
| --- | --- |
| [physics_files.jsonl](physics_files.jsonl) | One record per candidate or supporting file, with its stated purpose, implementation evidence, ownership and review status. |
| [review_notes.jsonl](review_notes.jsonl) | Detailed claim-versus-code notes for 27 individually inspected files, bound to source hashes and line spans. These notes are also embedded in the corresponding inventory rows. |
| [scan_coverage.jsonl](scan_coverage.jsonl) | One record for every enumerated file under code/rust/src, including files not selected. |
| [scan_summary.json](scan_summary.json) | Exact counts, source revision, discovery scope, errors and method limits. |
| [build_inventory.py](build_inventory.py) | Standard-library source/documentation scanner and reproducible JSONL writer. It invokes no Cargo or Lean build. |

The snapshot is dated 2026-11-26. Its source is working-tree bytes, including
untracked files, rather than a claim that the checkout equals its recorded Git
revision. Each inventoried file has a SHA-256. Historical receipts were only read;
their claims, mutation counts and pass labels were not revalidated.

## What a record means

- **path, filename, directory:** the file's location and name.
- **nearest_manifest, nearest_package:** directory containment under a Cargo
  manifest. This is not proof that the compiler includes that file.
- **manifest_library_root_for:** a library entrypoint explicitly resolved from a
  manifest, including packages that use a root-level lib.rs.
- **declared_target_references:** explicit manifest library/bin/test/example and
  build-script references, including build hooks disabled by package metadata.
- **module_path_candidate:** a directory-based module name for discussion; cfg,
  inline modules and custom paths can change the real compiler path.
- **role:** library root, Rust module, entrypoint, checker/test, build script,
  manifest, documentation or data.
- **topics, selection_reasons:** why the scanner retained the file.
- **claimed_purpose.evidence:** source-author documentation/comments with lines;
  these are claims, not an endorsement.
- **implemented_behavior:** function signatures, source excerpts, declarations,
  imports and source-level test counts. Manifests describe dependencies and
  targets; data files have opening excerpts.
- **source_review:** an individually written description of the reviewed behavior,
  its limits, supporting spans and a placement question.
- **claim_vs_code:** a detailed comparison where reviewed, otherwise explicitly
  pending semantic review.
- **boundary_for_discussion:** a review label, not a decision to move the file.
- **placement_decision:** deferred to user review for every row.
- **verification:** source inspection only; no executable correctness result.

The full walk includes ignored/untracked regular files and has no intentional
directory exclusions. Discovery uses known physics/TFQM-associated areas, physics
terms in names/content, and the complete source estates of directly used math
packages. Math package membership is deliberately broader than demonstrated
file-level physics use. A runtime or governance file can be retained because it
mentions or imports physics; that does not make it a physics implementation.
Some TFQM-associated files may belong outside physics after review.

The scanner is lexical, not a Rust compiler or AST/cfg/macro resolver. Source test
attributes are declarations, not passed tests. Unreviewed rows supply evidence for
the next review; they do not assert that prose and implementation agree. Selected
functions and declarations were inspected for the detailed notes, rather than
every branch in those files.

## Where to start the review

| Current location | Observed implementation or boundary | Review question |
| --- | --- | --- |
| [quantum_physics](../src/quantum_physics/Cargo.toml) | Existing QM parent, with state/operator modules, campaigns and gravity bridges. | Which topics are modules and which justify separate packages? |
| [qed library](../src/qed/src/lib.rs) and [fqcd](../src/qed/src/fqcd/strong_coupling_area_law.rs) | QED and finite QCD topics share a package. | Make electrodynamics and chromodynamics sibling subject areas? |
| [finite Bell extension](../src/quantum_physics/src/finite_bell_extension.rs) | Finite local-response vertices and verified LP/Farkas certificates. | Group Bell/CHSH interpretations under quantum foundations while keeping probability/solver algebra in math? |
| [Hilbert carriers](../src/quantum_physics/src/hilbert_space.rs) | Dimensions, tensor indexing and qubit labels; the legacy constructor clamps zero. | Separate general carrier/index math from quantum interpretation? |
| [Gaussian arithmetic helper](../src/quantum_physics/src/domain/gaussian_rational.rs) | Scalar multiplication and norm-identity checks with no required QM interpretation. | Place these helpers with the canonical scalar math? |
| [Born probabilities](../src/functional/src/born_probabilities.rs) | Generic weight normalization plus a named squared-modulus representation rule. | Separate generic normalization from the quantum rule application? |
| [tensor algebra](../src/linear_algebra/src/tensor/tensor.rs) | Kronecker coordinates and partial-trace arithmetic over generic numeric carriers. | Retain as reusable linear algebra. |
| [GR library](../src/omega_general_relativity/src/lib.rs) and [exact action](../src/omega_general_relativity/src/exact_regge/action.rs) | Discrete Regge work; the rational action proxy is explicitly distinct from the classical action. | Keep gravity interpretation separate from generic simplex math. |
| [Majorana](../src/majorana/src/lib.rs) | GF(2), braid, repair and noise diagnostic APIs with an explicit physical-mode limit. | Split general GF(2)/homology tools from physics interpretation where useful? |
| [quantum chemistry](../src/sciences/chemistry/src/quantum_chemistry.rs) | Degree/label scaffold plus finite occupancy and multiplicity arithmetic. | Keep chemical systems in chemistry while depending on QM abstractions. |
| [atomic/QED calculations](../src/qed/src/atomic_dirac_lamb_hartree_fock.rs) | The reviewed RHF-named function contracts supplied screening charges and uses fixed He/Be/Ne formulas. | Describe the model's actual scope before placing or generalizing it. |
| [MUB manifest](../src/mub/Cargo.toml) | Dependencies include QM, math and runtime infrastructure. | Identify independent mathematical construction/search code before assigning the whole package. |
| [least-action replay](../src/least_action_replay/lib.rs) | Subprocess/receipt orchestration rather than a dynamics kernel. | Keep tooling distinguishable from the physical model it checks. |

These are review questions. Neither their grouping nor the discovery labels settle
the final folder structure.

## Rust in terms of familiar models

| Familiar idea | Rust equivalent here |
| --- | --- |
| Class with state/methods | Struct/enum with methods in impl blocks. |
| Interface | Trait, implemented by types. |
| Namespace/subject grouping | Module, declared with mod or pub mod. |
| Compilation unit | Crate, with Cargo package/target metadata. |
| Related components | Cargo workspace; members remain separate packages. |
| Dependency relation | Cargo dependencies and explicit source imports. |

A physics/quantum folder hierarchy can express subject ownership without making
every level a crate. Nested modules can share a crate. Separate crates need
explicit Cargo dependencies, and nesting their folders does not automatically
expose a parent namespace or create OOP inheritance.

For the intended math boundary, physics code depends on reusable math code.
Physical applications give those mathematical objects their physics meaning.
A subject parent does not have to import every child package. Current manifest
edges include:

~~~mermaid
flowchart LR
    QED["omega_qed"] --> QM["engine_quantum_physics"]
    MUB["omega_mub"] --> QM
    QM --> GR["omega_general_relativity"]
    QM --> Majorana["engine_majorana"]
    QM --> Math["Reusable math packages"]
    QED --> Math
    GR --> Math
    Majorana --> Math
~~~

Arrows mean declared Cargo dependencies, not physical subject containment.
In particular, adding a reverse QM-to-QED dependency would create a cycle with
the existing QED-to-QM edge. Giving QED a home beneath the quantum subject
directory does not require that reverse dependency.

## Refresh and checks

From the repository root, with Python 3.11 or newer:

~~~powershell
py -3 -X utf8 code/rust/physics_inventory/build_inventory.py
~~~

A refresh refuses to reuse a detailed note when its source SHA-256 has changed.
Reinspect that note against the changed code before updating its hash. The
generator's output is still a source inventory, not Rust execution evidence.

The validation report records the artifact hashes it checked. Regenerating the
inventory does not automatically renew that report.

Validation for this packet checks JSON/JSONL parsing, unique paths, full scan
coverage, source hashes, cited line bounds, note consistency and local Markdown
links. Exact performed checks are recorded in validation.json. Cargo and Lean
verification remain outside this source/documentation task.
