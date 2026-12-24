# Derivation-unit taxonomy

The research archive is evidence, not a queue of derivations.  A derivation
unit is the smallest reusable result package: one theorem, lemma, hypothesis,
compressed invariant, or algorithmic result together with the definitions,
conditions, proof obligations, and executable checks that establish its stated
scope.  Splitting its prose into clauses does not create more derivations.

The source-group catalogue classifies original source statements, before they
were divided into claim-ledger clauses.  Its classes are deliberately distinct
from truth and from adoption by a consumer.

| Class | Meaning | Treatment |
| --- | --- | --- |
| `derivation_candidate` | The source names or states a theorem-like result, invariant, formal relation, bound, or algorithmic compression. | Consolidate into a named derivation only when a current consumer needs it. |
| `model_contract` | Definitions, assumptions, domains, interfaces, scope conditions, or admitted inputs. | Keep with the consuming derivation as a contract, not as a derivation of its own. |
| `executable_evidence` | Test, replay, fixture, experiment, checker, benchmark, or recorded run. | Attach as evidence to a result.  It does not itself establish a theorem. |
| `literature_scope` | Citation, comparison, external-result summary, or scope caveat. | Preserve provenance.  Do not import its result without a bounded bridge. |
| `archive_administration` | Versioning, release, tooling, licensing, build, path, or archival information. | Keep searchable outside the active derivation queue. |
| `expository_context` | Motivation, interpretation, narrative, informal explanation, or text too weakly structured for another class. | Keep as archive context.  It becomes active only after a consumer identifies a precise proposition. |

The catalogue is a deterministic, conservative first pass.  Its label means
only that the source text has the indicated shape.  It is not a proof,
scientific endorsement, or integration decision.  A group may be promoted to
a named derivation only with a compressed statement, explicit conditions,
dependencies, and evidence appropriate to its consumer.

This repository's reference implementation is at
`code/rust/src/bin/classify_derivation_units`. It takes a compatible DAG JSON
and an output path, or defaults to this repository's DAG and catalogue:

```text
cargo run --locked --manifest-path code/rust/Cargo.toml --bin classify_derivation_units
```

The output is [the source-group catalogue](../../dag/derivation_unit_catalogue.json).
The Atlas verifier regenerates the expected rows from the current DAG and
compares each source unit, member ID list, classification, and evidence field.
It also checks the catalogue totals against the taxonomy metadata in the DAG.
Other repositories may implement the same six classes in their native DAG
tooling. Their catalogue must retain the original-unit ID, member claim IDs,
classification, classifier signals, source types, and direct DAG-link count.
