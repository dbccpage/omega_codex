# Last-literal report audit harness

AuthorityEffect: None.

This directory is the specialized LLR audit lane within [Aleph IR](../README.md). It retains the independent last-occurrence oracle and existing Lean owners. Historical receipts retain the paths and hashes from their tested revisions; relocation does not constitute a new verification run.

This directory records the reference and Lean audits and the import walk for the finite last-literal report modules. A hash in the receipt identifies bytes. It does not prove a theorem.

The Lean sources are:

```text
fm/lean/Aleph/0.8.1.0.2.LastLiteralReport.lean
fm/lean/Aleph/0.8.1.0.3.LastLiteralReportLaws.lean
fm/lean/Aleph/0.8.1.0.4.LastLiteralReportReadout.lean
```

`reference_sweep.py` is reference-only. It does not import Lean, call `lake`, or use `dedupL` or `fiberIdx`. Its seven mutations are candidate certificates compared with the reference pair. They are not mutations of the Lean checker.

`import_audit.py` follows explicit `import` lines from `0.8.1.0.4.LastLiteralReportReadout.lean`. A path under `fm/lean/Math` is not a Mathlib import. The walk is not a census of every Aleph file.

From the root package with Lean 4.33.0, build and run the differential audit.

```sh
lake build 'Aleph.«0.8.1.0.4.LastLiteralReportReadout»'
python3 -B omega_engine/alephir/llr/differential_check.py
```

The differential audit runs `llrOfRows` and `llrCheck` in Lean against the Python oracle. It also runs alternate Lean checker implementations and records an input that exposes each changed behavior. The same command prints axioms for the explicit public declarations in the three modules.

See the [follow-up note](codex_followup.md) for flattened restriction and source binding, and the follow-up receipt (`evidence/receipt.v2.json`, historical path, not in current tree) for exact source and evidence hashes.

## Adversarial verification, milestone 1

Single-agent review. AuthorityEffect: None. The terms are finite ordered lists
of natural-number literals, exact list equality, and the pinned Lean 4.33.0
root package. The baseline source is `a234954e1a900ccb30f39a844e2b9821d7a55b84`.
Its ten v2 source entries matched their Git blobs and SHA-256 digests, and all
four log digests matched. From an empty build directory, Lake rebuilt all 23
project modules (24 jobs). The reference sweep, suffix import walk, and
7,508-case Lean differential reproduced, including detection of all seven
checker mutations. Lean's resolver independently reached the same 23 sources.

At tested source `5798110800f082df380b4596f8bd734b7efa37b9`, the two targets
built together from an empty directory (25 jobs). The compiler audit checked
module ownership, types and transitive axioms for 114 explicitly declared
public names across four LLR modules. The closure contains 24 project sources
plus the pinned toolchain's Init boundary. The observed axioms were
`propext` and `Quot.sound`. A proof attempt using core permutation and range
lemmas pulled in `Classical.choice`; constructive order proofs removed it.

**Canonicality.** `structural_iff_decode_normalize` proves that a certificate
decodes and normalizes back to itself exactly when its indices are bounded,
its dictionary entries distinct, every slot occurs, and the surviving final
occurrences have strictly increasing labels. `structuralCheck_exact` connects
the executable check to those four conditions. The differential compared Lean
decode, normalize and structural checking with a last-position Python oracle
on all 13,640 certificates with words of length ≤4 over 0–3 and dictionaries
of length ≤3 over 0–2. Exactly 121 were canonical.

**Counterexamples.** Each fixture violates just its named condition. Dropping
bounds or coverage first fails at total length one. Violating distinctness
while covering every slot requires two dictionary entries and two occurrences.
Violating order with bounded indices also requires two of each. A word may
use a slot repeatedly, e.g. `([0,0], [7])`. [Minimal fixtures](canonical_counterexamples.json)

**Receipt contract.** `boundLLRCheck_reconstructs` recovers the complete
ordered source/literal rows by zipping the stored sources with the decoded
column. `boundLLRCheck_unique_input` proves that two acceptances of the same
bound certificate force equal expected identifiers and equal rows. A Woland
consumer can include context, schema and normalizer version in its expected
identifier. If two external contexts supply the same identifier and rows,
the checker receives identical inputs. Authenticating their origin remains
a consumer obligation. The existing receipt representation suffices.

Reproduce from the repository root with the pinned toolchain:

```sh
lake build 'Aleph.«0.8.1.0.4.LastLiteralReportReadout»' 'Aleph.«0.8.1.0.5.LastLiteralCanonical»'
python3 -B omega_engine/alephir/llr/compiler_audit.py
python3 -B omega_engine/alephir/llr/canonical_check.py
python3 -B omega_engine/alephir/llr/differential_check.py
```

| Next obligation | Depends on | Acceptance |
|---|---|---|
| Typed occurrence selection | Existing guarded flattening law | Relate finite index maps to successful partial selection and prove composition. |
| Combine canonical chunks | Structural characterization | Prove the append law, identity and associativity, including renumbering shared literals. |
| Broader mutation campaign | Typed selection and combination for their respective mutants | Distinguish decoder, normalizer, dictionary, selector, binding and combination mutants and record each rejection class. |
| Demand transport and broader IR | Checked transformations | Relate merged classes to existing obstruction and relative-compression results before proposing a shared BQNF contract. |

## Typed selection and append

`OccurrenceSelection n m` maps each of the `m` output positions to a
`Fin n` input position. `OccurrenceSelection.select_comp` identifies
successive selections with function composition, including reordered and
repeated occurrences. `OccurrenceSelection.selectOccs_iff` characterizes
successful partial selection by a typed selector with exactly the supplied
index list. Both stages of an untyped composition still have to succeed
before the typed law applies.

`combine_normalizeColumn` proves that combining the normal forms of `u`
and `v` equals the normal form of `u ++ v`. A literal found in the right
dictionary takes its final-occurrence order from that dictionary. The left
dictionary contributes its remaining literals in their original order.
The operation builds a translation table for each dictionary and relabels the
two words without expanding either value column. `combine_reconstructs`
establishes structural validity and exact reconstruction from two structural
certificates. `combine_assoc`, `combine_empty_left`, and `combine_empty_right`
give associativity and identity on the same domain. The contract concerns
ordered value columns. Source identity and consistency remain obligations of
the row-binding checker.

```sh
lake build 'Aleph.«0.8.1.0.4.LastLiteralReportReadout»' 'Aleph.«0.8.1.0.6.OccurrenceSelection»' 'Aleph.«0.8.1.0.7.LastLiteralAppend»'
python3 -B omega_engine/alephir/llr/compiler_audit.py --composition
```

The compiler audit covers 26 project sources and 133 public declarations.
The observed axioms are `propext` and `Quot.sound`.
An independent Python last-position oracle agreed with the Lean combination
on all 1,600 pairs of columns of length at most three over three literals.
The earlier 7,508 row and 13,640 certificate comparisons also passed.
