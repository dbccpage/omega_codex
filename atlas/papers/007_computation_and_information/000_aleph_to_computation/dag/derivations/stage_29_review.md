# Reading the Stage 29 computation index against the DAG

AuthorityEffect None

## Statement

The pinned Stage 29 README has 22 primary claim sections and reports 26 referencing claims. At the computation guide revision, **42 distinct DAG nodes have an explicit dossier reference inside that folder**. All 22 primary records have matching statements and incoming edges. The other 20 are DER-188, OWE-4264, OWE-9000, OWE-10900 and DER-44977 through DER-44992. The last sixteen account for the difference between 26 and 42 when the four earlier cross-references are included. This count considers the guide’s `artifacts.doc_refs` field. The README’s 136-file census explicitly predates its index and ledger files. [Retained index](../../../../../../dag/derivations/29_computation/README.md) · [Reconciliation at the guide revision](stage_and_relabeling_evidence.json)

## Holds On (Terms)

The guide and the index are pinned separately by their byte hashes. A primary record assigns a claim one home. A dossier reference, an input edge, a theorem declaration, a performed check and an open proof obligation convey different things. Of the 46 incoming links across these 22 records, 22 supply terms, eight are labelled `derives`, ten `extends_to`, and six `motivates_bridge`. The importer checks the endpoints, types and notes of these links. It also checks the 16 linked Lean receipts against the precise source and recorded import hashes. Those receipts contain 754 declaration entries. Every displayed Rust gate in this particular index says `NONE`; other archived runs have separate evidence. DER-363 illustrates why the kinds matter. Its argument template mentions a Lean module named `none` while its actual evidence is exact rational Rust fixtures. [Full record and cited paths](stage_and_relabeling_evidence.json)

## Discharges / Extends

| Route through the index | What carries forward |
| --- | --- |
| DER-182–184 | Rewriting supplies a rule interface. The move to bits uses a pointed two-slot carrier. The NAND construction also requires a two-input operation. Binary word coding needs a letter enumeration and a positive width to recover lengths on a one-letter alphabet. [Relative naming](cmp-004.md) · [Boolean coupling](cmp-006.md) |
| DER-185–187 and cross-reference DER-188 | Counting bounded NAND circuits gives some missing truth table. A bounded word search needs a complete alphabet, and finite rules can still grow unbounded words. The machine-to-word equivalence assumes a represented configuration and a blank-padding convention. DER-188 adds the diagonal argument with its own program-system terms. [Tape model](cmp-010.md) · [Halting](cmp-012.md) |
| DER-189–191 | A report can support a verdict only if validity is constant on each attained fiber. A halt marker still needs an interpretation. Polynomial transport charges encoding, output size and the witness guard. The explicit cost-model term appears in DER-191; the individual model inputs named in other claims often appear only in the statement prose. [Continuation](cmp-008.md) · [Tape classes](tape_classes.md) |
| DER-192–194 | Tags correspond to bounded colourings. A CNF with forced auxiliary values preserves the count of zeros of a well-formed Boolean polynomial. The repair and threshold results concern supplied scalar recurrences. Using a device requires a physical error model that satisfies the recurrence hypotheses. [Counting](cmp-018.md) · [Fault tolerance](cmp-025.md) |
| DER-363 and five rows with bucket OWED | OWE-119 points to a later two-bit parity example. Reading a supplied parity coordinate takes one probe; producing it from two raw bits still takes two. OWE-4076 points to DER-32076 for the rank nonconvexity result. OWE-4075, OWE-4077 and OWE-4078 still carry open statuses in this snapshot. [Cost of the observation](cmp-013.md) · [Projection examples](projection_obstruction.md) |
| DER-11000 and DER-12900–12902 | Existence of a null cut does not price the search for it. A cubic bound prices one certificate verification. A blind enumerator’s refusal count prices that enumerator. A supplied sign-reversing involution leaves a sum over fixed points. Producing a suitable involution and finding a short certificate need separate arguments. [Verifier](cmp-015.md) · [Counting and cancellation](cmp-018.md) |

## Counterexamples / Excluded Scope

DER-183’s machine-readable `holds_on` lists the host. Its text adds the reference point, the two-slot coverage hypothesis and the supplied NAND. The local graph therefore has explicit reference, readout and coupling terms. Importing only `holds_on` would hide the step where these capabilities enter. Likewise the historical text of DER-191 contains both an earlier open Turing-instance question and a later pointer to OWE-54 and OWE-62. The guide’s typed links route to the clocked binary TM and uniform tape-machine results. OWE-51 stays open. [Named binary terms](cmp-004.md) · [P versus NP](cmp-017.md)

A discharge label alone can also overstate a result. OWE-10900 is marked discharged by DER-16202. That theorem bounds certificate size for the fixed zero-deletion rule in arbitrary contexts. OWE-52 points to DER-16200’s bounded-tap Boolean tape and supplied clock. Neither row gives a polynomial-length certificate for every reachable instance of arbitrary rewriting. The record stores the exact statements of the resolving nodes so that later readers can check their quantifiers. [Reach and bounds](cmp-007.md) · [Reduction obligations](cmp-016.md)

## Lean / Rust / Receipt Pointers

The source audit checks declaration counts and displayed names, registered Rust-check paths, dossier paths, the source and transitive imports in each archived Lean receipt, and the actual axiom sets recorded there. The count of 754 includes helper declarations. The linked matrix lists the local computation cards to consult for every primary row and every additional referencing node. [Audit code](../../code/claims/stage_and_relabeling.py) · [Exact receipt](stage_and_relabeling_evidence.json)
