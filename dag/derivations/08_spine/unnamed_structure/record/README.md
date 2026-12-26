# The unnamed structure

The directionless floor is one supplied orbit of a fixed-point-free involution.
Quotienting equivariant maps by exchange gives uniqueness with source equality decisions.
Orientation requires a selected end. Equality decisions give the pointed universal property.
Binary selection prices uniform extraction. Per-object existence of a pointed-initial orientation costs unique choice into Bool.
The main floor results replay on the Bool presentation.

## Admissions in order

1. Lean core with its types, propositions, equality, inductives and named axioms.
2. A carrier with one nonempty orbit and a free partner map. This forces the involution law. The Bool model supplies two distinct constructors.
3. A selected end for the oriented comparison and decidable equality for its pointed universal property. Uniform binary selection suffices for both.
4. A separate Option extension for the third-place countermodel. It is outside the floor bill.

[C6 theorem table and proofs](C6/report.md)

## Six criteria

| Criterion | Unnamed structure | `oneOcc` |
|---|---|---|
| Non-trivial | FORCED in the one-orbit signature. `partner_supported` excludes a one-point carrier. | FORCED under C1's `Build` grammar for both tested bills. `oneOcc_nontrivial`. |
| Atom | OPEN in a grammar spanning the pointed and unpointed signatures. | Refuted among all pointed-witnessed-relation bills in C1's grammar. `oneOcc_not_atom`. |
| No container | Supported nonempty orbit. `unique_occurrence` and `rehouse_partner` recover the occurrence and preserve its relational data on the image. An ambient type is admitted. | Supported nonempty quiver, invariant under bijective re-housing. General injective enlargement can add an unoccupied place. `oneOcc_no_container`, `injection_adds_unoccupied`. |
| Local | Its bill is local to the given carrier. It implies the quotient map property in the stated decidable class. A converse in a larger class is OPEN. | The local bill with a Boolean readout agrees with initiality. The weaker irreflexivity bill does not. `local_iff_initial`, `beginningBill_not_local`. |
| No order | The pair quotient is invariant under exchange and no end is invariant under its own swap. | Reversal invariance fails in C1's relation test. `oneOcc_not_noOrder`. |
| Reflective | Sum and Option supply equivariant copies. The propositions subtype supplies an object and requires a readout for its Bool isomorphism. Both Reach verdicts are realized. | The selected Bool presentation models the strengthened bill. `oneOcc_reflective_bool`. |

## Open statements

- The [OWE-200 comparison](../../../../../research/owe_200/README.md) separates unique choice from binary selection in a choice-free set model. Transfer to sound Lean 4 rules remains open. OWE-201 still asks for a host-wide supply result.
- OWE-350 still needs untruncated identity in a univalent host or a Codex-native interpretation.
- The checker still needs a verified realization in its own language.
- A physical regime selector, and a claim that anything occurred, each need further premises.

The [registration record](registration.md) gives the DAG and spine locations for Unpointed, the oriented comparison and the side branches.

## Replay

Run the file-by-file proof, axiom and mutation checks from the repository root in PowerShell 7.

```powershell
./research/unnamed_structure/Check.ps1
```

The check compiles the required project imports with the pinned Lean toolchain
and writes products under the ignored Lake directory. It leaves the checked-in
axiom reports and historical receipts intact. Each amended statement has a
compiled refutation and a separate type-check rejection.

[Registration proposal](proposal.md) · [Branch reconciliation](C6/reconcile.md) · [Prompt review](C6/prompt_review.md)
