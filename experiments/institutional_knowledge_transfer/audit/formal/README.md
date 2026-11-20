# Formal audit

The working checkout is pinned to Lean 4.33.0. The paper archive also contains Lean 4.35.0 sources. A declaration name alone can identify two implementations. Locate a result by its source path, revision or source digest, and fully qualified declaration.

| Source | Precise result | Boundary |
| --- | --- | --- |
| DER-01, `PrimitiveDifference` | A witnessed occurrence of an irreflexive relation has unequal endpoints. The universal implication for all pairs characterizes irreflexivity. | A record, sender, receiver and meaning require further constructions. A type with no inhabitants satisfies irreflexivity without producing a witnessed pair. |
| DER-13002, `Reasoning.ReportDescent` | An integer-valued task factors through a report on `Fin n` exactly when all same-report pairs have the same answer. With an extra `Fin k` memory, `j` distinct answers in one fibre require `j ≤ k`. | The proof constructs a lookup table from the case list and the task. Real acquisition, memory writes, access and later use need terms of their own. |
| IK-02 and IK-03, archived `Core` | A decoder on the occupied subtype exists by selection from each inhabited fibre. Indexed profiles are recovered coordinatewise. | The archive census lists `Classical.choice` for the existential decoder. A raw outside-image input has no inhabitant of this decoder's input type. |
| DER-10601, active `InstitutionsCore` | The corresponding image is presented as a quotient. `Quot.sound` identifies two equal-summary records and `Quot.lift` descends the task. | This is a separately versioned implementation. Receiving a raw symbol does not furnish an effective preimage or a quotient-class constructor from the symbol alone. |
| DER-209 and archived IK-05 | A full-case sender and a shared table can reuse side-message indices between prior fibres. The exact fixed-bit threshold is the ceiling binary logarithm of the largest number of distinct answer profiles in one fibre. | The archive's own IK-05 ledger assigns a written counting proof. The later registered module realizes the construction. An encoder with only a partial observation may have to use one label consistently across several fibres. |
| DER-11010 and DER-11 | A deterministic sender's message separates every edge of the conflict graph exactly when its summary and the receiver's side information determine the target. Both registered modules contain finite table-decoder constructions. | The formal graph is allowed to have loops. An unobserved sender symbol contributes no edges. The number of codewords, fixed width, codebook cost and actual cost of issuing or checking a message are distinct quantities. |
| DER-10608 and DER-10575 | Panel completion is equivalent to separation of every initially tied, target-different pair. A plan restricted to agreed queries returns equal outputs on indistinguishable cases. | The panel equivalence uses four local finite-list lemmas. The adaptive-plan corollary calls a theorem in the imported module. General solver optimality uses additional terms. |
| DER-10609 and DER-10592 | Pair subsumption is necessary and sufficient for transfer of warrant over all Option-valued reports. Anchored improvement preserves external warrant under explicit refinement/anchor terms. Deleting a redundant tap saves an instruction with identical output on every target card. | The three warrant proofs do not invoke one another. The tap model has no readout for downstream learning, explanation or review. |
| IK-06, DER-10577 and DER-10517 | The Boolean equality–inequality triangle has full singleton projections and pair witnesses but no global assignment. The four GHZ parities are inconsistent with jointly preassigned values. | An institutional claim about a Bell model would need explicit contexts, overlap identifications, support or probabilities, and the matching hypotheses. A constant transcript alone gives no such contradiction. |

The 27 claim rows are in [claims.json](claims.json). The canonical receipt separately records constants in the *type* and constants in the *proof body*. Both lists can include core operators and elaborator-generated helpers. Source file imports are recorded independently. A relevant neighbor or shared source import does not itself establish a proof dependency. The worktree's historical receipts remain unchanged.

## Replaying

From the repository root use a compiled matching checkout. A matching existing library is at `.lake/build/lib/lean` in that checkout. The script checks the current and cached source trees against the transitive source digests in the registered receipts, the pinned toolchain commit, the recorded Lake keys and the declaration-specific kernel reports. The archived packages are inspected against their recorded source digests. The script never starts Cargo, Lake or a full proof build.

```powershell
python experiments/institutional_knowledge_transfer/audit/formal/python/replay.py --cache-repo <matching-checkout> --lean <pinned-lean-executable>
```

The core ingredients for replay are `RetentionAndRefusal`, `WitnessedDifference.SequentialRetention`, the other modules in the script's `CENSUS` list, and the imports of the institutional source fixture. On a checkout with those own compiled dependencies, omit `--cache-repo`. Use `--record` to write only the three new audit receipts. The checker validates the exact quotation at every primary claim location before invoking Lean.

- [Local interface](../../lean4/PartialSender.lean) fixes a prior-first pair input and binary message width. It invokes the actual DER-11010 theorem and the DER-11 decoder. The existing coloring theorem dates from before this experiment.
- [New proof receipt](../../receipts/formal_new.json) records the direct body/type constants, transitive axioms, command, source hash and positive and negative boundary controls.
- [Canonical formal receipt](../../receipts/formal_canonical.json) distinguishes recorded prior kernel elaboration from current compiled-environment inspection. It checks sources, transitive imports, toolchain, selected dependency sets and outputs.
- [Edition receipt](../../receipts/formal_editions.json) separates the 4.35 archived institutions and Bell censuses, the active scoring and correction code, and the separately submitted institutional correction machine. The submitted source member contains the retry, append-soundness and longitudinal-transcript declarations named in the later manuscript. The checked-in earlier file has different bytes.

## Open bridges

1. Build a passage from a primitive witnessed pair to a retained, shared presentation. Supply both parties, writing and later readout, a channel, and a target-sensitive cross-party interpretation. An irreflexive witness and a constant report do not provide this data.
2. A pooled decoder uses all assigned inputs. To attribute the result to an institution, exhibit a permitted delivery path, a receiving role, a correct decoder and an authorized decision or correction, with the required costs and access terms. An access cut can leave the pooled mathematical function intact.
3. For a target-dependent inference from synthetic teaching to human understanding, supply a preregistered task, held-out applications or explanations, baselines, observable attribution criteria and actual observations. None of the audited Lean proofs supplies evidence about a person's experience.
4. For transfer from a benchmark to an external task, exhibit the relevant pair subsumption (or prove a transfer result for the actual restricted report family). The existing universal equivalence does not identify an exhaustive real-world question family.
