# Next 1,000 derivation targets

Of 1,000 ready targets, 125 now have checked Lean results. Seven have [short research prompts](hard_problems.md) and two require observed engine runs. The other 866 are available in 18 worker packets. [Full queue](queue.tsv) · [125 proof records](results.tsv)

## Pick a worker packet

Filter the `worker_packet` column of `queue.tsv` to the desired number. Each row gives the target, its derived inputs, the line in the pinned DAG and a source hint where available. The DAG statement at that line defines the task. The first 17 packets have 50 tasks each. Packet 18 has 16. The `existing_name_matches` column flags 23 open rows whose claim mentions a theorem name already in the inventory. Check the hypotheses and all conclusions before assigning a result owner. For example, OWE-3055 asks for four matrix sizes and the matching theorem covers only the first. The ranges below refer to positions in the original selection and can contain intervening completed or separately assigned rows.

From the repository root in PowerShell, this prints the target IDs and inputs for packet 1. Change the packet number to hand out another set.

```powershell
Import-Csv dag/derivations/integration/next_thousand/queue.tsv -Delimiter "`t" |
  Where-Object worker_packet -eq 1 |
  Select-Object target, inputs, source_hint, title
```

| Worker packet | Tasks | First position and target | Last position and target |
| ---: | ---: | --- | --- |
| 1 | 50 | 6 · OWE-121 | 55 · OWE-8022 |
| 2 | 50 | 56 · OWE-8023 | 108 · OWE-3080 |
| 3 | 50 | 109 · OWE-3081 | 160 · OWE-3130 |
| 4 | 50 | 161 · OWE-3131 | 210 · OWE-3183 |
| 5 | 50 | 211 · OWE-3184 | 261 · OWE-3260 |
| 6 | 50 | 262 · OWE-3264 | 312 · OWE-3428 |
| 7 | 50 | 313 · OWE-3429 | 362 · OWE-3532 |
| 8 | 50 | 363 · OWE-3533 | 414 · OWE-3604 |
| 9 | 50 | 415 · OWE-3605 | 464 · OWE-3665 |
| 10 | 50 | 465 · OWE-3666 | 533 · OWE-3734 |
| 11 | 50 | 534 · OWE-3735 | 585 · OWE-3786 |
| 12 | 50 | 586 · OWE-3787 | 635 · OWE-3837 |
| 13 | 50 | 636 · OWE-3838 | 685 · OWE-3888 |
| 14 | 50 | 686 · OWE-3889 | 735 · OWE-3944 |
| 15 | 50 | 736 · OWE-3945 | 793 · OWE-4008 |
| 16 | 50 | 795 · OWE-4010 | 847 · OWE-4063 |
| 17 | 50 | 848 · OWE-4064 | 984 · OWE-4205 |
| 18 | 16 | 985 · OWE-4206 | 1000 · OWE-4221 |

## What was proved

* **18 new target proofs** include a constructive finite-table decoder or collision witness, the 324-case quotient census, the labelled irreflexive relation counts, and a counterexample in the original passage grammar. In the quotient census there are 180 closed cases. Only 72 commute with reconstruction. In the passage counterexample a live state with budget one protects (1,0). Its observation separates (0,1) after every finite event trace even though the reverse pair is unprotected. The original converse quantifies over live states with positive budget. Reachability from genesis would be a stronger hypothesis. [Quotient proof](../../../../fm/lean/Math/Reasoning/QuotientCensus.lean) · [Finite table](../../../../fm/lean/Math/Reasoning/FiniteTable.lean) · [Passage proof](../../../../fm/lean/Derivations/Reasoning/DirectedStability.lean)
* **19 pinned source reconstructions** cover state repetition and cyclic guests, two-token sign witnesses, growth of pairwise demands, three-valued satisfaction and the support of a contradiction. Each result links to the exact legacy revision. The native files retain the definitions and proof fragments needed for these claims. [Proof records](results.tsv)
* **85 named LGGR targets** match complete types in the pinned volume. Of these, one already had a matching owner, 47 reuse the source proof, and 37 have new arithmetic proofs eliminating the source proof’s dependence on classical choice. The declarations use `type_of%` so Lean checks the exact original quantifiers and every finite conjunct. The original and archived copies of the volume have SHA-256 `3c9749e8eda8269012c4d076f76256089ac80c809a0eb2a0d6abf110e62daf3f`. Terms such as “codebase audit” in the historical titles refer here to the archived formulas and fixtures. For example, OWE-4181 calculates a CHSH value from signs and defines CF = 2N in its last conjunct. Claims about measured software behavior or general contextual fractions would need their own evidence. [Source statements](../../../../lean4/LGGR/LggrVIII.lean) · [Constructive proofs](../../../../lean4/Reasoning/StreamingRecovery.lean)
* **Three additional targets reuse existing owners** for a constant detector, removal of uniform-rule items, and the absence of a terminal object in the specified category. The declaration for rule removal proves validity, strict shortening and preservation of total arity in one result. [Proof records](results.tsv)

The 12 new registered modules contain 203 checked declarations, including supporting lemmas. Their receipts bind source hashes and local import closures. The permitted kernel dependencies are propositional extensionality and quotient soundness. The 125 target count includes four direct uses of existing owners.

## Selection and verification

The snapshot has 2327 open obligations and 1970 ready obligations. Both 50-target assignments and OWE-08 were reserved. Worker 1 had already merged, leaving 51 ready rows covered by reservations. The first 1,000 other ready rows run from OWE-200 through OWE-4221. Their order follows the spine group, decreasing downstream reach, decreasing number of inputs, and numerical target ID. Only the three dependency edge kinds used by `next_owed` participate. A ready row has at least one input and every input is derived. The selection indexes all 1,000. The proof records identify the ones individually discharged. [Snapshot DAG](https://github.com/dbccpage/omega_codex/blob/9367d5ab29b3e1aa92a96f7cead4d4b1533ede54/dag/derivation_dag.json) · [Queue implementation](../../../../code/rust/checks/checks_g03/next_owed.rs) · [Worker 1](../parallel_50_after_3391/README.md) · [Worker 2](../parallel_50_4305_4354/README.md)

An independent run of the repository’s Rust `frontier` function matched all 1,000 IDs, spine groups and input counts. Every new receipt and the three distinct reused module receipts replayed. Lean rejected six deliberately broken proofs. The changes were inspecting only self-pairs, changing 180 closed cases to 181, reversing the protected pair, admitting a single-letter source, duplicating a Boolean assignment branch, and replacing the minimum-slack result with falsehood.

With the pinned Lean toolchain and Cargo workspace, replay any module by substituting its name and receipt from `results.tsv` in the following command.

```sh
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 \
  --bin check_primitive_difference -- --module Reasoning.FiniteTable \
  --verify-receipt dag/derivations/integration/next_thousand/FiniteTable.json
```

The root project registers `LGGR.LggrVIII` from `lean4/LGGR/LggrVIII.lean` as the import for the 84 streaming-recovery declarations. From the repository root, run `lake build Reasoning.StreamingRecovery`, then replay the registered receipt.

```sh
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 \
  --bin check_primitive_difference -- --module Reasoning.StreamingRecovery --verify-receipt
```
