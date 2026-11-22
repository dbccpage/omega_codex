# Native replay of the four unique-choice theorems

Corrected Lean 4.33.1 checked the original types and proof terms of all four theorems in a new kernel environment with zero object axioms. The declaration stream contains the published `UniqueChoice` and `UniqueChoiceBool` definitions. Each input passes the same permitted-environment policy used by OWE-200. [Proofs](../../../../../lean4/Owe200/Review/internal_selection/ChoiceAsSections.lean) · [Native replay](../../../../../lean4/Owe200/Review/internal_selection/NativeChoiceReplay.lean) · [Verification receipt](receipt.json)

| Theorem | What the corrected kernel checked |
|---|---|
| `uniqueBool_iff_descriptions` | Unique choice into Bool is equivalent to mere existence of an operator selecting from every inhabited singleton predicate on Bool. |
| `unique_iff_descriptions` | Full unique choice is equivalent to the corresponding statement for every small output type Y. |
| `unique_iff_subsingleton_sections` | Full unique choice is equivalent to mere existence of a section for each small pointwise inhabited family of subsingletons. |
| `unique_of_subsingleton_elimination` | An operator eliminating `Nonempty A` into every subsingleton small data type A would imply the published full unique choice. |

The replay starts with `mkEmptyEnvironment 0`. The kernel installs 43 declaration inputs, generating 64 constants in all. For each theorem it checks the original proof against its type and the typed conversion between the theorem constant and that proof. The four dependency reports are empty. The fourth theorem takes the elimination operator as an explicit hypothesis. [Permitted native judgment](../../../../../lean4/Owe200/Review/checked_environment/TargetEnvironment.lean) · [Selection and model interpretations](README.md)

Run this command from this directory using the corrected binary and the pinned sources. The shared driver accepts three checkout paths. This native replay imports Lean4Lean and Batteries sources. The ConLeche path is used by the accompanying model replay.

```sh
python3 replay.py /path/to/lean-4.33.1/bin /path/to/lean4lean /path/to/batteries /path/to/con-leche
```
