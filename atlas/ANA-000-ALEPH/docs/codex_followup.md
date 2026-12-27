# Codex follow-up for the last-literal report

AuthorityEffect: None.

The follow-up receipt (`evidence/receipt.v2.json`, historical path, not in current tree) records the original draft
build reproduction, the follow-up build, the Lean differential and mutation
runs, and the declaration axiom census.

## Formal results

- `selectOccs_flatten` and `restrict_flatten` compose two restrictions by
  selecting the second indices from the first index list and normalizing
  once. The first selection must succeed, even when the second index list
  is empty. Reordering and repetition are allowed.
- `BoundLLR` and `boundLLRCheck_exact` verify the expected input identity,
  the exact ordered source list (including repetitions), and the underlying
  LLR check. A caller must obtain the expected identity from its own trusted
  context. No cache or receipt integration is required to use this checker.
- `incremental_is_batch` expresses batch normalization by reflexivity.
  Acceptance of a normalized table says nothing about the consistency of
  the original table.

## Evidence scope

The axiom census covers explicit public source declarations in the three
last-literal modules, including all 74 declarations listed as pending in
the original receipt. The original reference-only sweep and the earlier
failed elaboration retain their own evidence. The failed
Lean elaboration log (`evidence/superseded/llr_laws2_contains_sorry_ax.txt`, historical path, not in current tree)
is superseded.
