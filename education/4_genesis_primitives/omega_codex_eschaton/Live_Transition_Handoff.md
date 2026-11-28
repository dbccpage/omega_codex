# Independent review question for S1.3

**Question.** How much of an observer quotient does a stage map act on when `zero_pres` ranges over live pairs? Check the change of domain between a stage map, the live quotient, and the quotient of the entire carrier.

**Pinned inputs.** Use [the archived stage interface](https://github.com/dbccpage/omega_codex/blob/100e33f6562d6303f8a2d4d6b7b0cc74f4b0fe8d/atlas/archive/030_genesis/lean4/Derivation/DiffInterface.lean#L184-L194), [the maintained finite countermodel](https://github.com/dbccpage/omega_codex/blob/39e0088002f6df43205f412ab00167b8ba8831f1/lean4/OmegaCodexEschaton/ObserverPairsCompat.lean#L29-L72), and [the independent live-word bridge](https://github.com/dbccpage/omega_codex/blob/c738cc6418168f1be8e1190ae2b3d9024656cd09/experiments/computation/lean/ComputationReview/LiveQuotientContinuation.lean). Record the revisions used.

1. Check every field of `StageMaps` for the three-card example, including identity membership and liveness under each map. Exhibit the zero-related pair whose outputs have different reports.
2. Replace the whole carrier by the subtype of live inputs. State the source of the right to apply a map to that subtype and the source of well-definedness on its quotient. Check whether composing supplied maps into finite words introduces a new assumption.
3. For a total action on the whole quotient, write the necessary and sufficient preservation condition on representatives. Consider a class containing both a live and a dormant representative. Identify any stronger claim that the data actually imply.

Return the quantified statements, the smallest counterexample you can justify, and the exact inference it obstructs. An independent response belongs alongside its prompt and revision. This packet records the question; no external review has been performed for it.
