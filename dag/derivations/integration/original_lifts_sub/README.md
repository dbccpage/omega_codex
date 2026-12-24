# Four original Lifts signatures with constructive rational subtraction

The repaired Lean 4.33.0 build checks all four theorems at their original public names, with the original `Rat`, `Gate`, `admits`, and hypotheses. Every proposition and every proof prints exactly `[propext, Quot.sound]`. The stock compiler and library reproduce the earlier choice dependency for all eight audits. [Full axiom report](axioms.txt) · [Historical receipt](../agent3_grade_one_fixtures/OriginalRationalGates.json)

| Obligation and historical statement | What the gate does on these terms | Historical proof with only the core repair | Repaired proposition and proof |
| --- | --- | --- | --- |
| [OWE-4640 · guardrail_rejects_before_primary](../../../../fm/lean/Math/Tfqm/Imported/OperatorLifts/Lifts.lean#L221) | Given primary descent, refuse a nonfinite ratio or an RCL above the cap. | Pass | [Both pass](axioms.txt#L47) |
| [OWE-4643 · primary_decrease_accepts](../../../../fm/lean/Math/Tfqm/Imported/OperatorLifts/Lifts.lean#L233) | With a finite ratio inside the cap, accept a primary decrease beyond the tolerance. | Pass | [Both pass](axioms.txt#L49) |
| [OWE-4644 · primary_increase_rejects](../../../../fm/lean/Math/Tfqm/Imported/OperatorLifts/Lifts.lean#L240) | With a finite ratio inside the cap and nonnegative tolerance, refuse a strict primary increase. | Uses choice | [Both pass](axioms.txt#L51) |
| [OWE-4645 · secondary_increase_rejects](../../../../fm/lean/Math/Tfqm/Imported/OperatorLifts/Lifts.lean#L249) | With the guards satisfied and primary score between the tolerated lower bound and the current score, refuse a strict secondary increase. The tolerance is nonnegative. | Uses choice | [Both pass](axioms.txt#L53) |

## Arithmetic and proof terms

In the pinned library, `Rat.sub` reaches `Rat.normalize.reduced` through normalization. Its proof calls `Int.natAbs_ediv_of_dvd`, whose dependencies include `Classical.choice`. Exact divisibility gives `(num / g) * g = num` for the positive gcd `g`. Taking absolute values and cancelling `g` supplies the same reduction proof. Both executable intermediate-representation files for `Init.Data.Rat.Basic` compare byte-for-byte equal to the installed release. [Core patch](rat-normalize.patch)

The original `grind` proofs of the shared order lemma and three local negations introduce classical contradiction independently of subtraction. The repaired order lemma proves `a < b → ¬ b < a - e` for nonnegative `e` by multiplying through by positive denominators. The three local steps use the original hypotheses with `Rat.not_lt.mpr`. The first two gate proofs replay verbatim. [Order proof](../../../../fm/lean/Math/Reasoning/GradeOne/OriginalLiftsSub/Order.lean) · [Lifts proof patch](lifts-proofs.patch)

For every pair of rationals, the stock and repaired builds each prove that subtraction returns the same numerator and denominator. With `n = a.num * b.den - b.num * a.den`, `d = a.den * b.den` and `g = gcd |n| d`, the fields are `n / g` and `d / g`. The agreement proposition and proof both pass the allowlist in the repaired build. For the gates, `type_of%` captures each original proposition independently of its proof. Four definitional equalities check every binder and hypothesis against an explicitly written signature. [Statement and agreement audit](../../../../fm/lean/Derivations/Reasoning/GradeOne/OriginalLiftsSub/Audit.lean) · [Agreement output](axioms.txt#L45)

## Replay

Run from the repository root with Git and the pinned Lean 4.33.0 release, including its shipped sources.

```sh
lean --run fm/lean/ProofChecks/Reasoning/GradeOne/OriginalLiftsSub/Replay.lean
```

The replay verifies the Git blobs for the two upstream Lean sources, the archived Lifts source and its receipt. It also checks the four obligation-to-theorem assignments against the historical worksheet. It compiles three times in a temporary directory, first with the stock library, then with the core patch, and finally with both patches. The last build recompiles the unchanged `Init.Data.Rat.Lemmas` against the repaired normalization proof. Lean's module setup selects these artifacts for the process. An optional Lean file argument lets a caller import `tfqm.Imported.OperatorLifts.Lifts` and use the repaired public declarations in that same build. [Replay driver](../../../../lean4/Reasoning/GradeOne/OriginalLiftsSub/Replay.lean)

Each stage runs `#print axioms` on the propositions and the proofs and compares the output to the recorded sets. A second check walks the actual dependency terms, rejects forbidden axioms, and submits the repaired terms to an empty Lean kernel. The driver requires exactly one Lean error for each expected refusal. The check refused `Classical.choice` in each of the first two stages and rechecked 14 roots from 1,675 declarations in the final stage. Native `Rat.mul` still prints `Classical.choice` in all three stages. The other eleven rational-gate obligations in the historical packet remain outside this repair. [Kernel replay](../../../../lean4/Reasoning/GradeOne/OriginalLiftsSub/KernelReplay.lean) · [Refusals and kernel result](axioms.txt) · [Scope of the original packet](../agent3_grade_one_final/rational-gates-choice-prompt.txt)
