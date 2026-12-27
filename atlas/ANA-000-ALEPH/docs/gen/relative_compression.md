# How many piles does your question need?

Lay down three cards numbered 0, 1 and 2. Start with no questions. All three give the same empty list of answers, so put them in one pile. You can now ask **“is it 0?”** or **“is it 1?”**. Predict the two piles you will get from each choice.

| Card | No questions | Is it 0? | Is it 1? | Ask both, in that order |
| --- | --- | --- | --- | --- |
| 0 | () | yes | no | (yes, no) |
| 1 | () | no | yes | (no, yes) |
| 2 | () | no | no | (no, no) |

Each one-question choice costs one question and produces two piles. The partitions differ. Card 1 stays with 2 in the first partition and separates from 2 in the second. Asking both gives three piles. Asking the same question twice leaves the same cards together.

## How Lean assigns a pile label

Supply the list of cards `D` and the ordered list of questions `Q`. A signature is the list of answers a card gives. The report `pQ D Q x` scans `D` and returns the **first card with the same signature as x**. For `D = [0,1,2]` and “is it 0?”, the labels are `[0,1,1]`. Reverse the list and the labels of the same three cards become `[0,2,2]`. Exactly the same pairs belong together. The exactness theorem speaks about members of the supplied list.

| Symbol or declaration | Terms and result |
| --- | --- |
| `SigEq Q x y`, `pQ_exact` | For members of `D`, equality of their pile labels is equivalent to agreement on every question in `Q`. |
| `pQ_adequate`, `pQ_coarsest` | For this list and family, any adequate report can be decoded into the pile label on `D`. Such a report may distinguish more pairs. |
| `descent_witness` | Supply a merged pair in `D` whose signatures disagree. Recursion through the question list supplies a question that separates the pair and cannot factor on `D`. |
| `absolute_adequacy_iff_injective` | To answer **every** finite family of natural-number questions, the report must distinguish every pair of different members of `D`. The archived proof uses the single question “is it x?” at a member of the colliding pair. |
| `dup_no_refine`, `postcompose_no_refine` | Repeating the family or appending a function of its existing answer list preserves every signature class. |
| `refinement_not_unique`, `refinement_tie` | Different families can split a pile in different ways. Two such families can have equal list length. This cost counts questions. |
| `chain_bounded` | For nonempty `D`, a chain of families adding questions and strictly splitting a represented class at each step has at most `D.length` families. A nonempty chain therefore makes at most `D.length - 1` strict moves. Duplicate cards can make the bound loose. |

## Where “every list” earns its place

Suppose a decoder works on today's list. Replace the list by the empty list and even the constant report can pass the test for the identity question: there are no members on which to check its answer. But a constant report takes 0 and 1 to the same value. One answer cannot recover both numbers.

Now suppose **every** finite list has a decoder for the same report and question. For any two inputs you can choose the list containing exactly those inputs. Its decoder forces their answers to agree whenever their reports agree. The quotient theorem then gives one global factor. This is the proof of `descend_iff_factorsOn_all`. The separate `fiberConstant_fixed_D_not_classConstant` gives the empty-list counterexample.

A question family and a rule for extending it are different data. This model bounds the length of chains **if** each move satisfies its strict refinement condition. Choosing “is it 0?” as the next question would require something beyond the tied one-question alternatives in the table.

Maintained reconstruction (`../../../../lean4/OmegaCodexEschaton/RelativeCompression.lean`, historical path, not in current tree) · Proofs at the frozen signatures (`../../../../lean4/OmegaCodexEschaton/RelativeCompressionCompat.lean`, historical path, not in current tree) · Signature owner (`../../../../lean4/Reasoning/ObserverResolution.lean`, historical path, not in current tree) · Native audit (`primitives__omega_codex_eschaton__verification__relative_compression.json`, historical path, not in current tree) · Comparison audit (`primitives__omega_codex_eschaton__verification__relative_compression_compat.json`, historical path, not in current tree)

**Teach-back.** With “is it 0?” as the first question, give one second question that splits a pile and one that cannot. Which part of the proof lets you pass from every list to all inputs?
