# DER-12900. Checking against blind search for reach certificates

Milestone 9 of [the ten milestones](../08_spine/milestones/top_ten_milestones.md) (P versus
NP: search against checking), sub-derivations 1 and 5. P versus NP stays open (OWE-51). This
slice keeps two costs apart on one declared cost model: the cost of checking a reach
certificate of DER-702, and the cost of finding one by blind enumeration.

## §1. Cost model (the terms of this slice)

One unit per mark compared, per list cell walked and per mark written into a new word. Every
counted function in `../../../fm/lean/Math/Computation/CheckSearchCost.lean` returns the answer of the DER-702
function it counts (`stripC_fst`, `getC_fst`, `dropC_fst`, `applyMoveC_fst`, `runC_fst`,
`checkC_fst`), so the count is attached to the same computation. Another unit-cost model gives
other constants; the shape of the bounds is what is carried.

## §2. Checking: a cubic budget

`R` rules, sides of length at most `L`, start `s`, target `t`, certificate `c`:

| Theorem | Content |
| --- | --- |
| `applyMoveC_cost_le` | one move costs at most `R + 1 + 2·|w| + 2L` |
| `applyMove_length_le` | a move lengthens the word by at most `L` |
| `runC_cost_le` | `n` moves cost at most `n·(R + 1 + 2(|s| + nL) + 2L)` |
| `checkC_cost_le` | the check costs at most `|c|·(R + 1 + 2(|s| + |c|L) + 2L) + |t| + 1` |
| `checkC_cost_cubic` | with `N` bounding `R, L, |s|, |t|, |c|`: at most `5(N + 1)^3` |

## §3. Blind search: exactly `(R(B + 1))^n` checks to refuse

`movesUpTo R B` lists the `R(B + 1)` moves with index below `R` and offset at most `B`;
`certs ms n` lists the `|ms|^n` certificates of length `n`. `blindSearch` tries them in order:

| Theorem | Content |
| --- | --- |
| `blindSearch_sound` | a returned certificate gives `Reach` and has length `n` |
| `blindSearch_complete` | an accepted certificate with indices below `R` and offsets at most `B` is always found |
| `blindSearch_tries_le` | at most `(R(B + 1))^n` checks |
| `blindSearch_refusal_tries` | a refusal makes exactly `(R(B + 1))^n` checks |

## §4. Fixtures (decided)

Swap rule `1 2 -> 2 1`:

| Task | Check cost | Budget | Search tries |
| --- | ---: | ---: | ---: |
| `1 2 2 2 -> 2 2 2 1`, 3 moves | 29 | 83 | 7 of 64 |
| `1 2 2 2 -> 2 1 2 2` (wrong target) | | | 64 of 64, refused |
| `1 2^5 -> 2^5 1`, 5 moves | 62 | | 311 of 7776 |

Discovery here costs 311 checks against one.

## §5. Checks

- Lean: 38 theorems, core only, axioms within `propext` and `Quot.sound`; receipt
  `lean_receipts/computation_check_search_cost_verification.json`.
- Mutations: `code/rust/checks/checks_g09/tests/test_check_search_cost_mutations.rs`, 8
  statement mutants (a free final compare, a free rule lookup, a move that never lengthens the
  word, the constant 4 for 5, a search that skips the last offset, a refusal that stops early, a
  find one try earlier, a shorter found certificate); all fail to compile.
- Rust: kernel `code/rust/math/information_theory/check_search_cost.rs` repeats the fixture counts; the
  independent check `code/rust/checks/checks_g08/tests/test_check_search_cost.rs` runs every
  one-rule system with sides of length at most 2 over marks {1, 2}, every start of length at
  most 3 and `n ≤ 2`: blind search at `B = 7` accepts exactly the breadth-first targets, every
  counted check stays within the Lean budget, and every refusal tries `8^n`.

## §6. What stays open

- The count is for one algorithm, blind enumeration in a fixed order. No lower bound for any
  search algorithm is stated. A lower bound needs a task, a comparison class and a cost
  measure (AGENTS.md); none is fixed here.
- Completeness is for the declared length `n` and offset bound `B` only. Reach under an
  arbitrary rule list has no certificate length bound given in advance.
- OWE-51 (P versus NP) and OWE-119 (search over a family of presentations) are not answered.
  The edges from this node to both are `motivates_bridge`.
