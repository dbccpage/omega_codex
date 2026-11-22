# FABLE referee report: packet r23 (items 1 and 2)

## PROVED (checked in source; axioms re-printed against existing oleans)
- `projEquivU_correct`, `projEquivCCZ_correct`, `projEquivCCZU_correct`, `choiInnerCCZ_correct`, `bigCQ_book`: `[propext, Quot.sound]`. No `sorry`, `axiom`, `native_decide`, `partial`, or `implemented_by` in `lean/`. Fixtures use kernel `decide`.
- Statements match the packet; `applyG` is the standard unnormalised H, S, CX, CCZ. No definitional cheat found.
- Cubic terms are neither mis-signed nor double-counted. Conjugation triples the phase, and 3·2abc ≡ 2abc (mod 4) by `cubVal_even`; `allCub` concatenates both lists.

## IMPORTED (prose, not Lean)
- The reading "U1 = z·U2, |z| = 1" is not formalised. My hand check says it is faithful both ways: when run C1 ≠ 0, the ratio z·√2^(h1−h2) is a quotient of Gaussian-integer entries, so a, b exist, and |b|²/|a|² = 2^(h1−h2).
- Unitarity of the gates is nowhere proved. This matters (see scope).

## Scope problems
1. **The extra integer check is vacuous.** For every H/S/CX/CCZ word, ‖run C‖² = 2^(q+h), so N2·2^h1 = N1·2^h2 always holds and `projEquivCCZU` equals `projEquivCCZ` (likewise `projEquivU` and `projEquiv`). No fixture can separate them; `S ≠ I` is already rejected projectively. Item 1 is a correct theorem with no decision content on this gate set.
2. **The "C1 nonzero" clause** is likewise always true, but unproved, so it must stay in the statement for now.
3. **The branch count is not a cost bound.** `bigCQ_book` is a list length. The decision runs three evaluations, 2^(2c1) + 2^(2c2) + 2^(c1+c2) AQ calls. `steps_le` is not composed with it. There is no deduplication (CCZ·CCZ books 2), and no lower bound.

## Brute-force comparison (q ≤ 3)
Independent numpy matrices (normalised H) against Lean `#eval`.
- 641 pairs: 210 random, 240 identity-rewrites (HH, S⁴, CX², (SH)³ phase, CCZ argument permutations), 180 perturbed near-misses, 11 hand cases.
- `projEquivCCZU` agreed on **641/641** (257 equal, 384 unequal). `projEquivCCZ` agreed on 641/641.
- 134 pairs contain CCZ (48 equal).
- Lean U and projective verdicts differed in 0 cases. ‖run C‖² = 2^(q+h) held for all 1282 circuits. Book length = #CCZ1 + #CCZ2 in 641/641.

## SPECULATION (from memory, no literature search)
- Known: path-sum equivalence checking (Amy), the Hilbert–Schmidt/Choi overlap test, and 2^(#non-Clifford) branching. Stabilizer-rank methods beat 2 per CCZ.
- Possibly new: only the artifact, a core-Lean, kernel-checked decision procedure for Clifford+CCZ. No new mathematics.

## VERDICT
Sound; item 1 mis-scoped. Accept item 2 as a formal artifact. Reword item 1 as "the scale condition, automatically satisfied", and reword the branch count as "outer-sum size of one of three evaluations".

**Next step:** prove ‖run C‖² = 2^(q+h). That removes the nonzero clause and the integer check, and collapses the test to one evaluation: gn(choiEvalCCZ C1 C2) = 4^q·2^(h1+h2), cost 2^(c1+c2).
