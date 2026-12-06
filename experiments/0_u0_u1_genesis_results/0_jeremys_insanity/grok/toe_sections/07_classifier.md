# 07 — Classifier

AuthorityEffect: None. This section records the four `KEEP` packets G11–G14. It states no new theorem. It does not join those packets into one statement, and it does not edit a packet, a verdict, or a card. Woland and Jesus have not sat.

Team 2 closed G11, G12, G13, and G14 as `KEEP` (`team_2_wdp/TEAM_VERDICT.md`). Each sentence below is a sentence those packets already keep. Kernel axioms are not Terms.

The shared `Int` classifier is `classifyThickenedAffine` at `fm/lean/WitnessedDifference/WdpBatch6.lean`, lines 56–62, which this note opened. The cover is `thickened_affine_dyadic_covering_bound` at lines 126–132 of the same file, also opened. The comments at lines 51–55 and 123–125 are not those statements.

## G11 — two branches, otherwise abstain

On `Int`, with no separation hypothesis and no sign on `eps`:

- `DECIDE_0` if and only if `y ≤ c0 + eps` and `y < c1 - eps`;
- `DECIDE_1` if and only if `c1 - eps ≤ y` and `c0 + eps < y`;
- otherwise `ABSTAIN_NO_RULE`.

The two positive clauses are disjoint. Abstain is only the failure of both conjunctions. It is not the condition of lying outside both thickened centers.

The comment at lines 51–55 says the function abstains on the overlap or outside the declared bands. The `if` does not say that. At `c0 = 0`, `c1 = 4`, `eps = 1`, `y = -5`, both `-5 ≤ 1` and `-5 < 3` hold, so the reading is `DECIDE_0`, and `-5` lies outside both intervals `[-1, 1]` and `[3, 5]`.

Under the further hypothesis `c0 + 2*eps < c1`, the far exterior is decided. At `c0 = 0`, `c1 = 5`, `eps = 1`, the point `y = -100` is `DECIDE_0` and `y = 100` is `DECIDE_1`. Moving either ray into `ABSTAIN_NO_RULE` is the reading G11 refuses. The carrier stays `Int`. A Rat twin with the same branches is not this definition.

## G12 — separated centers classify their own noise

If `c0 + 2*eps < c1` and `-eps ≤ e ≤ eps`, then `c0 + e` is `DECIDE_0` and `c1 + e` is `DECIDE_1`. On `Int`, `c0 + 2*eps < c1` is the same inequality as `c0 + eps < c1 - eps`. Both the separation and the noise bound are Terms of this implication. The classifier is still defined when either one fails.

Dropping separation does not keep the two conclusions. At `c0 = 0`, `c1 = 0`, `eps = 1`, `e = 0`, the only sample is `y = 0`, and both conjunctions fail, so the verdict is `ABSTAIN_NO_RULE`. A bound on `e` is not a substitute for separation. The open gap between the centers is not one of the two samples `c0 + e` and `c1 + e`. Separation of two centers is not a cover.

The negative statement at lines 97–111, that a sample from `c0` is not `DECIDE_1` and a sample from `c1` is not `DECIDE_0` even without separation, is a different theorem. G12 does not trade its conjunction for that negative statement.

## G13 — overlap abstain, and an empty interval

If `c1 - eps ≤ y` and `y ≤ c0 + eps`, then the classifier returns `ABSTAIN_NO_RULE`. Those two inequalities are the Terms. The implication does not assume that any such `y` exists.

If also `c0 + eps < c1 - eps`, no `y : Int` satisfies `c1 - eps ≤ y ≤ c0 + eps`. Emptiness is a fact about the order of `Int`. It does not delete the implication, and it does not say that every other `y` is decided.

The overlap is not the only abstain region. Under the same separation, a `y` with `c0 + eps < y < c1 - eps` fails both branches. At `c0 = 0`, `c1 = 5`, `eps = 1`, the overlap `[4, 1]` contains no integer, and `y = 2` is still `ABSTAIN_NO_RULE`. Emptiness of the overlap is not the claim that the classifier never abstains. The nonempty overlap is a different check: the packet’s example `(0, 3, 2)` abstains on that band. G13 is not a cover and not a ceiling.

## G14 — the cover, and the ceiling that is refused

The kept cover is an upper bound on `L`, not a bound on `N`. For every natural number `N` and all integers `cellWidth`, `eps`, and `L`, if

`cellWidth ≤ 2*eps`, `L ≤ (N : Int) * cellWidth`, and `0 ≤ (N : Int)`,

then

`L ≤ (N : Int) * (2*eps)`,

which is the cover `L ≤ N*(2*ε)` once `N` is read as that nonnegative coercion. `N` is an input. The inequality does not choose `N`, does not cap `N`, and does not say that `N` cells are required. There is no `c0`, no `c1`, no `y`, and no verdict in the statement. The proof step the packet records is multiplication of the width inequality by the nonnegative coercion of `N`, then transitivity of `≤`. Covering does not call `classifyThickenedAffine`.

`eps` may be zero or negative. The implication does not divide by `eps`.

The ceiling `2 + ceil((c1 - c0) / ε)` is not a theorem of these hypotheses. It is the failed stronger reading. At `eps = 1`, `cellWidth = 2`, `L = 0`, `N = 100`, with `c0 = 0` and `c1 = 1` used only inside the ceiling expression, the three hypotheses hold and `L ≤ N*(2*ε)` holds, while `2 + ceil((1 - 0) / 1) = 3` and `100` is not at most `3`. The same obstruction appears at `eps = 0`, where `(c1 - c0) / eps` is not a term and the inequality still holds. No filed packet states a ceiling as its theorem. Restoring `2 + ceil((c1 - c0) / ε)`, grafting far-exterior abstention onto the cover, or retargeting the carrier to `Rat` leaves the statement G14 keeps.

The comment at lines 123–125, which speaks of bounding a number of cell-membership queries, is not the theorem. The conclusion is an upper bound on `L`. No task, comparison class, or cost measure for a minimum number of cells is among the Terms.

## What G11–G14 do not supply

The classifier and the cover stay separate. Under `c0 + ε < c1 - ε` the classifier, not the cover, decides the outer rays and abstains on the open gap. The cover does not mention abstention. Neither statement is the ceiling.

These four packets do not discharge GEN-WDP-O01 through O05, OWE-4264, DER-9304, Tsirelson attainment, Born uniqueness, institutional standing, or a cosmological handover. They do not adopt a hash-invariance law, an all-temperature theorem, one merged 151, a `WD2-T1` alias, or a cost floor of 2.
