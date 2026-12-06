# Team 2 — finite witnessed difference

Reader 1: prose and math for G11–G15, opposition for G16–G20.
Reader 2: prose and math for G16–G20, opposition for G11–G15.
Developer 1: Lean and Python for G11–G15.
Developer 2: Lean and Python for G16–G20.
The arbiter closes all ten.

Cone: `fm/lean/WitnessedDifference/WdpBatch6.lean` lines 46–132 and 450–473, plus the Pass 5–7 deposit. Do not import the estate module. Recompute the finite arithmetic.

- G11. On `Int`, `DECIDE_0` requires `y ≤ c0+eps` and `y < c1-eps`. `DECIDE_1` is the dual. Otherwise abstain.
- G12. If `c0 + 2*eps < c1` and `|e| ≤ eps`, then `c0+e` is `DECIDE_0` and `c1+e` is `DECIDE_1`.
- G13. The overlap abstain is the hypothesis `c1-eps ≤ y ≤ c0+eps`. Under `c0+eps < c1-eps` that interval is empty.
- G14. Covering: from `cellWidth ≤ 2*eps`, `L ≤ N*cellWidth`, and `N ≥ 0`, conclude `L ≤ N*(2*eps)`. No ceiling.
- G15. Two Bool verifiers are both true while their jurisdiction bits differ and their appeal bits differ. This is not a hash lemma.
- G16. `1+15+495+4*C(22,4) = 29771`. State that this is a class count at horizon two, not a minimum number of fields.
- G17. One arithmetic witness: `706440 = 4*21*841*10` and `88305*8 = 706440`. State that one matrix point is not an all-temperature theorem.
- G18. Kill the identification of the two 151 counts. Python stores both labels and asserts they are different records. Lean does not equate them.
- G19. The five names `related_refl`, `related_symm`, `related_trans`, `related_mono`, `related_stable` are five declarations. There is no sixth name `WD2-T1` to prove.
- G20. Kill. A finite separation of two points does not establish a cost floor of 2. Python shows a cut of two points with no cost field.
