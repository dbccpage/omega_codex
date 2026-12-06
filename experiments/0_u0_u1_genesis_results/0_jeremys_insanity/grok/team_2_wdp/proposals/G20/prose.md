# G20 — kill. A two-point separation is not a cost floor of 2

AuthorityEffect: None. This is a kill. It does not assign a cost of 0, and it does not assign a cost of 2. The exhibited cut has no cost field.

`fm/lean/WitnessedDifference/WdpBatch6.lean` defines `SeedCut` at lines 284–289 with five fields: a relation, a left point, a right point, a witness that the relation holds between them, and irreflexivity. There is no cost field.

`carrier_cut_challenge_floor_iff` at lines 294–310 says that an irreflexive cut whose related pairs are separated by some observation exists if and only if some observation separates two points. The right-hand side is one index and two points whose observations differ. The proof builds the cut by taking the relation to be that inequality. No numeral enters as a cost.

The active card `dag/derivations/06_wdp/tfq_0566_wdp_bridge_o01_carrier_cut_genesis.md` still says, in §1.2 at line 44, that an irreflexive cut requires an admission cost of at least 2. Section 1.5 at line 55 corrects that sentence: an earlier version said irreflexive cuts require cost at least 2; no recorded theorem has a cost in it, and that floor is not established. The parties can check the correction against the structure. They cannot check a cost, because none was supplied.

Python exhibits a cut of two points and no cost field. The two points are distinct, one observation separates them, and the record that stores the cut has no cost entry. That exhibit blocks the reading in which separation establishes a floor of 2. It does not become a theorem that the energetic cost is zero. Zero would be a value of a cost field. The field is absent.

A lower bound needs a task, a comparison class, and a cost measure. This theorem states none of those for the numeral 2. The numeral 2 may count the points. A count of points is not a cost measure. The kill does not feed the numeral 2 into any sequence with other tallies, and it does not close `GEN-WDP-O01`.
