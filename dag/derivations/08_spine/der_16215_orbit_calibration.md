# DER-16215: Identification of positive cross-orbit weights by measured cycle costs

- **Statement** An integer incidence panel identifies all positive integer weights exactly when it has no nonzero invisible direction. If a common price per occurrence supplies the target, every separating panel recovers that common weight. Independent prices remain supplied data. The Rust census checks each of the 107 matrices with cycle count and orbit count from 0 through 2 and entries in {-1, 0, 1}, and each direction with coordinates in {-1, 0, 1}: 61 matrices separate on that box, all 217 invisible box directions build strictly positive profiles that share an applyM image and differ by that direction, those profiles agree on each of the 61, and each of the 1395 box residuals against a unit in {-1, 0, 1} on those 61 matrices recovers the unit whenever it fits that constant unit's applyM column (183 do); the row (1, -1) hides the nonzero direction (1, 1); the census does not decide Separates for every integer direction and does not claim every integer panel, every integer direction, or every price.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** OWE-09 is the historical obligation extended on its stated terms by the Lean module. This note records the finite census. It does not replace `identifies_iff` or `unit_price_selects`. It does not claim every integer panel. It does not claim every integer direction. It does not claim every price.
- **Counterexamples / Excluded Scope** countermodel: a third cycle. obstructs: reading the census as every integer panel. countermodel: a third orbit. obstructs: reading every orbit count as a row. countermodel: an entry of 2. obstructs: reading every integer entry as a row. countermodel: a direction coordinate of 2. obstructs: reading the box check as Separates for every integer direction. countermodel: the row \((1,-1)\) with direction \((1,1)\). obstructs: reading every panel in the class as separating, and reading one shared price as equal weights. countermodel: a price column that is not `applyM` of a tested weight and not `applyM` of a constant unit. obstructs: reading the census as every price. countermodel: `calibrated_scale`. obstructs: reading this node as that identity.
- **Lean / Rust / Receipt Pointers** [Lean](../../../fm/lean/Math/WitnessedDifference/OrbitCalibration.lean) · [Rust census](../../../code/rust/math/information_theory/succession/orbit_calibration.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](obligation_derivations/evidence/OrbitCalibration.json)

## Census

A census panel has \(r\) cycles and \(c\) orbits, with \(r,c\in\{0,1,2\}\), and each entry in \(\{-1,0,1\}\). The shapes are \(3\cdot 3=9\). The panels are the DER-16213 family

\[
\sum_{r=0}^{2}\sum_{c=0}^{2} 3^{rc}=107.
\]

The entry-slot cost is \(\sum 3^{rc}\cdot rc=363\). One panel has at most \(2\cdot 2=4\) slots. `applyM` is the sum \(\sum_j m_{rj} x_j\) already used by that family. This census calls that product. It does not build a second one.

A direction is in the box when it has one coordinate per orbit and each coordinate lies in \(\{-1,0,1\}\). There are \(3^c\) such directions. The panel-direction rows are

\[
\sum_{r=0}^{2}\sum_{c=0}^{2} 3^{rc}\cdot 3^{c}=861.
\]

The direction is invisible when `applyM` is zero on every cycle. The panel separates on the box when the only invisible box direction is zero. That check leaves every direction outside the box in Lean.

The separating panels are counted by columns.

- If \(c=0\), the only direction is empty, and it is zero. All \(3\) panels separate.
- If \(c\ge 1\) and \(r=0\), no cycle constrains the direction. Neither of those \(2\) panels separates.
- If \(c=1\) and \(r\ge 1\), a direction \(\pm 1\) is invisible exactly when the column is zero. The separating panels are \(3^r-1\), so \(2+8=10\).
- If \(c=2\) and \(r=1\), the two entries in \(\{-1,0,1\}\) always hide a nonzero box direction. None of the \(9\) panels separate.
- If \(c=2\) and \(r=2\), write the columns as \(u,v\in\{-1,0,1\}^2\). The direction \((\pm 1,0)\) is invisible exactly when \(u=0\); \((0,\pm 1)\) exactly when \(v=0\); \(\pm(1,1)\) exactly when \(v=-u\); and \(\pm(1,-1)\) exactly when \(v=u\). For nonzero \(u\), the three vectors \(0\), \(u\), and \(-u\) are distinct, so \(6\) partners remain. There are \(8\cdot 6=48\) such panels.

The total is \(3+10+48=61\). The other \(46\) panels do not separate on the box. Among the \(861\) rows, \(217\) directions are invisible. Each panel contributes its zero direction, and the other \(110\) invisible directions are nonzero.

For an invisible box direction \(v\), set \(y_i=|v_i|+1\) and \(x_i=y_i+v_i\). Then \(0<y_i\), \(0<x_i\), and \(x-y=v\). The same product gives `applyM` of \(x\) equal to `applyM` of \(y\), because their difference is `applyM` of \(v\), which is zero on every cycle. The shared column is that image. It is supplied by the tested weight, not by a new price. On each of the \(61\) panels the only invisible box direction is zero, so \(x=y\). These \(217\) pairs are the positive-profile cost.

A unit is one of \(-1,0,1\). On a panel that separates on the box, a weight whose residual against that unit lies in the box is tested against the column `applyM` of the constant unit. There are \(3\cdot\sum 3^{c}\) such rows on the \(61\) panels, and that sum is \(1395\). The weight fits this column exactly when the residual is invisible. The only invisible box residual on these panels is zero, so the weight equals the unit on every orbit. The fitting rows are \(61\cdot 3=183\).

One panel inside the class: one cycle, two orbits, and the row \((1,-1)\). For \(v=(1,1)\),

\[
1\cdot 1+(-1)\cdot 1=0.
\]

The direction is not zero, so the panel does not separate on the box. The positive profiles are \(y=(2,2)\) and \(x=(3,3)\). Both coordinates are strictly positive, \(x-y=(1,1)\), and both images are the column \((0)\). For the unit \(1\), the shifted weight is \((2,2)\). It fits `applyM` of the constant \((1,1)\), and it is not that unit. The same row also hides \((-1,-1)\). A coordinate of \(2\) is not a row of this check.

Independent prices remain supplied data. No census row uses a price other than `applyM` of a tested weight or `applyM` of a constant unit. No row evaluates `calibrated_scale`.

The receipt `OrbitCalibration.json` records Lean 4.33.0. It allows `propext` and `Quot.sound`. This note does not add a theorem. The claim on every integer direction and the claim on every price remain the Lean proof.

## Atlas summary

Source: [der_16215_orbit_calibration.md](atlas_summaries/der_16215_orbit_calibration.md).

The Lean module `WitnessedDifference.OrbitCalibration` is unchanged. Two strictly positive profiles that fit the same price column agree on every orbit weight exactly when the panel separates: the only invisible direction is zero. A separating panel that fits `applyM` of a constant unit recovers that unit on every orbit. `applyM` is the integer product from `WitnessedDifference.DisjointMatrix`, reused here and not rebuilt. `calibrated_scale` stays in Lean and is not this node. The receipt allows only `propext` and `Quot.sound`. This census does not claim every integer panel, every integer direction, or every price.

The Rust census is `code/rust/math/information_theory/succession/orbit_calibration.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`. Entries, directions, and units stay integers. No floating value is formed.

- Task: check box separation, the strictly positive pair built from each invisible box direction, and recovery of a constant unit from a box residual that fits that unit's column. Comparison class: cycle counts \(0\) through \(2\), orbit counts \(0\) through \(2\), entries in \(\{-1,0,1\}\). That is the DER-16213 family, \(\sum_{r=0}^{2}\sum_{c=0}^{2} 3^{rc}=107\) panels. Direction coordinates lie in \(\{-1,0,1\}\), giving \(861\) panel-direction rows. Cost: \(363\) entry slots, \(861\) directions, \(217\) positive pairs, and \(1395\) unit-residual rows on the panels that separate on the box. A third cycle is not a row. A third orbit is not a row. An entry of \(2\) is not a row. A direction coordinate of \(2\) is not a row.

On this class, \(61\) panels separate on the box and \(46\) do not. Separation on the box does not decide `Separates` for an integer direction outside the box. Each of the \(217\) invisible box directions builds strictly positive profiles \(y_i=|v_i|+1\) and \(x_i=y_i+v_i\) with \(x-y=v\) and with one shared `applyM` image. On each of the \(61\), the only such direction is zero, so the two profiles agree. Against a unit in \(\{-1,0,1\}\), each of the \(1395\) box residuals on those \(61\) panels equals that unit whenever the weight fits `applyM` of the constant unit. \(183\) of those rows fit, and they are the zero residuals.

One panel inside the class, not a census of every integer panel: the row \((1,-1)\). The direction \((1,1)\) is invisible and nonzero, so the panel does not separate on the box. The profiles \((3,3)\) and \((2,2)\) are strictly positive, differ by \((1,1)\), and share the price column \((0)\). The weight \((2,2)\) fits `applyM` of the constant unit \(1\) and is not that unit.

The dossier is `dag/derivations/08_spine/der_16215_orbit_calibration.md`. The Lean receipt is `dag/derivations/08_spine/obligation_derivations/evidence/OrbitCalibration.json`. The claim for every integer direction, and the claim for every price, stay the Lean proof.
