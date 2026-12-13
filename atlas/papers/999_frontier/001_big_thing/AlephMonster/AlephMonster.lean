/-
AlephMonster.lean — root import for the standalone Lean project
accompanying БОЛЬШАЯ ШТУКА (Lift. Forget. An Aleph Construction of
the Monster).

Module set (7 modules, chosen over a provisional 12 because the
mechanizable content separates cleanly into exactly these concerns;
splitting further would fragment single arguments across files):

* `Genesis`    — genesis minimum: irreflexive witness ⇒ two distinct
                 elements; unit existence and associativity are extra
                 structure (finite countermodels).
* `LiftForget` — section/retraction asymmetry, exact reconstruction
                 criterion, projection loss as nonunique completion.
* `Unit`       — price of admission: abstract unital algebra over
                 `Rat` with exactly stated laws; generated subalgebra
                 (unital / zero-seeded / bare variants); unit
                 uniqueness; automorphisms fix the unit and, if
                 scalar-linear, the scalar line pointwise; empty
                 carrier vs empty generating set.
* `Scalars`    — scalar line as commutative associative copy of `Rat`;
                 finite pre-analytic residue (`-1 ≠ 1`, `(-1)² = 1`,
                 inverse uniqueness); conditional Euler transport from
                 a priced `EulerTerm` (analytic `exp`/`ℂ` NOT derived).
* `Rivals`     — selection obstruction: two unital commutative algebras
                 on `Rat × Rat`, same unit and scalar line, separated
                 by nilpotents; dimension + unitality + line do not
                 select an algebra.
* `Moonshine`  — graded-dimension projection is many-to-one (equal
                 dimension sequences, different products, no graded
                 multiplicative map in the stated sense); labelled
                 arithmetic sanity `196884 = 196883 + 1`.
* `Audit`      — `#print axioms` for every principal theorem.

Discipline: Lean core only, no Mathlib, no dependencies; exact
integers/rationals only, no floats; no `sorry`/`admit`/custom axioms;
no declaration encodes the Monster conclusion as an assumption
presented as derivation — conditional theorems name hypotheses as
priced Terms. Standalone: minimal abstract interfaces are restated
and labelled as restatements; existing Aleph owners
(ObservationalAdequacy, TransformationDescent, Projection Obstruction)
are cited in comments, not imported. AuthorityEffect: None.
-/

import AlephMonster.Genesis
import AlephMonster.LiftForget
import AlephMonster.Unit
import AlephMonster.Scalars
import AlephMonster.Rivals
import AlephMonster.Moonshine
import AlephMonster.Audit
