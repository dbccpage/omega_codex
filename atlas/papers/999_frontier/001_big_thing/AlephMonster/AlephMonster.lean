/-
AlephMonster.lean — root import for the standalone Lean project
accompanying БОЛЬШАЯ ШТУКА (Lift. Forget. An Aleph Construction of
the Monster).

Module set (Cycles 1–4, with preserved public compatibility imports):

* `Genesis`    — genesis minimum: irreflexive witness ⇒ two distinct
                 elements; distinction/residual form; unit existence,
                 associativity and commutativity are extra structure
                 (finite countermodels).
* `Engine`     — the lift/forget engine (Cycles 1–2, absorbs the
                 Pass-1 `LiftForget`): residual, factoring,
                 fiber-constancy, collision blocks factoring,
                 section/retraction, residual-to-refinement, Galois
                 pairs and closure operators, universal extension among all functions (hence a bijection).
* `Unit`       — price of admission: abstract unital algebra over
                 `Rat` with exactly stated laws (Cycle-3 interface:
                 no `mul_assoc` field, so non-associative algebras
                 are admitted; associativity is an invariant, not a
                 law); generated subalgebra (unital / zero-seeded /
                 bare variants); unit uniqueness; automorphisms fix
                 the unit and, if scalar-linear, the scalar line
                 pointwise; empty carrier vs empty generating set.
* `Scalars`    — preserved compatibility API for the scalar-line image;
                 finite pre-analytic residue (`-1 ≠ 1`, `(-1)² = 1`,
                 inverse uniqueness); conditional Euler transport from
                 a priced `EulerTerm` (analytic `exp`/`ℂ` NOT derived).
* `ToyGriess`  — 3-dimensional toy Griess-shaped algebra
                 `Rat ⊕ V`, `V = {x1+x2+x3 = 0}` (parametrized
                 carrier, documented iso): commutative, unital,
                 strictly non-associative (explicit witness),
                 associative nondegenerate invariant form, six
                 labelled `S₃` permutation automorphisms, fixed
                 points exactly the scalar line.
* `Rivals`     — selection obstruction through the Engine:
                 `forgetMul` projects an algebra to
                 `(one, scalarLine)`; split vs dual (2D) and toy
                 Griess vs 3D associative rival are residual pairs
                 in its fibers; nilpotent and associator invariants
                 do not factor through `forgetMul`; the refined
                 forget separates both fibers.
* `Moonshine`  — graded-dimension projection `forgetToDimSeq` is
                 many-to-one (residual pair; product does not factor
                 through dimension sequence; no graded multiplicative
                 map in the stated sense); equivariant `Z/2` trace
                 refinement strictly separates modules with identical
                 graded dimensions; labelled arithmetic sanity
                 `196884 = 196883 + 1`.
* `MetaSynthesis` — stage registry (Stages 1–6, claim+proof entries
                 referencing the actual instances), OPEN rows naming
                 missing priced Terms, and the two-sided verdict:
                 positive factoring instances vs collision
                 obstructions / no unique inverse, with the
                 empty-signature statement in its CONDITIONAL
                 formalized forms.
* `Audit`      — `#print axioms` for every principal theorem.

Preserved imports: `LiftForget`, `Scalars`, and `RoundTrip`. Their public
names remain available through this root and their proofs remain in the
default build. Canonical new homes are `Engine`, `Unit`, `Arithmetic`,
and `EulerCore`; `RoundTrip` additionally retains composition and exact
Sigma-fiber recovery results. No compatibility file is deleted.

Discipline: Lean core only, no Mathlib, no dependencies; exact
integers/rationals only, no floats; no `sorry`/`admit`/`native_decide`/
custom axioms; no declaration encodes the Monster conclusion as an
assumption presented as derivation — conditional theorems name
hypotheses as priced Terms. Standalone: minimal abstract interfaces
are restated and labelled as restatements; existing Aleph owners
(ObservationalAdequacy, TransformationDescent, Projection Obstruction)
are cited in comments, not imported. AuthorityEffect: None.
-/

import AlephMonster.Genesis
import AlephMonster.Engine
import AlephMonster.Unit
import AlephMonster.Arithmetic
import AlephMonster.EulerCore
import AlephMonster.ToyGriess
import AlephMonster.Rivals
import AlephMonster.Moonshine
import AlephMonster.MetaSynthesis
import AlephMonster.LiftForget
import AlephMonster.Scalars
import AlephMonster.RoundTrip
import AlephMonster.Audit
