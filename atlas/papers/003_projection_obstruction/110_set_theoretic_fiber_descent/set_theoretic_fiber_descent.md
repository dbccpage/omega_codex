<!-- markdownlint-disable MD013 -->

# Set-theoretic fiber descent

AuthorityEffect: None.

This note records target statements from `experiments/projection_obstruction/projection_obstruction_primitive_difference_walk`. They are not theorems of papers 010, 020, 050, 060, or 070. Publishing this note does not close the walk and does not rewrite paper 010.

## Statement

From a primitive difference, the class map \(q\) is the quotient map of the zero relation once that relation is an equivalence. A unique section is extra data. A supplied report \(p\) is not \(q\). For a supplied one-step map \(T\), the composite \(p\circ T\) factors through \(p\) exactly when \(p\circ T\) is constant on the fibers of \(p\). That factor is unique when \(p\) is surjective. The selected map \(S=p\circ T\circ i\) can be written whenever a section \(i\) is supplied, including when that factorization fails.

## Terms

The terms are a carrier, two distinguishable marks when the note uses them, a zero relation or a primitive difference, a supplied report, a section only when one is supplied, and a supplied map \(T\). Graphs, norms, cohomology, observers, and quantum structure are not terms of this note.

## Receipt

No origin/main replay was run for this note. `J011_receipt.md` records a local Lean run in another working directory and says that run is not a hash of paper 010. The six predicates that the walk keeps separate are escape, literal invariance failure, observational residual, projected motion, fiber-descent failure, and composition defect.

## Boundary

Factorization through \(p\) is not the repair seminorm \(\Phi\) of paper 010, not the payload relation of paper 060 Theorem 3.5, and not the coordinatewise \(\ell^1\) theorem of paper 020. Exact descent of an action forces the discrete composition defect to vanish. The converse is not claimed. A smooth coefficient \(\mathcal K_{\Pi,A}\) is a different object.

## Countermodel

The walk's finite models stay countermodels, not proofs of the host theorems.

- On \(X=\mathrm{Bool}\times\mathrm{Bool}\) with \(T(a,b)=(a,\neg b)\), the walk records nonzero escape while \(p\circ T\) descends.
- The walk records a model in which every selected point is fixed and an off-section pair in one fiber blocks any descended map.
- The walk records projected motion with zero escape, which separates projected motion from projection escape.
- For \(T(a,b)=(b,\neg a)\), with selected maps \(S_1(a)=\mathrm{false}\) and \(S_2(a)=\neg a\), the walk records \(S_2\neq S_1\circ S_1\). An ambient action and a selected section do not by themselves give semigroup descent.

The full tables are in the walk notes E017, E018, E019, and E020. This page does not recompute them.
