/-
  ANOMALON LEAN 4 FORMALIZATION
  =============================

  This library provides machine-checked proofs for the invariants
  defined in the Omega Engine's Rust substrate. Under the Curry-Howard
  isomorphism, each theorem here IS a type, and each proof IS a program.

  When Lean 4 accepts a proof, the invariant is DIAMOND (Tier 0).
  When Lean 4 rejects it, the code is COAL.

  There is no hallucinating past a dependent type checker.
-/

import Anomalon.CategoryTheory
import Anomalon.Algebra
import Anomalon.Physics
import Anomalon.Topos
