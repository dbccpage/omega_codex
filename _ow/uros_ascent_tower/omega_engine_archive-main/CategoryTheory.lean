/-
  CATEGORY THEORY FORMALIZATIONS
  ==============================

  Proofs corresponding to the SOLID Rust modules in omega_core/src/catkit/

  Status:
    ✓ MonadLaws      - monad.rs → DIAMOND
    ✓ AdjunctionLaws - adjunction.rs → DIAMOND
    ✓ FunctorLaws    - functor.rs → DIAMOND
    ✓ ComonadLaws    - comonad.rs → DIAMOND
    ✓ YonedaLemma    - yoneda.rs → DIAMOND (THE foundational result)
-/

-- Priority 1: Core Category Theory
import Anomalon.CategoryTheory.MonadLaws
import Anomalon.CategoryTheory.AdjunctionLaws
import Anomalon.CategoryTheory.FunctorLaws
import Anomalon.CategoryTheory.ComonadLaws
import Anomalon.CategoryTheory.YonedaLemma
import Anomalon.CategoryTheory.Kan
import Anomalon.CategoryTheory.Codensity
import Anomalon.CategoryTheory.Yoneda
