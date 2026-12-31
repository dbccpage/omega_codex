import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.Elimination.Statement

namespace PadicSections
namespace G

def EliminationTwoVariableBlocks : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K], Algebra.trdeg k K = 1 →
    ∀ J : Ideal (MvPolynomial (Fin 3 ⊕ Fin 3) K),
      (∀ P : Ideal (MvPolynomial (Fin 3 ⊕ Fin 3) K), P.IsPrime → Submodule.IsPrincipal P → ¬ J ≤ P) →
      ∃ q : MvPolynomial (Fin 3 ⊕ Fin 3) k, q ≠ 0 ∧ MvPolynomial.map (algebraMap k K) q ∈ J

def E1SumOf : Prop := E1Claim → EliminationTwoVariableBlocks

end G
end PadicSections
