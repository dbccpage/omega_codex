import Mathlib

namespace PadicSections
namespace G

def E1Claim : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K], Algebra.trdeg k K = 1 →
    ∀ (r : ℕ) (J : Ideal (MvPolynomial (Fin r) K)),
      (∀ P : Ideal (MvPolynomial (Fin r) K), P.IsPrime → Submodule.IsPrincipal P → ¬ J ≤ P) →
      ∃ q : MvPolynomial (Fin r) k, q ≠ 0 ∧ MvPolynomial.map (algebraMap k K) q ∈ J

end G
end PadicSections
