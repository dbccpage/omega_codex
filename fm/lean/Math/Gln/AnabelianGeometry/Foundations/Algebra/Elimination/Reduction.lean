import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.Elimination.Statement

namespace PadicSections
namespace G

open MvPolynomial

def PrimeAvoidingNonzeroPolynomials : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (r : ℕ) (J : Ideal (MvPolynomial (Fin r) K)),
    (∀ q : MvPolynomial (Fin r) k, q ≠ 0 → MvPolynomial.map (algebraMap k K) q ∉ J) →
    ∃ Q : Ideal (MvPolynomial (Fin r) K), Q.IsPrime ∧ J ≤ Q ∧
      ∀ q : MvPolynomial (Fin r) k, q ≠ 0 → MvPolynomial.map (algebraMap k K) q ∉ Q

def E1Free : Prop :=
  ∀ (K : Type) [Field K] (r : ℕ) (Q : Ideal (MvPolynomial (Fin r) K)),
    Q.IsPrime → ¬ Submodule.IsPrincipal Q →
    ∀ j : Fin r, ∃ q ∈ Q, q ≠ 0 ∧ j ∉ q.vars

def E1Trdeg : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K], Algebra.trdeg k K = 1 →
    ∀ (r : ℕ) (Q : Ideal (MvPolynomial (Fin r) K)), Q.IsPrime →
      (∀ q : MvPolynomial (Fin r) k, q ≠ 0 → MvPolynomial.map (algebraMap k K) q ∉ Q) →
      Q = ⊥ ∨ ∃ j : Fin r, ∀ q ∈ Q, j ∉ q.vars → q = 0

theorem e1Claim_of (hL : PrimeAvoidingNonzeroPolynomials) (hF : E1Free) (hT : E1Trdeg) : E1Claim := by
  intro k K _ _ _ htr r J hJ
  by_contra hne
  push_neg at hne
  obtain ⟨Q, hQ, hJQ, hQk⟩ := hL k K r J (fun q hq hm => hne q hq hm)
  have hnp : ¬ Submodule.IsPrincipal Q := fun hp => hJ Q hQ hp hJQ
  rcases hT k K htr r Q hQ hQk with h0 | ⟨j, hj⟩
  · exact hnp (h0 ▸ ⟨⟨0, by simp⟩⟩)
  · obtain ⟨q, hq, hq0, hqj⟩ := hF K r Q hQ hnp j
    exact hq0 (hj q hq hqj)

end G
end PadicSections
