import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.DegreeAndDifferent.TraceDegree

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.DegreeAndDifferent

open AbsoluteGrothendieck.GaussFieldAbelConverse Polynomial

def exponentOfFinFun {g m : ℕ} (t : Fin g → Fin m) : Fin g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (t i : ℕ)

theorem zero_of_coeff {k : Type} [Field k] {g : ℕ} (m : ℕ) (Q : MvPolynomial (Fin g) k)
    (hQ : DegLe m Q) (h0 : ∀ t : Fin g → Fin (m + 1), Q.coeff (exponentOfFinFun t) = 0) : Q = 0 := by
  ext n
  rw [MvPolynomial.coeff_zero]
  by_contra hn
  have hmem : n ∈ Q.support := MvPolynomial.mem_support_iff.2 hn
  have hn' : n = exponentOfFinFun (fun i => ⟨n i, Nat.lt_succ_of_le
      ((MvPolynomial.monomial_le_degreeOf i hmem).trans (hQ i))⟩) := by
    ext i
    simp [exponentOfFinFun]
  rw [hn'] at hn
  exact hn (h0 _)

end AbsoluteGrothendieck.GaussFieldAbelConverse.DegreeAndDifferent

end
