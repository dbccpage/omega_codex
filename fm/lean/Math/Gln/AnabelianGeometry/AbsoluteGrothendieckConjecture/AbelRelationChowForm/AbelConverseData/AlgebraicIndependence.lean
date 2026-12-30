import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Lv
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eq_zero_of_mvPolynomialGaussNorm_eq_zero {CC : Type} [NormedField CC] {C' : Subfield CC} {g : ℕ} (Q : MvPolynomial (Fin g) C')
    (hQ : mvPolynomialGaussNorm Q = 0) : Q = 0 := by
  by_contra hne
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 hne
  have hms : m ∈ Q.support := MvPolynomial.mem_support_iff.2 hm
  have h1 : ‖((Q.coeff m : C') : CC)‖₊ ≤ Q.support.sup fun m => ‖((Q.coeff m : C') : CC)‖₊ :=
    Finset.le_sup (f := fun m => ‖((Q.coeff m : C') : CC)‖₊) hms
  have h2 : (0 : NNReal) < ‖((Q.coeff m : C') : CC)‖₊ := by
    rw [nnnorm_pos]
    exact fun h => hm (Subtype.ext h)
  unfold mvPolynomialGaussNorm at hQ
  have h3 := lt_of_lt_of_le h2 h1
  have h4 : ((Q.support.sup fun m => ‖((Q.coeff m : C') : CC)‖₊ : NNReal) : ℝ) > 0 := by exact_mod_cast h3
  linarith

theorem gaussField_theta_algebraicIndependent {g : ℕ} (G : GaussField₂ p g) : AlgebraicIndependent ℂ_[p] G.θ := by
  rw [AlgebraicIndependent, injective_iff_map_eq_zero]
  intro P hP
  let io' : ℂ_[p] →+* G.C' := G.io.codRestrict G.C' fun a => (G.memIffMemRangeEmbedding _).2 ⟨a, rfl⟩
  have hinj : Function.Injective io' := io'.injective
  have he : MvPolynomial.eval₂ G.C'.subtype G.θ (MvPolynomial.map io' P) = MvPolynomial.aeval G.θ P := by
    rw [MvPolynomial.eval₂_map, MvPolynomial.aeval_def]
    rfl
  have h0 : mvPolynomialGaussNorm (MvPolynomial.map io' P) = 0 := by
    rw [← G.gauss, he]
    simpa using hP
  have h1 := eq_zero_of_mvPolynomialGaussNorm_eq_zero _ h0
  exact MvPolynomial.map_injective io' hinj (by rw [h1, map_zero])

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.Lv
