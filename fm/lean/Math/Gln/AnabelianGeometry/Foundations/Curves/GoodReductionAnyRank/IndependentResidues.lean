import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionAnyRank.Statements

noncomputable section

namespace PadicSections
namespace G

theorem algebraicIndependent_option_of_residues_key {F R : Type} [Field F] [CommRing R] [IsDomain R] [IsLocalRing R] [Algebra F R]
    {ι : Type} (y : ι → R)
    (hy : AlgebraicIndependent F (IsScalarTower.toAlgHom F R (IsLocalRing.ResidueField R) ∘ y))
    (x : R) (hx : x ∈ IsLocalRing.maximalIdeal R) (hx0 : x ≠ 0) :
    AlgebraicIndependent F (fun o : Option ι => o.elim x y) := by
  rw [AlgebraicIndependent.option_iff]
  have hyR : AlgebraicIndependent F y := AlgebraicIndependent.of_comp _ hy
  refine ⟨hyR, ?_⟩
  rintro ⟨Q, hQ0, hQ⟩
  have hdvd : (Polynomial.X : Polynomial (Algebra.adjoin F (Set.range y))) ^ Q.natTrailingDegree ∣ Q :=
    Polynomial.X_pow_dvd_iff.2 fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  obtain ⟨Q', hQ'⟩ := hdvd
  have hc : Q'.coeff 0 = Q.trailingCoeff := by
    have := Polynomial.coeff_X_pow_mul Q' Q.natTrailingDegree 0
    rw [zero_add, ← hQ'] at this
    exact this.symm
  have hc0 : Q'.coeff 0 ≠ 0 := by
    rw [hc]; exact mt Polynomial.trailingCoeff_eq_zero.1 hQ0
  have hQ'0 : Polynomial.aeval x Q' = 0 := by
    rw [hQ', map_mul, map_pow, Polynomial.aeval_X] at hQ
    exact (mul_eq_zero.1 hQ).resolve_left (pow_ne_zero _ hx0)
  have hsplit := Polynomial.divX_mul_X_add Q'
  have hcm : ((Q'.coeff 0 : Algebra.adjoin F (Set.range y)) : R) ∈ IsLocalRing.maximalIdeal R := by
    have h1 := congrArg (Polynomial.aeval x) hsplit
    rw [hQ'0, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h1
    have h2 : ((Q'.coeff 0 : Algebra.adjoin F (Set.range y)) : R) =
        -(Polynomial.aeval x Q'.divX * x) := by
      rw [eq_neg_iff_add_eq_zero, add_comm]; exact h1
    rw [h2]
    exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_left _ _ hx)
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial ι F, MvPolynomial.aeval y P = (Q'.coeff 0 : R) := by
    have h3 := (Algebra.adjoin_range_eq_range_aeval F y).le (Q'.coeff 0).2
    obtain ⟨P, hP⟩ := h3
    exact ⟨P, hP⟩
  have hres : MvPolynomial.aeval (IsScalarTower.toAlgHom F R (IsLocalRing.ResidueField R) ∘ y) P = 0 := by
    have h := congrArg (fun φ : MvPolynomial ι F →ₐ[F] IsLocalRing.ResidueField R => φ P)
      (MvPolynomial.comp_aeval (R := F) (f := y) (IsScalarTower.toAlgHom F R (IsLocalRing.ResidueField R)))
    simp only [AlgHom.comp_apply] at h
    rw [show (IsScalarTower.toAlgHom F R (IsLocalRing.ResidueField R) ∘ y) =
      fun i => IsScalarTower.toAlgHom F R (IsLocalRing.ResidueField R) (y i) from rfl, ← h, hP]
    exact (IsLocalRing.residue_eq_zero_iff _).2 hcm
  have hP0 := hy.eq_zero_of_aeval_eq_zero P hres
  apply hc0
  apply Subtype.ext
  rw [← hP, hP0, map_zero]; rfl

end G
end PadicSections
