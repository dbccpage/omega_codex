import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.ModPIsomorphism.ComparisonMap
set_option autoImplicit false
open ArtinSoluble.P PadicHodge ArtinGalois.AinfAnnulus
namespace ArtinGaloisProofs.annulusQuotModPIsoCircle_holds
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem constantCoeff_cf_algebraMap_polynomial (r : Polynomial ℤ_[p]) (i : ℕ) :
    WittVector.constantCoeff (cf (algebraMap (Polynomial ℤ_[p]) (Q p) r) (i : ℤ)) = chi (r.coeff i) * tiltOfP p ^ i := by
  induction r using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, Finsupp.add_apply, map_add, hf, hg, Polynomial.coeff_add, map_add, add_mul]
  | monomial n a =>
    rw [poly_gen, coeffs_algebraMap_mul_basis, Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases h : n = i
    · subst h
      rw [if_pos rfl, if_pos rfl, map_mul, map_pow, constantCoeff_u]; rfl
    · rw [if_neg (by exact_mod_cast h), if_neg h, map_zero, map_zero, zero_mul]

theorem cc_p_mul (q : Q p) (n : ℤ) : WittVector.constantCoeff (cf ((p : Q p) * q) n) = 0 := by
  rw [coeffs_p_mul, Finsupp.smul_apply, nsmul_eq_mul, map_mul, map_natCast, CharP.cast_eq_zero (Fl p) p, zero_mul]

theorem N_p_torsionFree (y : N p) (hy : (p : Polynomial ℤ_[p]) • y = 0) : y = 0 := by
  obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hy
  obtain ⟨r, hr⟩ := hy
  have hr' : algebraMap (Polynomial ℤ_[p]) (Q p) r = (p : Q p) * q := by
    rw [← Algebra.linearMap_apply, hr, Algebra.smul_def, map_natCast]
  have hcoef : ∀ i : ℕ, (p : ℤ_[p]) ∣ r.coeff i := by
    intro i
    apply chi_zero
    have h1 := constantCoeff_cf_algebraMap_polynomial r i
    rw [hr', cc_p_mul] at h1
    rcases mul_eq_zero.1 h1.symm with h | h
    · exact h
    · exact absurd h (pow_ne_zero _ (pflat_ne_zero (p := p)))
  obtain ⟨r', hr2⟩ := (Polynomial.C_dvd_iff_dvd_coeff _ _).2 hcoef
  have hCp : algebraMap (Polynomial ℤ_[p]) (Q p) (Polynomial.C (p : ℤ_[p])) = (p : Q p) := by
    rw [map_natCast Polynomial.C, map_natCast]
  have h0 : (p : Q p) * (q - algebraMap (Polynomial ℤ_[p]) (Q p) r') = 0 := by
    rw [mul_sub, ← hr', hr2, map_mul, hCp, sub_self]
  have hq : q = algebraMap (Polynomial ℤ_[p]) (Q p) r' := sub_eq_zero.1 (Q_p_torsionFree _ h0)
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨r', by rw [Algebra.linearMap_apply, hq]⟩

theorem main : ArtinGalois.AinfAnnulus.AnnulusQuotModPIsoCircle p := by
  unfold ArtinGalois.AinfAnnulus.AnnulusQuotModPIsoCircle
  refine ⟨fun z hz => ⟨Phi z, Phi_surj z hz, fun q => Phi_ker z hz q, fun q => Phi_X z hz q,
    fun g q => Phi_act z hz g q⟩, fun y hy => N_p_torsionFree y hy⟩

end
end ArtinGaloisProofs.annulusQuotModPIsoCircle_holds
