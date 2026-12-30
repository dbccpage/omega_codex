import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.IwasawaTwist
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.ModPIsomorphism.TorsionFree
set_option autoImplicit false
open ArtinSoluble.P PadicHodge ArtinGalois.AinfAnnulus ArtinGaloisProofs.annulusQuotModPIsoCircle_holds
namespace ArtinGaloisProofs.beta178
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tiltNorm_zero₂ : nF (0 : Fl p) = 0 := ((PadicHodge.fl1 (p := p)).zero 0).2 rfl

theorem tilt_mul_eq_zero {x y : Fl p} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have h1 := (PadicHodge.fl1 (p := p)).mul x y
  rw [h, tiltNorm_zero₂] at h1
  rcases mul_eq_zero.1 h1.symm with h2 | h2
  · exact Or.inl (((PadicHodge.fl1 (p := p)).zero x).1 h2)
  · exact Or.inr (((PadicHodge.fl1 (p := p)).zero y).1 h2)

theorem pflat_ne : tiltOfP p ≠ 0 := fun h => by
  obtain ⟨x, hx⟩ := (PadicHodge.fl1 (p := p)).surj 0
  have h1 := (PadicHodge.fl1 (p := p)).pb
  have h2 : (tiltOfP p * x).untilt = (tiltOfP p).untilt * x.untilt := map_mul _ _ _
  change (tiltOfP p).untilt = _ at h1
  rw [h1, hx, mul_zero, h, zero_mul] at h2
  rw [h] at h1
  rw [h2] at h1
  have h3 := congrArg (fun y : PadicComplexIntegers₃ p => (y : ℂ_[p])) h1
  simp at h3
  exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast h3.symm)

theorem tilt_pow_ne_zero {x : Fl p} (hx : x ≠ 0) (k : ℕ) : x ^ k ≠ 0 := by
  induction k with
  | zero => rw [pow_zero]; intro h; apply hx; rw [← mul_one x, h, mul_zero]
  | succ k ih => rw [pow_succ]; intro h; rcases tilt_mul_eq_zero h with h1 | h1; exact ih h1; exact hx h1

theorem cc_w_ne (n : ℤ) : WittVector.constantCoeff (if 0 ≤ n then u p else u p ^ p) ≠ 0 := by
  split_ifs
  · rw [constantCoeff_u]; exact pflat_ne
  · rw [map_pow, constantCoeff_u]; exact tilt_pow_ne_zero pflat_ne p

theorem coeff_X_mul_succ (q : Q p) (n : ℤ) : cf (X p * q) (n + 1) = cf q n * (if 0 ≤ n then u p else u p ^ p) := by
  induction q using Q_ind with
  | hadd a b ha hb => rw [mul_add, (cf (p := p)).map_add, Finsupp.add_apply, ha, hb, (cf (p := p)).map_add, Finsupp.add_apply, add_mul]
  | hgen m c =>
    rw [X_gen, coeffs_algebraMap_mul_basis, coeffs_algebraMap_mul_basis, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : m = n
    · subst h; simp
    · rw [if_neg (by omega), if_neg h, zero_mul]

theorem p_dvd_of_constantCoeff_eq_zero (q : Q p) (h : ∀ n, WittVector.constantCoeff (cf q n) = 0) : ∃ r, q = (p : Q p) * r := by
  rw [← normalForm_coeffs q]
  have hx : nf (cf q) = ∑ n ∈ (cf q).support, nf (Finsupp.single n (cf q n)) := by
    conv_lhs => rw [← Finsupp.sum_single (cf q)]
    rw [Finsupp.sum, map_sum]
  rw [hx]
  refine Finset.sum_induction _ (fun x => ∃ r, x = (p : Q p) * r) ?_ ⟨0, by simp⟩ ?_
  · rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by ring⟩
  · intro n _
    obtain ⟨y, hy⟩ := witt_dvd _ (h n)
    refine ⟨algebraMap (Ainf p) (Q p) y * AinfBasisElement n, ?_⟩
    rw [nf_single, hy, map_mul, map_natCast]; ring

theorem p_dvd_of_p_dvd_X_mul (q : Q p) (h : ∃ r, X p * q = (p : Q p) * r) : ∃ r, q = (p : Q p) * r := by
  obtain ⟨r, hr⟩ := h
  refine p_dvd_of_constantCoeff_eq_zero q fun n => ?_
  have h1 := cc_p_mul r (n + 1)
  rw [← hr, coeff_X_mul_succ, map_mul] at h1
  rcases tilt_mul_eq_zero h1 with h2 | h2
  · exact h2
  · exact absurd h2 (cc_w_ne n)

theorem of_XN (N : ℕ) (q : Q p) (h : ∃ r, X p ^ N * q = (p : Q p) * r) : ∃ r, q = (p : Q p) * r := by
  induction N generalizing q with
  | zero => simpa using h
  | succ N ih =>
    refine p_dvd_of_p_dvd_X_mul q (ih _ ?_)
    obtain ⟨r, hr⟩ := h
    exact ⟨r, by rw [← hr]; ring⟩

instance commRing_polynomial_Q : CommRing (Polynomial (Q p)) := Polynomial.commRing

def pMulSubXPowRelation (N : ℕ) : Polynomial (Q p) := Polynomial.C (p : Q p) * Polynomial.X - Polynomial.C (X p ^ N)

abbrev DividedPowerRelationQuotient (N : ℕ) : Type := Polynomial (Q p) ⧸ Ideal.span {pMulSubXPowRelation (p := p) N}

theorem polynomial_eq_zero_of_p_mul_eq_zero (f : Polynomial (Q p)) (h : Polynomial.C (p : Q p) * f = 0) : f = 0 := by
  ext k
  have := congrArg (fun g => g.coeff k) h
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_zero] at this
  simpa using Q_p_torsionFree _ this

theorem relationQuotient_p_torsionFree (N : ℕ) (s : DividedPowerRelationQuotient (p := p) N) (h : (p : DividedPowerRelationQuotient (p := p) N) * s = 0) : s = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective s
  rw [← map_natCast (Ideal.Quotient.mk _), ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton'] at h
  obtain ⟨g, hg⟩ := h
  have hc : ∀ k, g.coeff k ∈ Ideal.span {(p : Q p)} := fun k => by
    obtain ⟨r, hr⟩ := of_XN N (g.coeff k) ⟨(g * Polynomial.X).coeff k - f.coeff k, by
      have e := congrArg (fun h => h.coeff k) hg
      have e2 : g * pMulSubXPowRelation N = Polynomial.C (p : Q p) * (g * Polynomial.X) - Polynomial.C (X p ^ N) * g := by
        rw [pMulSubXPowRelation]; ring
      have e3 : ((p : Polynomial (Q p)) * f) = Polynomial.C (p : Q p) * f := by simp
      simp only [e2, e3, Polynomial.coeff_sub, Polynomial.coeff_C_mul] at e
      linear_combination -e⟩
    rw [hr]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hg2 : g ∈ Ideal.span {Polynomial.C (p : Q p)} := by
    have := (Ideal.mem_map_C_iff (I := Ideal.span {(p : Q p)})).2 hc
    rwa [Ideal.map_span, Set.image_singleton] at this
  obtain ⟨g', rfl⟩ := Ideal.mem_span_singleton'.1 hg2
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
  refine ⟨g', ?_⟩
  apply (sub_eq_zero.1 (polynomial_eq_zero_of_p_mul_eq_zero _ ?_))
  have e3 : ((p : Polynomial (Q p)) * f) = Polynomial.C (p : Q p) * f := by simp
  rw [e3] at hg
  linear_combination hg

end
end ArtinGaloisProofs.beta178
