import Gln.ArtinConjecture.GaloisFields.LFunctions.SquareIntegralRepresentation.FourKindsOfTerms
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Flat
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

set_option linter.unusedSectionVars false

section world
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (vdm : Bool) {h : ℕ} (ψ : Fin h → Option B.Form)
  (η : Fin h → ℝ → ℂ) (j : ℤ) (e₂ e₃ e₄ : ℝ)

theorem Ftf_mem (hPoly : ArtinGalois.MeanValueSeriesProperties.Poly) (hPax : B.toPlaces.HasBoundedNormMultiplicity) (hA3 : W.A3 c) (Lb : ℝ) (hLb : 1 ≤ Lb)
    (hb : ∀ p, β W c i e₂ p ∈ W.Len i Lb) (f : W.Pt i → ℂ) (l : ℝ) (hf : f ∈ W.Len i l) (ν₁ ν₂ : B.P →₀ ℕ)
    (o : W.Ω i) : (fun g => Ftf W c i e₂ f ν₁ ν₂ (o, g)) ∈ W.LenK i (l * (Lb ^ dg ν₁ * Lb ^ dg ν₂)) := by
  refine len_slice W c i hPoly hPax hA3 ?_ o
  unfold Ftf
  exact len_mul W c i hPoly hPax hA3 hf (len_mul W c i hPoly hPax hA3 (ee_mem_len_pow_degree W c i hPoly hPax hA3 _ Lb hLb hb ν₁)
    (len_star W c i hPoly hPax hA3 (ee_mem_len_pow_degree W c i hPoly hPax hA3 _ Lb hLb hb ν₂)))

theorem mean_expand (hMeanStatement : ArtinGalois.MeanValueSeriesProperties.Mean) (hPax : B.toPlaces.HasBoundedNormMultiplicity) (hA3 : W.A3 c) (o : W.Ω i)
    (hmean : ∀ (F : W.Pt i → ℂ) a, W.mean i F a = W.placewiseMean i (fun g => F (o, g)) a)
    (hn : ∀ p : B.P, 2 ≤ nm p) (P₀ : Finset B.P)
    (hP₀ : ∀ p, p ∈ P₀ ↔ W.X i ^ (1 / 2 : ℝ) < nm p ∧ (nm p : ℝ) ≤ W.X i ^ c.A)
    (f : W.Pt i → ℂ) (l : ℝ) (hl : 1 ≤ l) (Lb : ℝ) (hLb : 1 ≤ Lb)
    (hFt : ∀ ν₁ ν₂, (fun g => Ftf W c i e₂ f ν₁ ν₂ (o, g)) ∈ W.LenK i (l * (Lb ^ dg ν₁ * Lb ^ dg ν₂)))
    (y' : ℝ) (u u' : ℂ) (t : LineParameters h × LineParameters h) (k k' : ℕ) (x : B.P → ℂ) (M : ℝ)
    (hx : ∀ p, ‖x p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) :
    (-1) ^ (k + k') / ((k.factorial : ℂ) * k'.factorial) *
      W.mean i (f * ArtinGalois.CoefficientwiseIntegralClaims.bb W c i y' e₂ u t.1 ^ k * star (ArtinGalois.CoefficientwiseIntegralClaims.bb W c i y' e₂ u' t.2) ^ k') x =
    ∑ ν₁ ∈ P₀.finsuppAntidiag k, ∑ ν₂ ∈ P₀.finsuppAntidiag k',
      (mono (ArtinGalois.MonomialIntegralShift.φp W i y' u t.1) ν₁ * conj (mono (ArtinGalois.MonomialIntegralShift.φp W i y' u' t.2) ν₂)) *
        W.mean i (Ftf W c i e₂ f ν₁ ν₂) x := by
  set cf : ℂ := (-1) ^ (k + k') / ((k.factorial : ℂ) * k'.factorial) with hcf
  have hc0 : cf ≠ 0 := by
    rw [hcf]
    have := k.factorial_ne_zero; have := k'.factorial_ne_zero
    exact div_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero (by exact_mod_cast k.factorial_ne_zero)
      (by exact_mod_cast k'.factorial_ne_zero))
  set mm : (B.P →₀ ℕ) × (B.P →₀ ℕ) → ℂ := fun q =>
    mono (ArtinGalois.MonomialIntegralShift.φp W i y' u t.1) q.1 * conj (mono (ArtinGalois.MonomialIntegralShift.φp W i y' u' t.2) q.2) with hmm
  have hpt : ∀ z : W.Pt i, cf * (f * ArtinGalois.CoefficientwiseIntegralClaims.bb W c i y' e₂ u t.1 ^ k * star (ArtinGalois.CoefficientwiseIntegralClaims.bb W c i y' e₂ u' t.2) ^ k') z =
      ∑ q ∈ P₀.finsuppAntidiag k ×ˢ P₀.finsuppAntidiag k', mm q * Ftf W c i e₂ f q.1 q.2 z := by
    intro z
    have e1 := pow_div_factorial_eq_sum_monomials W c i e₂ hn P₀ hP₀ y' u t.1 z k
    have e2 := congrArg conj (pow_div_factorial_eq_sum_monomials W c i e₂ hn P₀ hP₀ y' u' t.2 z k')
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.star_apply]
    have e3 : cf * (f z * ArtinGalois.CoefficientwiseIntegralClaims.bb W c i y' e₂ u t.1 z ^ k * star (ArtinGalois.CoefficientwiseIntegralClaims.bb W c i y' e₂ u' t.2 z) ^ k') =
        f z * (((-1) ^ k / (k.factorial : ℂ) * ArtinGalois.CoefficientwiseIntegralClaims.bb W c i y' e₂ u t.1 z ^ k) *
          conj ((-1) ^ k' / (k'.factorial : ℂ) * ArtinGalois.CoefficientwiseIntegralClaims.bb W c i y' e₂ u' t.2 z ^ k')) := by
      rw [hcf]
      simp only [map_mul, map_div₀, map_pow, map_neg, map_one, map_natCast]
      rw [show star (ArtinGalois.CoefficientwiseIntegralClaims.bb W c i y' e₂ u' t.2 z) = conj (ArtinGalois.CoefficientwiseIntegralClaims.bb W c i y' e₂ u' t.2 z) from rfl]
      field_simp
      ring
    rw [e3, e1, e2, map_sum, Finset.sum_mul_sum, Finset.sum_product]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν₁ _ => Finset.sum_congr rfl fun ν₂ _ => ?_
    simp only [hmm, Ftf, map_mul]
    ring
  have hslice : (fun g => (f * ArtinGalois.CoefficientwiseIntegralClaims.bb W c i y' e₂ u t.1 ^ k * star (ArtinGalois.CoefficientwiseIntegralClaims.bb W c i y' e₂ u' t.2) ^ k') (o, g)) =
      ∑ q ∈ P₀.finsuppAntidiag k ×ˢ P₀.finsuppAntidiag k', (cf⁻¹ * mm q) • fun g => Ftf W c i e₂ f q.1 q.2 (o, g) := by
    funext g
    rw [Finset.sum_apply]
    have := hpt (o, g)
    rw [← mul_right_inj' hc0, this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  have hdeg : ∀ q ∈ P₀.finsuppAntidiag k ×ˢ P₀.finsuppAntidiag k',
      (fun g => Ftf W c i e₂ f q.1 q.2 (o, g)) ∈ W.LenK i (l * (Lb ^ k * Lb ^ k')) := by
    intro q hq
    rw [Finset.mem_product] at hq
    have h1 := (Finset.mem_finsuppAntidiag'.mp hq.1).1
    have h2 := (Finset.mem_finsuppAntidiag'.mp hq.2).1
    have := hFt q.1 q.2
    rwa [show dg q.1 = k from h1, show dg q.2 = k' from h2] at this
  have hl' : 1 ≤ l * (Lb ^ k * Lb ^ k') :=
    one_le_mul_of_one_le_of_one_le hl (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hLb) (one_le_pow₀ hLb))
  rw [hmean, hslice, meanK_sum_smul₂ W c i hMeanStatement hPax hA3 _ hl' _ _ _ hdeg x M hx, Finset.mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun ν₁ _ => Finset.sum_congr rfl fun ν₂ _ => ?_
  rw [hmean, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]

end world
end ArtinGaloisProofs.A6Flat
